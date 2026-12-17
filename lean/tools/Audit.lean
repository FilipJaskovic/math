import Lean

/-! Audit the logical declarations of an entry point. With --nanoda,
give lean4export a short list of entry points and require Nanoda to find
every audited declaration in the export. -/
open Lean

private def permitted := #[`propext, `Classical.choice, `Quot.sound]

-- Traversing later declarations first lets lean4export follow the same
-- dependencies without putting every imported name on the command line.
private def audit (env : Environment) (roots : Array Name) : IO (Array Name) := do
  let mut entries := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms := #[]
  for root in roots.reverse do
    if seen.contains root then continue
    entries := entries.push root
    let mut todo := #[root]
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throw <| IO.userError s!"missing declaration {n}"
      if c.isAxiom then
        unless permitted.contains n do
          throw <| IO.userError s!"unpermitted axiom {n}"
        axioms := axioms.push n
      for dep in c.getUsedConstantsAsSet do
        if !seen.contains dep then todo := todo.push dep
  IO.println s!"Axioms reachable from all {roots.size} roots: {axioms}"
  return entries

-- A compiled recursive definition may also emit a partial implementation.
-- Reject user-written partial definitions (opaque parents) and unsafe code.
private def recursionHelper (env : Environment) (c : ConstantInfo) : Bool :=
  match c, Compiler.isUnsafeRecName? c.name with
  | .defnInfo d, some base =>
    d.safety == .partial && match env.find? base with
      | some (.defnInfo f) => f.safety == .safe && d.type == f.type &&
          env.getModuleIdxFor? base == env.getModuleIdxFor? c.name
      | _ => false
  | _, _ => false

def main (args : List String) : IO Unit := do
  let entry :: flags := args | throw <| IO.userError "expected one Lean module"
  unless flags.isEmpty || flags == ["--nanoda"] do
    throw <| IO.userError "expected one Lean module and optional --nanoda"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := entry.toName }] {}
  let mut roots := #[]
  let mut collected : Std.HashSet Name := {}
  let mut count := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if (`ComparatorChallenges).isPrefixOf mod.module then
      throw <| IO.userError s!"unexpected challenge import {mod.module}"
    if (`FJ).isPrefixOf mod.module then
      count := count + 1
      for c in data.constants do
        if c.isUnsafe || c.isPartial then
          unless recursionHelper env c do
            throw <| IO.userError s!"unexpected nonlogical declaration {c.name}"
        -- Lean may generate the same equation lemma in more than one module.
        else if !collected.contains c.name then
          collected := collected.insert c.name
          roots := roots.push c.name
  if roots.isEmpty then
    throw <| IO.userError s!"no FJ declarations found for {entry}"
  IO.println s!"Checking {roots.size} roots in {count} modules and their dependencies"
  let entries ← audit env roots
  if flags.isEmpty then return
  -- lean4export parses escaped Lean names. Nanoda compares the
  -- corresponding raw components, including names for notation.
  let names := entries.map toString
  for name in names do
    if name.toList.any Char.isWhitespace then
      throw <| IO.userError s!"cannot pass whitespace in root {name}"
  -- Require Nanoda to find every solution declaration in the export.
  let ppNames := roots.map (·.toString (escape := false))
  IO.FS.writeFile "roots" (String.intercalate "\n" names.toList ++ "\n")
  let config := Json.mkObj [
    ("export_file_path", toJson "suite.ndjson"),
    ("num_threads", toJson 2),
    ("stack_size_bytes", toJson 33554432),
    ("permitted_axioms", toJson (permitted.map toString)),
    ("unpermitted_axiom_hard_error", toJson true),
    ("nat_extension", toJson true),
    ("string_extension", toJson true),
    ("pp_declars", toJson ppNames),
    ("unknown_pp_declar_hard_error", toJson true),
    ("print_axioms", toJson false),
    ("print_success_message", toJson true)]
  IO.FS.writeFile "nanoda.json" (config.compress ++ "\n")
