import FJ.Combinatorics.PartialHadamards.FiniteFieldRecurrence

/-!
# Adjoining a root in a finite extension

Fix a nonzero sequence `s` generating a simple orbit. Multiplication by
`T s` acts on the orbit as `T`. Commutativity of the operators makes this
independent of the choice of `T`. The resulting field contains the original
scalar field, and the shifted sequence is a root of the given polynomial.
-/
namespace FJ.Combinatorics.PartialHadamards.FieldOps

variable {α β : Type} (F : FieldOps α)

/-- Evaluate a monic polynomial given by its non-leading coefficients,
in order of increasing exponent. -/
def eval : List α → α → α
  | [], _ => F.one
  | a :: l, x => F.add a (F.mul x (eval l x))

theorem Hom.eval {F : FieldOps α} {G : FieldOps β} (f : F.Hom G) (l : List α) (x : α) :
    f.map (F.eval l x) = G.eval (l.map f.map) (f.map x) := by
  induction l with
  | nil => exact f.one
  | cons a l ih => rw [FieldOps.eval, f.add, f.mul, ih]; rfl

abbrev Span (s : Seq α) := {x // F.Orbit s x}

namespace Span

variable {F : FieldOps α} {s : Seq α}

private noncomputable def op (x : F.Span s) : Seq α → Seq α :=
  Classical.choose x.property

private theorem is_op (x : F.Span s) : F.Op (op x) :=
  (Classical.choose_spec x.property).1

private theorem op_self (x : F.Span s) : op x s = x.val :=
  (Classical.choose_spec x.property).2

private noncomputable def mult (x y : F.Span s) : F.Span s :=
  ⟨op x y.val, y.property.trans ⟨_, is_op x, rfl⟩⟩

private theorem mult_comm (x y : F.Span s) : mult x y = mult y x := by
  have he := (is_op x).commute (is_op y) s
  rw [op_self, op_self] at he
  exact Subtype.ext he

/-- Two operators having the same value at the generator agree on
the entire orbit. -/
private theorem mult_apply (x y : F.Span s) {T : Seq α → Seq α}
    (ht : F.Op T) (he : T s = x.val) : (mult x y).val = T y.val := by
  have h := ht.commute (is_op y) s
  rw [op_self, he] at h
  rw [mult_comm]
  exact h.symm

private theorem mult_assoc (x y z : F.Span s) : mult (mult x y) z = mult x (mult y z) := by
  apply Subtype.ext
  exact mult_apply _ _ (.comp (is_op x) (is_op y)) (by
    change op x (op y s) = _
    rw [op_self]
    rfl)

/-- A simple orbit is a field, with its generator as identity. -/
noncomputable def field (hs : F.Simple s) : FieldOps (F.Span s) where
  zero := ⟨F.zeroSeq, Orbit.zero _ _⟩
  one := ⟨s, Orbit.self _ _⟩
  add x y := ⟨F.addSeq x.val y.val, x.property.add y.property⟩
  neg x := ⟨fun n => F.neg (x.val n), x.property.neg⟩
  mul := mult
  add_zero _ := Subtype.ext (funext fun _ => F.add_zero _)
  add_comm _ _ := Subtype.ext (funext fun _ => F.add_comm _ _)
  add_assoc _ _ _ := Subtype.ext (funext fun _ => F.add_assoc _ _ _)
  add_neg_cancel _ := Subtype.ext (funext fun _ => F.add_neg_cancel _)
  mul_one x := Subtype.ext (op_self x)
  mul_comm := mult_comm
  mul_assoc := mult_assoc
  mul_add x _ _ := Subtype.ext ((is_op x).map_add _ _)
  zero_ne_one h := hs.ne (congrArg Subtype.val h.symm)
  exists_inv x hx := by
    obtain ⟨T, ht, he⟩ := hs.generates x.val x.property (fun e => hx (Subtype.ext e))
    let y : F.Span s := ⟨T s, _, ht, rfl⟩
    refine ⟨y, ?_⟩
    rw [mult_comm]
    exact Subtype.ext ((mult_apply _ _ ht rfl).trans he)

private def scalar (F : FieldOps α) (s : Seq α) (a : α) : F.Span s :=
  ⟨F.scale a s, _, .scalar a, rfl⟩

noncomputable def incl (hs : F.Simple s) : F.Hom (field hs) where
  map := scalar F s
  zero := Subtype.ext (funext fun _ => F.zero_mul _)
  one := Subtype.ext (funext fun _ => F.one_mul _)
  add _ _ := Subtype.ext (funext fun _ => F.add_mul _ _ _)
  mul a b := by
    apply Subtype.ext
    change F.scale (F.mul a b) s = (mult (scalar F s a) (scalar F s b)).val
    rw [mult_apply _ _ (.scalar a) rfl]
    exact funext fun _ => F.mul_assoc _ _ _

def root (F : FieldOps α) (s : Seq α) : F.Span s := ⟨shift s, _, .step, rfl⟩

theorem eval_root (hs : F.Simple s) (l : List α) :
    ((field hs).eval (l.map (incl hs).map) (root F s)).val = F.act l s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    let y := (field hs).eval (l.map (incl hs).map) (root F s)
    change F.addSeq (F.scale a s) (mult (root F s) y).val =
      F.addSeq (F.scale a s) (shift (F.act l s))
    rw [mult_apply _ _ .step rfl, ← ih]

end Span

/-- Every monic polynomial of positive degree over a finite field
has a root in some finite extension. -/
theorem adjoin (hf : Listed α) {l : List α} (hl : 0 < l.length) :
    ∃ (β : Type) (G : FieldOps β) (f : F.Hom G) (r : β),
      Listed β ∧ G.eval (l.map f.map) r = G.zero := by
  obtain ⟨s, hsol, hs, hfin⟩ := F.simple_solution hf hl
  exact ⟨_, Span.field hs, Span.incl hs, Span.root F s, hfin,
    Subtype.ext ((Span.eval_root hs l).trans hsol)⟩

end FJ.Combinatorics.PartialHadamards.FieldOps
