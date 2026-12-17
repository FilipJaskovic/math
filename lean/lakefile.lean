import Lake
open Lake DSL

package FJ where
  fixedToolchain := true
  leanOptions := #[⟨`warningAsError, true⟩]

@[default_target]
lean_lib FJ where
  globs := #[`FJ.+]

-- Independent target statements. Only the solution library is built by default.
lean_lib ComparatorChallenges where
  globs := #[`ComparatorChallenges.+]
  leanOptions := #[⟨`warningAsError, false⟩]
