import FJ.Combinatorics.MaximalDeterminants.StripNorm

/-! Splitting a squared Frobenius norm into its rectangular blocks. -/

namespace FJ.MaxDet

variable {α β : Type} {I K : List α} {J L : List β}

theorem energy_perm (p : I.Perm K) (q : J.Perm L) (A : Matrix α β) :
    energy I J A = energy K L A := by
  rw [energy_sum,total_perm p]
  exact total_congr fun _ _ => total_perm q _

theorem energy_append_left (I K : List α) (J : List β) (A : Matrix α β) :
    energy (I++K) J A = energy I J A + energy K J A := total_append _ _ _

theorem energy_append_right (I : List α) (J L : List β) (A : Matrix α β) :
    energy I (J++L) A = energy I J A + energy I L A := by
  rw [energy_transpose,energy_append_left,← energy_transpose,← energy_transpose I L]

theorem Symmetric.energy_blocks {G : Matrix α α} (g : Symmetric G)
    {T : List α} (p : (K++T).Perm I) :
    energy I I G = energy T T G + 2*energy K I G - energy K K G := by
  have e : energy T K G = energy K T G := by
    rw [energy_transpose]
    exact energy_congr fun i _ j _ => g j i
  rw [← energy_perm p p,← energy_perm (List.Perm.refl K) p,energy_append_left,
    energy_append_right,energy_append_right,e]
  grind

theorem energy_diag [DecidableEq α] (d : I.Nodup) (c : Rat) :
    energy I I (diag fun _ => c) = I.length*(c*c) := by
  rw [energy_sum,← total_const]
  apply total_congr
  intro i hi
  rw [total_congr (g := fun j => δ i j*(c*c))
    (fun j _ => by unfold diag δ; split <;> grind),total_δ d hi (fun _ => c*c)]

end FJ.MaxDet
