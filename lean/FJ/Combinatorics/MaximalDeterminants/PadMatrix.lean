import FJ.Combinatorics.MaximalDeterminants.GridBound
import FJ.Combinatorics.MaximalDeterminants.ExceptionalDiagonal

/-! Padding a submatrix and its target diagonal by zero does not change
the squared Gram error. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} [DecidableEq α] [DecidableEq β]
  {I R : List α} {J C : List β} {A : Matrix α β}

theorem pad_energy (d : I.Nodup) (e : J.Nodup) (a : R.Nodup) (c : C.Nodup)
    (r : R ⊆ I) (s : C ⊆ J) (A : Matrix α β) : energy I J (pad R C A) = energy R C A := by
  rw [energy_sum,energy_sum,← subset_total d a r]
  apply total_congr
  intro i _
  by_cases t : i ∈ R
  · rw [if_pos t,← subset_total e c s]
    apply total_congr
    intro j _
    by_cases h : j ∈ C <;> simp [pad,t,h]
  simp [pad,t]

theorem pad_gram (e : J.Nodup) (c : C.Nodup) (s : C ⊆ J)
    (R : List α) (A : Matrix α β) : gram J (pad R C A) = pad R R (gram C A) := by
  funext i j
  by_cases t : i ∈ R ∧ j ∈ R
  · rw [gram,mm,pad,if_pos t,gram,mm,← subset_total e c s]
    apply total_congr
    intro k _
    by_cases h : k ∈ C <;> simp [pad,transpose,t.1,t.2,h]
  rcases (show i ∉ R ∨ j ∉ R by grind) with p|p <;> simp [pad,gram,mm,transpose,p]

def padDiag (R : List α) (D : α → Rat) := fun i => if i ∈ R then D i else 0

theorem pad_error (d : I.Nodup) (e : J.Nodup) (a : R.Nodup) (c : C.Nodup)
    (r : R ⊆ I) (s : C ⊆ J) (A : Matrix α β) (D : α → Rat) :
    gramError I J (pad R C A) (padDiag R D) = gramError R C A D := by
  rw [gramError,gramError,pad_gram e c s,← pad_energy d d a a r r]
  congr 1
  funext i j
  by_cases t : i ∈ R
  · by_cases u : j ∈ R
    · simp [pad,padDiag,diag,subM,t,u]
    simp [pad,padDiag,diag,subM,Rat.sub_self,t,u,δ_zero (show i ≠ j by grind)]
  simp [pad,padDiag,diag,subM,Rat.sub_self,t]

end FJ.MaxDet.Recovery
