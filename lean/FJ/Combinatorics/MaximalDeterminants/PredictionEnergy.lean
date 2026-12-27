import FJ.Combinatorics.MaximalDeterminants.Prediction

/-! Four error bounds for the reconstruction identity. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} {I R E : List α} {J C L : List β} {S X : Matrix α β}
  {n b k : Rat} [DecidableEq α]

namespace Attempt

variable (w : Attempt I J S n b R E C L X k)
include w

theorem row_difference {i : α} (hi : i ∈ R) :
    AbsLe (gram C X i i-n) (L.length+3*gram C (subM X S) i i) := by
  have t := integer_row (w.integral i hi) (w.kept i hi)
  change C.length - gram C (subM X S) i i ≤ gram C X i i ∧
    gram C X i i ≤ C.length + 3*gram C (subM X S) i i at t
  have := w.csize
  have : 0 ≤ gram C (subM X S) i i := dot_nonneg _ _
  have : 0 ≤ (L.length : Rat) := Rat.natCast_nonneg
  unfold AbsLe; grind

theorem projected_bound : energy R C (projected R J C S X n) ≤ 8*n*(b*b) := by
  have a := (energy_twice R R (hollow (gram C X)) (Band.dev J S n)).2
  have c := w.close
  have d := w.principal
  refine Rat.le_trans (w.main_op.product _ _) ?_
  have t := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans a
    (show 2*(energy R R (hollow (gram C X)) + energy R R (Band.dev J S n)) ≤ 4*(b*b) by grind))
    w.bound
  grind

theorem changes_right : energy C C (mm R (transpose (subM X S)) S) ≤ 2*k*n*n := by
  have a := w.main_op.product C (transpose (subM X S))
  rw [← energy_transpose] at a
  exact Rat.le_trans a (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left w.cost w.bound) (by grind))

variable [DecidableEq β]

theorem spill_bound : energy C C (spill R S X n) ≤ 4*b*b + 8*n*E.length*C.length + 4*k*n*n := by
  let G := Band.dev I (transpose S) n
  let A := gram E (transpose S)
  let Y := mm R (transpose (subM X S)) S
  have t : spill R S X n = subM (subM A G) Y := by
    have e : Y = subM (mm R (transpose X) S) (gram R (transpose S)) :=
      mm_sub_left R (transpose X) (transpose S) S
    rw [e]; unfold spill G Band.dev A; rw [gram_split w.rowSplit]
    funext a b; unfold subM addM; change _ =
      _ - (mm R (transpose X) S a b - mm R (transpose S) S a b)
    unfold gram; rw [show transpose (transpose S) = S from rfl]; grind
  have a := (w.below_op.gram)
  rw [(w.signs.restrict w.esub w.csub).energy] at a
  have c : energy C C G ≤ b*b := w.toCrop.transposed.principal
  have d : energy C C Y ≤ 2*k*n*n := w.changes_right
  have y := (energy_twice C C A G).2
  change energy C C A ≤ _ at a
  rw [t]
  refine Rat.le_trans (energy_twice _ _ _ _).2 ?_
  grind

theorem cross_cost : energy L C (gram R (transpose S)) ≤ 2*b*b + n*n/4 := by
  have a := w.cross
  have t := Rat.mul_le_mul_of_nonneg_left w.missing
    (Rat.mul_nonneg (Rat.le_of_lt w.pos) (show 0 ≤ (E.length : Rat) from Rat.natCast_nonneg))
  have v := Rat.mul_le_mul_of_nonneg_left w.lost (Rat.le_of_lt w.pos)
  rw [energy_transpose,show transpose (gram R (transpose S)) = gram R (transpose S) from
    funext (fun i => funext (fun j => gram_symm R (transpose S) j i))]
  have := sq_nonneg n
  grind

end Attempt
end FJ.MaxDet.Recovery
