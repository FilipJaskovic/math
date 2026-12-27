import FJ.Combinatorics.MaximalDeterminants.LogRemainder

/-! Exact conversion of a Barba ratio to a determinant on a rational
centering frame. The correction need not be positive definite. -/

namespace FJ.MaxDet.Barba

variable {α β γ : Type} [DecidableEq α] {I : List α} {J : List β} {W : Matrix α β}
  {K : List γ} {Z : Matrix α γ} {v L : Rat}

omit [DecidableEq α] in
theorem Shape.base_pos (g : Shape I J W v) : 0 < v-1 := by have := g.large; grind

omit [DecidableEq α] in
theorem Shape.bound_pos (g : Shape I J W v) : 0 < sizeBound v I.length := by
  have := div_pos g.pos g.base_pos
  exact Rat.mul_pos (Rat.pow_pos g.base_pos) (by grind)

theorem Shape.det0 (g : Shape I J W v) : det (flatBase (v-1)) I = sizeBound v I.length := by
  unfold flatBase; rw [det_const_update g.rows _ _ (Rat.ne_of_gt g.base_pos),sizeBound,g.row_size]
  grind

theorem Shape.err_trace (g : Shape I J W v) : tr I (err J W v) = 0 := by
  rw [tr,total_congr (fun _ hi => g.zero hi),total_const]; grind

def centeredError (I : List α) (Z : Matrix α γ) (M : Matrix α α) (v : Rat) :=
  fun i j => 4/(v-1)*sandwich I Z M i j

omit [DecidableEq α] in
theorem centered_symm {M : Matrix α α} (s : Symmetric M) (I : List α) (Z : Matrix α γ)
    (v : Rat) : Symmetric (centeredError I Z M v) := by
  intro i j
  unfold centeredError
  rw [sandwich_symm s I Z i j]

variable [DecidableEq γ]

theorem Shape.sandwich_det (g : Shape I J W v) (c : Centered I K Z (2*v-1)) :
    minor W I J*minor W I J =
      sizeBound v I.length*det (addId (centeredError I Z (err J W v) v)) K := by
  have e := c.update (n := v-1) (by rw [g.row_size]; grind) (err J W v) (4/(v-1))
  have a : (fun i j => flatBase (v-1) i j+(v-1)*(4/(v-1))*err J W v i j) =
      gram J W := by
    funext i j
    rw [err_eq J W v i j,flatBase]; have := g.base_pos; grind
  rw [a,g.det0,gram_det g.cols _ _ g.equal] at e
  exact e

theorem Shape.sandwich_ratio (g : Shape I J W v) (c : Centered I K Z (2*v-1)) :
    sizeBound v I.length/(minor W I J*minor W I J) =
        (det (addId (centeredError I Z (err J W v) v)) K)⁻¹ := by
  rw [g.sandwich_det c,Rat.div_def,Rat.inv_mul_rev]
  have := g.bound_pos
  grind

theorem Shape.sandwich_loss (g : Shape I J W v) (c : Centered I K Z (2*v-1)) :
    Loss I J W v L ↔
      LogLE (det (addId (centeredError I Z (err J W v) v)) K)⁻¹ (L/v) := by
  unfold Loss
  rw [g.sandwich_ratio c]

end FJ.MaxDet.Barba
