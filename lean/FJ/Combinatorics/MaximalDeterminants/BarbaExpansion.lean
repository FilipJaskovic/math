import FJ.Combinatorics.MaximalDeterminants.BarbaRatio

/-! Quadratic expansion of the normalized loss at the extremal Gram matrix.
The bound is finite, and the same expression works in both orientations. -/

namespace FJ.MaxDet.Barba

variable {α β γ : Type} [DecidableEq α] {I : List α} {J : List β} {W : Matrix α β}
  {K : List γ} {Z : Matrix α γ} {v L y : Rat}

def quadraticCost (I : List α) (M : Matrix α α) (v : Rat) :=
  let k := 4/(v-1)
  let r := (2*v-1)⁻¹
  let S := total I (rowSum I M)
  let H := dot I (rowSum I M) (rowSum I M)
  v * (k*r*S + k*k/2*(energy I I M-2*r*H+r*r*(S*S)))

theorem Shape.quadratic_eq (g : Shape I J W v) (c : Centered I K Z (2*v-1)) :
    quadraticCost I (err J W v) v =
      let A := centeredError I Z (err J W v) v
      v*(energy K K A/2 - tr K A) := by
  dsimp only [quadraticCost]; unfold centeredError
  rw [energy_scaled,c.double (err_symm _ _ _),tr,mul_total,
    show total K (fun i => sandwich I Z (err J W v) i i) = _ from c.trace (err J W v),
    g.err_trace]; grind

theorem Shape.energy_centered (c : Centered I K Z (2*v-1)) (W : Matrix α β)
    (J : List β) :
    energy K K (centeredError I Z (err J W v) v) ≤
      (4/(v-1))*(4/(v-1))*energy I I (err J W v) := by
  unfold centeredError
  rw [energy_scaled]
  exact Rat.mul_le_mul_of_nonneg_left (c.smaller (err_symm _ _ _)) (sq_nonneg _)

theorem Shape.expansion (g : Shape I J W v) (p : 0 ≤ y) (a : y ≤ 1/4)
    (u : (4/(v-1))*(4/(v-1))*energy I I (err J W v) ≤ y*y) :
    (Loss I J W v L → quadraticCost I (err J W v) v ≤ L+v*(y*y*y/3)) ∧
    Loss I J W v (quadraticCost I (err J W v) v + v*(y*y*y/3+2*y*y*(y*y))) := by
  let K := tagged I (List.range (I.length-1))
  let Z := centering (β := Nat) (2*v-1) (α := α)
  let A := centeredError I Z (err J W v) v
  have t : energy K K A ≤ y*y := Rat.le_trans (energy_centered g.frame W J) u
  have ha := energy_nonneg K K A
  have b := mul_mono p p a a
  have s : Symmetric A := centered_symm (err_symm _ _ _) I Z v
  have ht := cube_control s p t
  have hc := Rat.mul_le_mul_of_nonneg_left t p
  have hc' := mul_mono ha ha t t
  obtain ⟨lo,hi⟩ := log_cubic_error s g.frame.cols (by grind : energy K K A ≤ 1/16)
  have he : quadraticCost I (err J W v) v = v*(energy K K A/2-tr K A) := g.quadratic_eq g.frame
  rw [g.sandwich_loss g.frame,g.sandwich_loss g.frame,he]
  unfold cubicTrace at lo hi
  unfold AbsLe at ht
  constructor
  · intro l
    have q := lo.compare l
    have z := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt g.pos)
    have j := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans ht.2 hc) (Rat.le_of_lt g.pos)
    rw [Rat.mul_add,show v*(L/v) = L by have := g.pos; grind] at z
    grind
  apply hi.weaken
  apply Rat.le_of_mul_le_mul_right _ g.pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt g.pos)]
  have l := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (show -(y*(y*y)) ≤ -(y*energy K K A)
    by grind) ht.1) (Rat.le_of_lt g.pos)
  have j := Rat.mul_le_mul_of_nonneg_left hc' (Rat.le_of_lt g.pos)
  grind

end FJ.MaxDet.Barba
