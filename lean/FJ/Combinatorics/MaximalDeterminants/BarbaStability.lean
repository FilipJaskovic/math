import FJ.Combinatorics.MaximalDeterminants.BarbaTrace

/-! Explicit bounds on both integral Gram errors at every order, without
asymptotic notation or any hypothesis on the existence of exact designs. -/

namespace FJ.MaxDet.Barba

variable {α β : Type} [DecidableEq α] {I : List α} {J : List β} {W : Matrix α β}
  {v L : Rat}

theorem Shape.integral_cost (g : Shape I J W v) :
    v*v + 8*energy I I (err J W v) ≤ energy I I (deviation J W v) := by
  rw [← g.row_size]
  have z : (I.length : Rat)*I.length = total I fun _ => total I fun _ => 1 := by
    simp [Rat.mul_one]
  rw [z,g.row_size,energy_sum,energy_sum,← mul_total,← total_add]
  apply total_mono
  intro i hi
  rw [← mul_total,← total_add]
  apply total_mono
  intro j hj
  have t := (int_square _ (g.integral hi hj)).2
  unfold err at *; grind

theorem Shape.deviation_cost (g : Shape I J W v) (p : 0 ≤ L) (h : Loss I J W v L) :
    energy I I (deviation J W v) ≤ (v+2*L)*(v+2*L) := by
  have u := g.pos
  have z : 0 < v-1 := by have := g.large; grind
  have a : 1 ≤ v/(v-1) := by
    apply Rat.le_of_mul_le_mul_right _ z
    rw [Rat.div_mul_cancel (Rat.ne_of_gt z)]; grind
  have b : 0 ≤ L/v := Rat.mul_nonneg p (Rat.le_of_lt (Rat.inv_pos.mpr u))
  let t := v/(v-1)
  have f := rank_one_stability (scaled_symm _ _ _) g.rows (g.scaled_pd h)
    (div_pos u z) g.scaled_tr b (g.scaled_loss h)
  let c := t+(1+t)*(L/v)/t
  have y : 0 ≤ c := by
    have := div_pos u z
    have := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ 1+t by unfold t; grind) b)
      (Rat.le_of_lt (Rat.inv_pos.mpr (div_pos u z)))
    unfold c t; grind
  have d : c*(v-1) ≤ v+2*L := by
    have r : 0 < t := div_pos u z
    have x : (1+t)*(L/v)/t ≤ 2*(L/v) := by
      apply Rat.le_of_mul_le_mul_right _ r
      rw [Rat.div_mul_cancel (Rat.ne_of_gt r)]
      have := Rat.mul_nonneg (show 0 ≤ t-1 by unfold t; grind) b
      grind
    have j := Rat.mul_le_mul_of_nonneg_right x (Rat.le_of_lt z)
    have m : t*(v-1) = v := Rat.div_mul_cancel (Rat.ne_of_gt z)
    have k : L/v*v = L := Rat.div_mul_cancel (Rat.ne_of_gt u)
    rw [show c*(v-1) = v+(1+t)*(L/v)/t*(v-1) by unfold c; rw [Rat.add_mul,m]]
    rw [show 2*(L/v)*(v-1) = 2*L-2*(L/v) by grind] at j
    grind
  have l := mul_mono (Rat.mul_nonneg y (Rat.le_of_lt z)) (Rat.mul_nonneg y (Rat.le_of_lt z)) d d
  change energy I I (scaled J W v) ≤ c*c at f
  unfold scaled at f; rw [energy_scaled] at f
  have e := Rat.mul_le_mul_of_nonneg_right f (sq_nonneg (v-1))
  rw [show (v-1)⁻¹*(v-1)⁻¹*energy I I (deviation J W v)*((v-1)*(v-1)) =
    energy I I (deviation J W v) by grind] at e
  grind

theorem Shape.stability (g : Shape I J W v) (p : 0 ≤ L) (h : Loss I J W v L) :
    2*energy I I (err J W v) ≤ L*(v+L) := by
  have := g.integral_cost
  have := g.deviation_cost p h
  grind

theorem Shape.both_costs [DecidableEq β] (g : Shape I J W v) (p : 0 ≤ L)
    (h : Loss I J W v L) :
    2*energy I I (err J W v) ≤ L*(v+L) ∧
    2*energy J J (err I (transpose W) v) ≤ L*(v+L) :=
  ⟨g.stability p h,g.transposed.stability p (h.transposed g.equal)⟩

end FJ.MaxDet.Barba
