import FJ.Combinatorics.MaximalDeterminants.MixedLog

/-! If there are two exceptional rows, the squared Gram error of the
other rows is less than 96, hence involves at most two pairs. -/

namespace FJ.MaxDet.Band

variable {x n E b : Rat}

theorem negative_cubic (p : 0 ≤ x) (t : b ≤ -3*x) :
    cubic b ≤ b-9*x*x/2 := by
  have v := mul_mono (show 0 ≤ 3*x by grind) (show 0 ≤ 3*x by grind)
    (show 3*x ≤ -b by grind) (show 3*x ≤ -b by grind)
  have := Rat.mul_nonneg (sq_nonneg b) (show 0 ≤ -b by grind)
  unfold cubic
  grind

theorem two_threshold (p : 1024 ≤ n) (z : 0 ≤ E) (u : E ≤ 2*n+32)
    (f : 0 ≤ -(41/90)*n⁻¹*n⁻¹*E + 2*cubic (shearFactor n (n-2) E-1) + cutoff n) :
    E < 96 := by
  obtain ⟨a,r⟩ := inverse_small p
  have g : n⁻¹*E ≤ 3 := by
    have := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt a)
    rw [Rat.mul_add,Rat.mul_comm 2 n,← Rat.mul_assoc,Rat.inv_mul_cancel _ (by grind)] at this
    grind
  have h : shearFactor n (n-2) E-1 = -4*n⁻¹+8*n⁻¹*n⁻¹+n⁻¹*n⁻¹*(n⁻¹*E) := by
    unfold shearFactor; grind
  have v := Rat.mul_le_mul_of_nonneg_left g (sq_nonneg n⁻¹)
  have m := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt a)
  have b := negative_cubic (Rat.le_of_lt a) (show shearFactor n (n-2) E-1 ≤ -3*n⁻¹ by rw [h]; grind)
  have w := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right r z) (sq_nonneg n⁻¹)
  have y := Rat.mul_nonneg (sq_nonneg n⁻¹) z
  rw [h] at b f
  unfold cutoff at f
  apply Rat.lt_of_mul_lt_mul_left _ (Rat.le_of_lt (Rat.mul_pos a a))
  have := Rat.mul_pos a a
  grind

variable {α β : Type} [DecidableEq α] {I K T : List α} {J : List β} {H : Matrix α β}

theorem Split.two_error (t : Split I J H K T) (g : Shape I J H n) (h : High I J H n)
    (k : K.length = 2) : FJ.MaxDet.energy T T (dev J H n) < 96 := by
  have l := t.sizes g
  have e := t.bound g
  rw [k,Rat.natCast_ofNat] at l e
  have v := g.q_bound h
  rcases h with r|r
  · have f := (t.log_bound g r (by omega)).2
    rw [k,Rat.natCast_ofNat,show (T.length : Rat) = n-2 by grind] at f
    exact two_threshold g.large (energy_nonneg _ _ _) (by grind) f
  grind

end FJ.MaxDet.Band
