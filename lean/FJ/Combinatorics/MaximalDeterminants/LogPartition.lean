import FJ.Combinatorics.MaximalDeterminants.Resolvent

/-! Composition of rational logarithmic estimates along a segment. -/

namespace FJ.MaxDet

variable {f : Rat → Rat} {C t d b : Rat}

theorem log_join (z : f 0 = 1) (p : ∀ t, 0 ≤ t → t ≤ 1 → 0 < f t)
    {g : Rat → Rat} (step : ∀ t d, 0 ≤ t → 0 < d → t+d ≤ 1 →
      LogLE (f (t+d)/f t) (g (t+d)-g t + C*d*d)) :
    LogLE (f 1) (g 1-g 0) := by
  apply LogLE.closed
  intro ε he
  obtain ⟨n,d,h,u,k⟩ := fine_step C he
  have v (m : Nat) (a : m*d ≤ 1) : LogLE (f (m*d)) (g (m*d)-g 0+C*d*(m*d)) := by
    induction m with
    | zero =>
      simp only [show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul,z]
      exact LogLE.one.weaken (by grind)
    | succ m ih =>
      rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul] at a ⊢
      have q := Rat.mul_nonneg (Rat.natCast_nonneg (a := m)) (Rat.le_of_lt h)
      have w : m*d ≤ 1 := by grind
      have l := (step _ _ q h a).mul (ih w)
      rw [Rat.div_mul_cancel (Rat.ne_of_gt (p _ q w))] at l
      exact l.weaken (by grind)
  have e := v n (by rw [u]; exact Rat.le_refl)
  rw [u] at e
  exact e.weaken (by grind)

theorem scalar_step (p : 0 < b) (h : 0 ≤ t) (q : 0 < d) :
    LogLE ((1+t*b)/(1+(t+d)*b)) (-d*b/(1+t*b)+b*b*d*d) := by
  have a : 0 ≤ t*b := Rat.mul_nonneg h (Rat.le_of_lt p)
  have y : 0 < d*b := Rat.mul_pos q p
  have f : 0 < 1+t*b := by grind
  have g : 0 < 1+(t+d)*b := by grind
  apply (LogLE.tangent (div_pos f g)).weaken
  have l : 1 ≤ (1+t*b)*(1+(t+d)*b) := by
    have := mul_mono (by decide) (by decide) (show (1:Rat) ≤ 1+t*b by grind)
      (show (1:Rat) ≤ 1+(t+d)*b by grind); grind
  have z := Rat.mul_le_mul_of_nonneg_left l (sq_nonneg (b*d))
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos f g)
  rw [show (1+t*b)*(1+(t+d)*b)*((1+t*b)/(1+(t+d)*b)-1) = -(d*b)*(1+t*b) by grind,
    show (1+t*b)*(1+(t+d)*b)*(-d*b/(1+t*b)+b*b*d*d) =
      -(d*b)*(1+(t+d)*b)+(1+t*b)*(1+(t+d)*b)*(b*b*d*d) by grind]
  grind

end FJ.MaxDet
