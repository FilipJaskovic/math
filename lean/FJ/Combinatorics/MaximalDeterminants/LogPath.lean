import FJ.Combinatorics.MaximalDeterminants.RationalLog

/-! A rational grid criterion for an upper bound on a logarithm. -/

namespace FJ.MaxDet

variable {f g : Rat → Rat} {C : Rat}

theorem LogLE.closed {x b : Rat} (h : ∀ ε : Rat, 0 < ε → LogLE x (b+ε)) : LogLE x b := by
  intro ε he
  have p : 0 < ε/2 := by grind
  obtain ⟨L,u,v,z⟩ := h (ε/2) p (ε/2) p
  exact ⟨L,u,v,by grind⟩

theorem fine_step (C : Rat) {ε : Rat} (p : 0 < ε) :
    ∃ (n : Nat) (d : Rat), 0 < d ∧ n*d = 1 ∧ C*d ≤ ε := by
  obtain ⟨n,h⟩ := large_nat (C/ε)
  let N := n+1
  have t := Rat.natCast_pos.mpr (show 0 < N by omega)
  have g : C ≤ (N : Rat)*ε := (div_le p).mp (by
    unfold N; rw [Rat.natCast_add,Rat.natCast_ofNat]; grind)
  refine ⟨N,(N : Rat)⁻¹,Rat.inv_pos.mpr t,Rat.mul_inv_cancel _ (Rat.ne_of_gt t),?_⟩
  rw [← Rat.div_def,div_le t,Rat.mul_comm]
  exact g

theorem log_grid (z : f 0 = 1) (p : ∀ t, 0 ≤ t → t ≤ 1 → 0 < f t)
    (step : ∀ t d, 0 ≤ t → 0 < d → t+d ≤ 1 →
      f (t+d)/f t-1 ≤ g (t+d)-g t + C*d*d)
    (n : Nat) (d : Rat) (h : 0 < d) (u : n*d ≤ 1) :
    LogLE (f (n*d)) (g (n*d)-g 0+C*d*(n*d)) := by
  induction n with
  | zero =>
    simp only [show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul,z]
    exact LogLE.one.weaken (by grind)
  | succ n ih =>
    rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul] at u ⊢
    have q := Rat.mul_nonneg (Rat.natCast_nonneg (a := n)) (Rat.le_of_lt h)
    have w : n*d ≤ 1 := by grind
    have a := p _ q w
    have b := p _ (by grind) u
    have l := (LogLE.tangent (div_pos b a)).mul (ih w)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt a)] at l
    exact l.weaken (by have := step _ _ q h u; grind)

theorem log_path (z : f 0 = 1) (p : ∀ t, 0 ≤ t → t ≤ 1 → 0 < f t)
    (step : ∀ t d, 0 ≤ t → 0 < d → t+d ≤ 1 →
      f (t+d)/f t-1 ≤ g (t+d)-g t + C*d*d) :
    LogLE (f 1) (g 1-g 0) := by
  apply LogLE.closed
  intro ε he
  obtain ⟨n,d,h,u,k⟩ := fine_step C he
  have q := log_grid z p step n d h (by rw [u]; exact Rat.le_refl)
  rw [u] at q
  exact q.weaken (by grind)

end FJ.MaxDet
