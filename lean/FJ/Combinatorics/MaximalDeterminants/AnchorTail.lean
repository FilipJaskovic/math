import FJ.Combinatorics.MaximalDeterminants.SignedLines

/-! A multiplicative estimate for a sample missing too many differences. -/

namespace FJ.MaxDet

variable {α β : Type} {J : List β} {x y : β → α}

noncomputable def diffWeight (x y : β → α) := fun j => 1-(1/3)*tick (x j ≠ y j)

theorem weight_moment (J : List β) (x y : β → α) :
    ∃ m : Nat, dist J x y = m ∧ prod J (diffWeight x y) = (2/3 : Rat)^m := by
  induction J with
  | nil => exact ⟨0,by simp [dist],by simp [Rat.pow_zero]⟩
  | cons j J ih =>
    obtain ⟨m,e,d⟩ := ih
    unfold dist at *
    by_cases h : x j = y j
    · refine ⟨m,by rw [total_cons,tick_no (show ¬x j ≠ y j from fun t => t h),e]; grind,?_⟩
      rw [prod_cons,d,diffWeight,tick_no (show ¬x j ≠ y j from fun t => t h)]; grind
    refine ⟨m+1,by rw [total_cons,tick_yes h,e,Rat.natCast_add,Rat.natCast_ofNat]; grind,?_⟩
    rw [prod_cons,d,diffWeight,tick_yes h,Rat.pow_succ]; grind

theorem weight_lower (x y : β → α) (J : List β) (k : Nat) :
    tick (dist J x y < k) ≤ (3/2 : Rat)^k*prod J (diffWeight x y) := by
  obtain ⟨m,e,p⟩ := weight_moment J x y
  rw [e,p]
  by_cases a : (m : Rat) < k
  · have u := pow_index (show (1:Rat) ≤ 3/2 by grind) (Nat.le_of_lt (Rat.natCast_lt_natCast.mp a))
    have v := Rat.mul_le_mul_of_nonneg_right u (Rat.pow_nonneg (n := m) (show (0:Rat) ≤ 2/3 by grind))
    rw [← power_product,show (3:Rat)/2*(2/3) = 1 by grind,show (1:Rat)^m = 1 by clear e p a u v; induction m <;> simp [Rat.pow_zero,Rat.pow_succ, *]] at v
    rw [tick_yes a]; exact v
  rw [tick_no a]; exact Rat.mul_nonneg (Rat.pow_nonneg (by grind)) (Rat.pow_nonneg (by grind))

theorem sample_tail (p : 0 < J.length) (h : J.length ≤ 3*dist J x y) (k : Nat) :
    ((Draw.uniform J p).iid (4*k)).avg (fun L => tick (dist L x y < k)) ≤ (2048/2187 : Rat)^k := by
  let P := Draw.uniform J p
  have n := Rat.natCast_pos.mpr p
  have b : P.avg (diffWeight x y) ≤ 8/9 := by
    change (J.length : Rat)⁻¹ * total J (diffWeight x y) ≤ _
    unfold diffWeight; rw [total_sub,total_const,mul_total]
    unfold dist at h
    apply Rat.le_of_mul_le_mul_left _ n; rw [← Rat.mul_assoc,Rat.mul_inv_cancel _ (Rat.ne_of_gt n)]; grind
  have u : 0 ≤ P.avg (diffWeight x y) :=
    P.nonneg fun j _ => by have := tick_le (p := x j ≠ y j); unfold diffWeight; grind
  have e := (P.iid (4*k)).mono fun L _ => weight_lower x y L k
  rw [Draw.scale,Draw.iid_prod] at e
  refine Rat.le_trans e (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left (pow_base u b _) (Rat.pow_nonneg (by grind))) ?_)
  rw [pow_times,← power_product,show (3:Rat)/2*(8/9)^4 = 2048/2187 by decide +kernel]
  exact Rat.le_refl

end FJ.MaxDet
