import FJ.Combinatorics.MaximalDeterminants.TangentForms

/-! A rational tangent inequality for the logarithmic determinant. -/

namespace FJ.MaxDet

variable {α β : Type} [DecidableEq α] {I : List α} {J : List β}
  {A B : Matrix α α} {F : Matrix β α} {t u : Rat}

theorem CompressionBound.log (h : CompressionBound I J A B F t u)
    (d : I.Nodup) (s : Symmetric A) (v : Symmetric B) (p : PD A I) (q : PD B I)
    (e : 0 ≤ u) (Y : Matrix β α) :
    LogLE (det B I / det A I) (I.length*(t-1)-u*trial I J A F Y) := by
  induction I generalizing A B F with
  | nil =>
    have f : trial [] J A F Y = 0 := by simp [trial,dot,form_list,Rat.sub_self]
    rw [det_nil,det_nil,f,show (1:Rat)/1 = 1 by grind]
    exact LogLE.one.weaken (by simp; grind)
  | cons i I ih =>
    obtain ⟨a,b⟩ := (pd_cons _ _ _).mp p
    obtain ⟨c,r⟩ := (pd_cons _ _ _).mp q
    obtain ⟨hi,w⟩ := List.nodup_cons.mp d
    have l := ih (h.drop hi s v a c) w (s.schur _) (v.schur _) b r
    have z := (LogLE.tangent (div_pos c a)).mul l
    have y := h.pivot d (i := i) (by simp)
    have f : B i i/A i i-1 ≤ t-1-u*(total J (fun j => F j i*F j i)/A i i) := by
      apply Rat.le_of_mul_le_mul_left _ a
      rw [show A i i*(B i i/A i i-1) = B i i-A i i by grind,
        show A i i*(t-1-u*(total J (fun j => F j i*F j i)/A i i)) =
          t*A i i-A i i-u*total J (fun j => F j i*F j i) by grind]
      grind
    have h₁ := Rat.mul_le_mul_of_nonneg_left (trial_step a s I J F Y) e
    unfold det at z ⊢
    rw [FJ.MaxDet.pivot _ _ _ _ _ (Rat.ne_of_gt c),FJ.MaxDet.pivot _ _ _ _ _ (Rat.ne_of_gt a),
      show B i i*minor (schur B i i) I I/(A i i*minor (schur A i i) I I) =
        B i i/A i i*(minor (schur B i i) I I / minor (schur A i i) I I) by
        have := b.det_pos; unfold det at this; grind]
    exact z.weaken (by rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]; grind)

omit [DecidableEq α] in
theorem PD.log_trace (p : PD A I) (s : Symmetric A) :
    LogLE (det A I) (tr I A - I.length) := by
  have t := LogLE.prod_le (f := fun i => A i i) (L := I)
    (g := fun i => A i i-1) (fun i hi => LogLE.tangent (p.diagonal s hi))
  rw [total_sub,total_const,Rat.mul_one] at t
  exact LogLE.of_le t p.det_pos (p.hadamard s)

end FJ.MaxDet
