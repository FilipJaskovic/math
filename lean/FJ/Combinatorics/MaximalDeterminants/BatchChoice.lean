import FJ.Combinatorics.MaximalDeterminants.BatchScore

/-! Simultaneous decoding of integer targets under a second-moment bound. -/

namespace FJ.MaxDet.Recovery

variable {α β : Type} {x n b : Rat} {a h : Nat} {P : Draw α} {f : α → Rat}

theorem batch_mean (p : 0 < n) (v : 0 < a) (e : AbsLe (P.avg f+n*x) (n/4))
    (s : 960*P.avg (fun i => f i*f i) ≤ a*n*n) :
    (P.iid a).avg (fun l => miss (a*n) (total l f) x) ≤ 2 := by
  let q := (a : Rat)*n
  have t := Rat.natCast_pos.mpr v
  have r : 0 < q := Rat.mul_pos t p
  have d : AbsLe (a*P.avg f+q*x) (q/4) := by
    have := (AbsLe.self (Rat.le_of_lt t)).mul e
    unfold q; unfold AbsLe at this ⊢; grind
  have g := (P.iid a).mono (fun l _ => miss_bound r d (total l f))
  rw [Draw.scale,Draw.add,Draw.const,Draw.scale,Draw.iid_variance] at g
  have u := Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt t)
  have := Rat.mul_nonneg (Rat.le_of_lt t) (sq_nonneg (P.avg f))
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos r r)
  unfold q at *
  grind

theorem batch_tail (p : 0 < n) (v : 0 < a) (e : AbsLe (P.avg f+n*x) (n/4))
    (s : 960*P.avg (fun i => f i*f i) ≤ a*n*n) (h : Nat) :
    ((P.iid a).iid h).avg (fun L => scoreOf (a*n) L (fun l => total l f) x*((4 : Rat)^h)⁻¹) ≤
      (1/2 : Rat)^h := by
  unfold scoreOf; rw [Draw.times,Draw.iid_prod]
  have z := (P.iid a).nonneg fun l _ => Rat.le_of_lt (miss_pos (a*n) (total l f) x)
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (pow_base z (batch_mean p v e s) h)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))) ?_
  rw [← power_inverse,← power_product,show (2 : Rat)*4⁻¹ = 1/2 by grind]
  exact Rat.le_refl

noncomputable def decoded (q : Rat) (L : List (List α)) (f : α → Rat) :=
  decode q L (fun l => total l f)

theorem sample_targets (B : List β) (P : Draw α) (F : β → α → Rat) (t : β → Rat) (c : α → Rat)
    (p : 0 < n) (v : 0 < a) (u : 0 < h) (r : 0 < b)
    (cost : P.avg c ≤ b) (nn : ∀ i, P.possible i → 0 ≤ c i)
    (e : ∀ y ∈ B, AbsLe (P.avg (F y)+n*t y) (n/4))
    (s : ∀ y ∈ B, 960*P.avg (fun i => F y i*F y i) ≤ a*n*n)
    (z : ∀ y ∈ B, Integral (t y))
    (q : (B.length : Rat)*(1/2 : Rat)^h ≤ 1/2) :
    ∃ L : List (List α), L.length = h ∧ (∀ l ∈ L, l.length = a ∧ ∀ i ∈ l, P.possible i) ∧
      total L (fun l => total l c) ≤ 4*h*a*b ∧
      ∀ y ∈ B, decoded (a*n) L (F y) = t y := by
  let D := (P.iid a).iid h
  let errors (L : List (List α)) (y : β) :=
    scoreOf (a*n) L (fun l => total l (F y)) (t y)*((4 : Rat)^h)⁻¹
  let W := 4*(h : Rat)*a*b
  let pay (L : List (List α)) := total L (fun l => total l c)*W⁻¹
  have av := Rat.natCast_pos.mpr v
  have hv := Rat.natCast_pos.mpr u
  have wp : 0 < W := Rat.mul_pos (Rat.mul_pos (by grind) av) r
  have pos := Rat.pow_pos (n := h) (show (0 : Rat) < 4 by decide)
  have ne (L : List (List α)) (_ : D.possible L) (y : β) (_ : y ∈ B) : 0 ≤ errors L y :=
    Rat.le_of_lt (Rat.mul_pos (prod_pos fun _ _ => miss_pos _ _ _) (Rat.inv_pos.mpr pos))
  have np (L : List (List α)) (l : D.possible L) : 0 ≤ pay L := by
    apply Rat.mul_nonneg _ (Rat.le_of_lt (Rat.inv_pos.mpr wp))
    rw [Draw.iid_possible] at l
    exact total_nonneg fun m hm => total_nonneg fun i hi => nn i
      (P.iid_possible.mp (l.2 m hm) |>.2 i hi)
  have w : D.avg pay ≤ 1/4 := by
    unfold pay D
    rw [Draw.times,Draw.iid_sum,Draw.iid_sum]
    apply Rat.le_of_mul_le_mul_right _ wp
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt wp),Rat.mul_one]
    have := Rat.mul_le_mul_of_nonneg_left cost (Rat.le_of_lt (Rat.mul_pos hv av))
    unfold W; grind
  obtain ⟨L,hl,g,y⟩ := D.select B errors pay ne np (b := (1/2 : Rat)^h)
    (fun i hi => batch_tail p v (e i hi) (s i hi) h) (by change D.avg pay + B.length*(1/2 : Rat)^h < 1; grind)
  have l := (P.iid a).iid_possible.mp hl
  refine ⟨L,l.1,fun i hi => P.iid_possible.mp (l.2 i hi),?_,?_⟩
  · have := Rat.mul_lt_mul_of_pos_right g wp
    unfold pay at this
    rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt wp),Rat.mul_one,Rat.one_mul] at this
    exact Rat.le_of_lt this
  intro i hi
  have j := Rat.mul_lt_mul_of_pos_right (y i hi) pos
  unfold errors at j
  rw [Rat.mul_assoc,Rat.inv_mul_cancel _ (Rat.ne_of_gt pos),Rat.mul_one,Rat.one_mul] at j
  exact decode_eq (Rat.mul_pos av p) ⟨z i hi,by rw [l.1]; exact j⟩

end FJ.MaxDet.Recovery
