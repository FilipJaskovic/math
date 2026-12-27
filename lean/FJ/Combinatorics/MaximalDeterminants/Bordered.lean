import FJ.Combinatorics.MaximalDeterminants.Extremal

/-! A determinant formula for bordered squares before division by √m.
All quantities here are rational. The core W may be singular. -/

namespace FJ.MaxDet

variable {α β γ : Type}

def border (W : Matrix α α) (X Y : Matrix α γ) :=
  join (fun _ _ => 0) (transpose Y) X W

def unitGram (I : List α) (M : Matrix α α) (a : Rat) :=
  fun i j => gram I M i j / a

structure BorderGram [DecidableEq α] [DecidableEq γ]
    (I : List α) (D : List γ) (W : Matrix α α) (X Y : Matrix α γ)
    (a : Rat) (C : Matrix α α) : Prop where
  frame : Orthogonal D I (transpose Y) a
  kernel : ∀ i ∈ I, ∀ b ∈ D, mm I W Y i b = 0
  core : ∀ i ∈ I, ∀ j ∈ I, gram I W i j + gram D X i j = a*δ i j + C i j

variable [DecidableEq α] [DecidableEq γ]
  {I : List α} {D : List γ} {W : Matrix α α} {X Y : Matrix α γ}
  {a : Rat} {C : Matrix α α}

theorem BorderGram.left (h : BorderGram I D W X Y a C) (ha : a ≠ 0) :
    ∀ x ∈ tagged D I, ∀ y ∈ D.map (Sum.inl (β := α)),
      unitGram (tagged D I) (border W X Y) a x y = δ x y := by
  intro x hx y hy
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
  cases x with
  | inl c =>
    have e := h.frame c (mem_left.mp hx) b hb
    simp only [unitGram,gram,mm,transpose,total_tagged,border,join,
      total_const,Rat.mul_zero,Rat.zero_add]
    change gram I (transpose Y) c b / a = _
    rw [e,Rat.mul_comm,Rat.mul_div_cancel ha]
    simp [δ]
  | inr i =>
    have e := h.kernel i (mem_right.mp hx) b hb
    simp only [unitGram,gram,mm,transpose,total_tagged,border,join,Rat.mul_zero,
      total_const,Rat.zero_add]
    change mm I W Y i b / a = _
    rw [e]
    simp [δ,Rat.div_def]

theorem BorderGram.right (h : BorderGram I D W X Y a C) (ha : a ≠ 0)
    {i j : α} (hi : i ∈ I) (hj : j ∈ I) :
    unitGram (tagged D I) (border W X Y) a (.inr i) (.inr j) = δ i j + a⁻¹*C i j := by
  simp only [unitGram,gram,mm,transpose,total_tagged,border,join]
  change (gram D X i j + gram I W i j)/a = _
  rw [Rat.add_comm,h.core i hi j hj,Rat.div_def]
  have := Rat.mul_inv_cancel _ ha
  grind

theorem BorderGram.det_sq (h : BorderGram I D W X Y a C) (ha : 0 < a)
    (di : I.Nodup) (dd : D.Nodup) :
    det (border W X Y) (tagged D I) * det (border W X Y) (tagged D I) =
      a ^ (D.length + I.length) * weighted (fun _ => a⁻¹) C I := by
  have d := tagged_nodup dd di
  let T := tagged D I
  let M := border W X Y
  have z : a ≠ 0 := Rat.ne_of_gt ha
  have eq : det (unitGram T M a) T = weighted (fun _ => a⁻¹) C I := by
    rw [weighted_eq (fun _ _ => Rat.inv_pos.mpr ha)]
    have r := det_unit_prefix (I := D.map (Sum.inl (β := α))) (J := I.map Sum.inr)
      d (unitGram T M a) (h.left z)
    rw [det_map] at r
    exact r.trans (minor_congr fun _ hi _ hj => h.right z hi hj)
  have f : gram T M = fun i j => a * unitGram T M a i j := by
    funext i j; unfold unitGram; grind
  change minor M T T * minor M T T = _
  rw [← gram_det d M T rfl,← eq]
  conv => lhs; rw [f,det,scale_const]
  rw [show T.length = D.length + I.length from length_tagged _ _]; rfl

omit [DecidableEq γ] in
theorem uniform_blocks [DecidableEq β] {J : List β} {C' : Matrix (α × β) (α × β)} (di : I.Nodup) (dj : J.Nodup)
    (ha : 0 < a) (r t : Rat)
    (h : ∀ i ∈ pairs I J, ∀ j ∈ pairs I J,
      C' i j = r * δ i.1 j.1 + t)
    (nz : 1 + (J.length : Rat) * a⁻¹ * r ≠ 0) :
    weighted (fun _ => a⁻¹) C' (pairs I J) =
      let u := (J.length : Rat) * a⁻¹
      (1+u*r)^I.length * (1 + I.length * ((u*t)/(1+u*r))) := by
  let L := pairs I J
  let A : Matrix (α × β) α := fun i b => a⁻¹ * (r*δ i.1 b + t)
  let B : Matrix α (α × β) := fun b i => δ b i.1
  let u := (J.length : Rat) * a⁻¹
  have g : ∀ i ∈ L, ∀ j ∈ L, mm I A B i j = a⁻¹ * C' i j := by
    intro i hi j hj
    rw [h i hi j hj]
    unfold mm B
    rw [total_congr (g := fun b => δ j.1 b * A i b) (fun b _ => by rw [δ_symm b,Rat.mul_comm])]
    exact total_δ di (mem_pairs.mp hj).1 (A i)
  have e : ∀ i ∈ I, ∀ j ∈ I, δ i j + mm L B A i j = (1 + u*r)*δ i j + u*t := by
    intro i hi j _
    unfold L mm B A
    simp only [total_pairs, mul_total]
    rw [total_δ di hi]
    simp only [total_const,u]
    grind
  rw [weighted_eq (fun _ _ => Rat.inv_pos.mpr ha)]
  refine Eq.trans ?_ ((sylvester (pairs_nodup di dj) di A B).trans ?_)
  · exact minor_congr fun i hi j hj => by rw [g i hi j hj]
  · exact (minor_congr e).trans (det_const_update di _ _ nz)

end FJ.MaxDet
