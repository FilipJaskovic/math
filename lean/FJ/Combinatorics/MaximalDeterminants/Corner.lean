import FJ.Combinatorics.MaximalDeterminants.Bordered

/-! A zero corner can be filled arbitrarily when the right border lies
in the kernel of the core. The determinant itself, including sign, is unchanged. -/

namespace FJ.MaxDet

variable {α β γ η : Type} [DecidableEq α] [DecidableEq γ]
  {I : List α} {D : List γ} {W : Matrix α α} {X Y : Matrix α γ}
  {a : Rat} {C : Matrix α α}

theorem triangular_det (di : I.Nodup) (dd : D.Nodup) (Z : Matrix α γ) :
    det (join δ (fun _ _ => 0) Z δ) (tagged D I) = 1 := by
  let L := D.map (Sum.inl (β := α))
  let R := I.map (Sum.inr (α := γ))
  let M := join δ (fun _ _ => 0) Z δ
  have t : ∀ i ∈ L ++ R, ∀ j ∈ L, transpose M i j = δ i j := by
    intro i _ j hj
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
    cases i <;> simp [transpose,M,join,δ,eq_comm]
  rw [← det_transpose]
  change det (transpose M) (L++R) = 1
  rw [det_unit_prefix (tagged_nodup dd di) (transpose M) t]
  rw [det_map]
  have z : (fun i j => transpose M (.inr i) (.inr j)) = δ := by
    funext i j; exact δ_symm _ _
  rw [z,det_id di]

omit [DecidableEq α] [DecidableEq γ] in
theorem join_product (D : List γ) (I : List α)
    (A : Matrix β γ) (B : Matrix β α) (C : Matrix η γ) (E : Matrix η α)
    (U : Matrix γ γ) (V : Matrix γ α) (X : Matrix α γ) (Y : Matrix α α) :
    mm (tagged D I) (join A B C E) (join U V X Y) =
      join (fun i j => mm D A U i j + mm I B X i j) (fun i j => mm D A V i j + mm I B Y i j)
           (fun i j => mm D C U i j + mm I E X i j) (fun i j => mm D C V i j + mm I E Y i j) := by
  funext i j
  cases i <;> cases j <;> simp only [mm,total_tagged,join]

theorem fill_corner (di : I.Nodup) (dd : D.Nodup)
    (Y : Matrix α γ) (X : Matrix α γ) {Z : Matrix α γ}
    (h : Inverse D I (transpose Y) Z) (k : ∀ i ∈ I, ∀ j ∈ D, mm I W Z i j = 0)
    (B : Matrix γ γ) :
    det (join B (transpose Y) X W) (tagged D I) = det (border W X Y) (tagged D I) := by
  let T := join δ (fun _ _ => 0) (mm D Z B) δ
  have e : det (mm (tagged D I) (border W X Y) T) (tagged D I) =
      det (border W X Y) (tagged D I) := by
    rw [det_mm (tagged_nodup dd di),triangular_det di dd,Rat.mul_one]
  refine Eq.trans ?_ e
  unfold T border
  rw [join_product,← mm_assoc,← mm_assoc I D W Z B]
  apply minor_congr
  intro i hi j hj
  cases i with
  | inl u =>
    have hu := mem_left.mp hi
    cases j with
    | inl v =>
      simp only [join,mm,total_const,Rat.zero_mul,Rat.mul_zero,Rat.zero_add]
      rw [total_congr (l := D) (g := fun w => δ u w * B w v) (fun w hw => by
        change mm I (transpose Y) Z u w * B w v = _; rw [h u hu w hw]),total_δ dd hu (fun w => B w v)]
    | inr v =>
      rw [join,join,mm_right_id di _ _ (mem_right.mp hj)]
      simp [mm,Rat.zero_add]
  | inr u =>
    have hu := mem_right.mp hi
    cases j with
    | inl v =>
      rw [join,join,mm_right_id dd _ _ (mem_left.mp hj)]
      have z : mm D (mm I W Z) B u v = 0 := by
        rw [mm,total_congr (g := fun _ => 0) (fun w hw => by rw [k u hu w hw,Rat.zero_mul])]
        simp
      rw [z,Rat.add_zero]
    | inr v =>
      rw [join,join,mm_right_id di _ _ (mem_right.mp hj)]
      simp [mm,Rat.zero_add]

theorem BorderGram.filled (h : BorderGram I D W X Y a C) (ha : a ≠ 0)
    (di : I.Nodup) (dd : D.Nodup) (B : Matrix γ γ) :
    det (join B (transpose Y) X W) (tagged D I) = det (border W X Y) (tagged D I) := by
  apply fill_corner di dd Y X (h.frame.inverse ha)
  intro i hi j hj
  have t := h.kernel i hi j hj
  unfold mm at t
  simp only [scaledTranspose,transpose,mm,Rat.div_def,← Rat.mul_assoc,total_mul,t,Rat.zero_mul]

end FJ.MaxDet
