import FJ.Combinatorics.MaximalDeterminants.UnionBound

/-! Hamming distances of vectors and matrices, counted with multiplicities. -/

namespace FJ.MaxDet

variable {α β γ : Type} {I : List α} {J : List β} {H S T : Matrix α β}

noncomputable def dist (J : List β) (f g : β → γ) := total J (fun j => tick (f j ≠ g j))

noncomputable def hamming (I : List α) (J : List β) (H S : Matrix α β) :=
  total I (fun i => dist J (H i) (S i))

theorem dist_nn (J : List β) (f g : β → γ) : 0 ≤ dist J f g :=
  total_nonneg fun _ _ => tick_nn

theorem hamming_nn (I : List α) (J : List β) (H S : Matrix α β) : 0 ≤ hamming I J H S :=
  total_nonneg fun _ _ => dist_nn _ _ _

theorem dist_symm (J : List β) (f g : β → γ) : dist J f g = dist J g f := by
  apply total_congr
  intro i _
  rw [ne_comm]

theorem hamming_symm (I : List α) (J : List β) (H S : Matrix α β) :
    hamming I J H S = hamming I J S H :=
  total_congr fun _ _ => dist_symm _ _ _

theorem hamming_transpose (I : List α) (J : List β) (H S : Matrix α β) :
    hamming J I (transpose H) (transpose S) = hamming I J H S :=
  total_comm J I (fun j i => tick (H i j ≠ S i j))

theorem hamming_count (I : List α) (J : List β) (H S : Matrix α β) :
    hamming I J H S = (switches I J H S).length := by
  rw [switches,← total_indicator,total_pairs]
  refine total_congr fun i _ => total_congr fun j _ => ?_
  by_cases a : H i j ≠ S i j
  · rw [tick_yes a,if_pos (decide_eq_true a)]
  rw [tick_no a,if_neg (by simp [a])]

theorem tick_triangle {a b c : γ} : tick (a ≠ c) ≤ tick (a ≠ b) + tick (b ≠ c) := by
  by_cases h : a = b
  · rw [h,tick_no (p := b ≠ b) (by simp)]; grind
  rw [tick_yes h]
  have := tick_le (p := a ≠ c)
  have := tick_nn (p := b ≠ c)
  grind

theorem dist_triangle (J : List β) (f g h : β → γ) :
    dist J f h ≤ dist J f g + dist J g h := by
  unfold dist; rw [← total_add]
  exact total_mono fun _ _ => tick_triangle

theorem hamming_triangle (I : List α) (J : List β) (H S T : Matrix α β) :
    hamming I J H T ≤ hamming I J H S + hamming I J S T := by
  unfold hamming; rw [← total_add]
  exact total_mono fun _ _ => dist_triangle _ _ _ _

theorem dist_dot {x y : β → Rat} (a : ∀ j ∈ J, Sign (x j)) (b : ∀ j ∈ J, Sign (y j)) :
    2*dist J x y = J.length-dot J x y := by
  unfold dist dot
  rw [← Rat.mul_one (J.length : Rat),← total_const,← total_sub,← mul_total]
  apply total_congr
  intro j hj
  have := a j hj; have := b j hj; unfold Sign tick at *; split <;> grind

def signed (I : List α) := pairs I ([-1,1] : List Rat)

@[simp] theorem mem_signed {t : α × Rat} : t ∈ signed I ↔ t.1 ∈ I ∧ Sign t.2 := by
  simp [signed,Sign,or_comm]

@[simp] theorem length_signed (I : List α) : (signed I).length = I.length*2 := by
  simp [signed]

def srow (H : Matrix α β) (p : α × Rat) := fun j => p.2*H p.1 j

theorem dist_signed {p q : α × Rat} (s : Signs H I J) (a : p ∈ signed I) (b : q ∈ signed I) :
    2*dist J (srow H p) (srow H q) = J.length-p.2*q.2*gram J H p.1 q.1 := by
  obtain ⟨i,u⟩ := mem_signed.mp a
  obtain ⟨k,v⟩ := mem_signed.mp b
  rw [dist_dot (x := srow H p) (y := srow H q) (fun j hj => u.mul (s p.1 i j hj)) (fun j hj => v.mul (s q.1 k j hj))]
  have t : dot J (srow H p) (srow H q) = p.2*q.2*gram J H p.1 q.1 := by
    unfold dot gram mm; rw [← mul_total]
    apply total_congr; intro; intro; unfold transpose srow; grind
  rw [t]

end FJ.MaxDet
