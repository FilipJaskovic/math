import FJ.Combinatorics.MaximalDeterminants.Isolated

/-! No large set of columns admits proportional restrictions of too many rows. -/

namespace FJ.MaxDet.Band

variable {α β : Type} [DecidableEq α] {I : List α} {J D : List β} {H : Matrix α β}
  {n : Rat} {a i k : α}

def Agree (D : List β) (H : Matrix α β) (a i : α) :=
  ∃ s : Rat, Sign s ∧ ∀ j ∈ D, H i j = s*H a j

omit [DecidableEq α] in
theorem agree_of_product (d : D ≠ []) (r : ∀ j ∈ D, Sign (H a j)) (t : ∀ j ∈ D, Sign (H i j))
    (p : ∀ j ∈ D, ∀ l ∈ D, H i j * H a j = H i l * H a l) : Agree D H a i := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil D d
  refine ⟨_,(t j hj).mul (r j hj),?_⟩
  intro l hl
  rw [p j hj l hl,Rat.mul_assoc,(r l hl).square,Rat.mul_one]

theorem Shape.no_three (g : Shape I J H n) (h : High I J H n) (d : D.Nodup) (s : D ⊆ J)
    (v : 3*n/8-3/2 ≤ (D.length : Rat)) (ha : a ∈ I) (hi : i ∈ I) (hk : k ∈ I)
    (p : a ≠ i) (q : a ≠ k) (t : Agree D H a i) (u : Agree D H a k) : i = k := by
  by_cases z : i = k
  · exact z
  obtain ⟨x,b,c⟩ := t
  obtain ⟨y,e,f⟩ := u
  let F (j : β) := 1 + x*(H a j*H i j) + y*(H a j*H k j) + x*y*(H i j*H k j)
  have w (j : β) (hj : j ∈ J) : 0 ≤ F j := by
    have e₁ := (b.mul ((g.signs _ ha j hj).mul (g.signs _ hi j hj))).absLe.1
    have e₂ := (e.mul ((g.signs _ ha j hj).mul (g.signs _ hk j hj))).absLe.1
    have t₁ : 0 ≤ 1 + x*(H a j*H i j) := by grind
    have t₂ : 0 ≤ 1 + y*(H a j*H k j) := by grind
    have eq : F j = (1+x*(H a j*H i j))*(1+y*(H a j*H k j)) := by
      have := (g.signs _ ha j hj).square; unfold F; grind
    rw [eq]; exact Rat.mul_nonneg t₁ t₂
  have v₁ (j : β) (hj : j ∈ D) : F j = 4 := by
    have := (g.signs _ ha j (s hj)).square
    have := b.square; have := e.square
    unfold F; rw [c j hj,f j hj]; grind
  have m := total_subset d s w
  rw [total_congr v₁,total_const] at m
  unfold F at m
  rw [total_add,total_add,total_add,total_const,g.size,mul_total,mul_total,mul_total] at m
  have r₁ := (b.absLe.mul (g.inner_small h ha hi p)).2
  have r₂ := (e.absLe.mul (g.inner_small h ha hk q)).2
  have r₃ := ((b.mul e).absLe.mul (g.inner_small h hi hk z)).2
  have := g.large
  unfold dot at r₁ r₂ r₃
  grind

theorem Shape.no_two (g : Shape I J H n) (h : High I J H n) (d : D.Nodup) (s : D ⊆ J)
    (v : (1+2/15)*n < 2*(D.length : Rat)) (ha : a ∈ I) (hi : i ∈ I)
    (p : a ≠ i) (t : Agree D H a i) : False := by
  obtain ⟨x,b,c⟩ := t
  let F (j : β) := 1 + x*(H a j*H i j)
  have w (j : β) (hj : j ∈ J) : 0 ≤ F j := by
    have := (b.mul ((g.signs _ ha j hj).mul (g.signs _ hi j hj))).absLe.1
    unfold F; grind
  have v₁ (j : β) (hj : j ∈ D) : F j = 2 := by
    have := (g.signs _ ha j (s hj)).square
    have := b.square
    unfold F; rw [c j hj]; grind
  have m := total_subset d s w
  rw [total_congr v₁,total_const] at m
  unfold F at m
  rw [total_add,total_const,g.size,mul_total] at m
  have r₁ := (b.absLe.mul (g.inner_small h ha hi p)).2
  unfold dot at r₁
  grind

end FJ.MaxDet.Band
