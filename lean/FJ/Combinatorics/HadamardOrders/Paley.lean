import FJ.Combinatorics.HadamardOrders.Compatible

/-! Quadratic conference data and their signed permutations. The
cancellation hypothesis is a cancelling permutation of the projective ratios for two rows. -/
namespace Skew.Band
open Index Poly Numbering
set_option linter.unusedSectionVars false

variable {α : Type} [Index α] [DecidableEq α] {C : Mat α}
  {f : α → α} {v : α → Int}

structure Quadratic (C : Mat α) : Prop where
  entries : ∀ i j, On (i ≠ j) (C i j)
  minus : ∀ i j, C j i = -C i j
  cancel : ∀ i j, i ≠ j → ∃ g : α → α, Unique g ∧
    ∀ x, C i x * C j x + C i (g x) * C j (g x) = 0

theorem Quadratic.gram (q : Quadratic C) : Norm C ((size α:Int)-1) := by
  apply norm_of_rows
  ext i j
  rw [mul_at,scale_at,one_at]
  simp only [tr_at]
  by_cases e : i = j
  · subst j
    have d := congrArg (fun M : Mat Bool => M false false)
      (Block.off_constant i 1 (1 : Mat Bool))
    simp only [total_at,scale_at,one_at,if_true,Int.one_mul,Int.mul_one] at d ⊢
    rw [← d]
    apply congrArg (sum elems)
    funext x
    by_cases h : i = x
    · simp [h,(q.entries x x).2 (by simp)]
    · rcases (q.entries i x).1 h with p|p <;> simp [h,p]
  rw [if_neg e,Int.mul_zero]
  obtain ⟨g,u,h⟩ := q.cancel i j e
  let z x := C i x * C j x
  have t : sum elems z + sum elems (fun x => z (g x)) = 0 := by
    rw [← sum_add]
    exact sum_vanish _ _ h
  rw [reindex u z] at t
  change sum elems z = 0
  omega

theorem Quadratic.paley (q : Quadratic C) :
    Full (1+C) ∧ Norm (1+C) (size α) := by
  constructor
  · intro i j
    by_cases e : i = j
    · subst j; simp [LocalFrames.Sign,(q.entries i i).2 (by simp)]
    · rw [add_at,one_at,if_neg e,Int.zero_add]; exact (q.entries i j).1 e
  apply norm_of_rows
  rw [tr_add,tr_one,add_mul,one_mul,mul_add,mul_one,q.gram.rows]
  ext i j
  simp only [add_at,tr_at,scale_at,one_at,q.minus i j]
  split <;> simp <;> omega

def mono (f : α → α) (v : α → Int) : Mat α :=
  ⟨fun i j => if f i = j then v i else 0⟩

theorem mono_left (f : α → α) (v : α → Int) (M : Mat α) (i j : α) :
    (mono f v * M) i j = v i * M (f i) j := by
  rw [mul_at,sum_single elems nodup (f i) (mem _)]
  · simp [mono]
  · intro l ne; simp [mono,Ne.symm ne]

theorem mono_right (f : α → α) (v : α → Int) (M : Mat α) (i j : α) :
    (M * (mono f v)ᵀ) i j = M i (f j) * v j := by
  rw [mul_at,sum_single elems nodup (f j) (mem _)]
  · simp [mono]
  · intro l ne; simp [mono,Ne.symm ne]

theorem mono_norm (a : Unique f) (s : ∀ i, Sign (v i)) :
    Norm (mono f v) 1 := by
  apply norm_of_rows
  ext i j
  rw [mono_left]
  by_cases h : j = i
  · subst j
    rcases s i with k|k <;> simp [mono,k]
  · simp [mono,a.eq,h,Ne.symm h]

theorem mono_full (f : α → α) (s : ∀ i, Sign (v i)) (h : Full C) :
    Full (C * (mono f v)ᵀ) := by
  intro i j
  rw [mono_right]; exact LocalFrames.Sign.prod (h _ _) (s j)

theorem mono_rule (a : Unique f) (s : ∀ i, Sign (v i))
    {X Y : Mat α} (d : ∀ i j, v i * v j * X (f i) (f j) = Y i j) :
    mono f v * X = Y * mono f v := by
  apply rows_cancel (by decide : (1:Int) ≠ 0) (mono_norm a s).rev
  rw [assoc Y,(mono_norm a s).rows,mul_scale,mul_one]
  ext i j
  rw [mono_right,mono_left,scale_at,Int.one_mul,← d]
  ac_rfl

end Skew.Band
