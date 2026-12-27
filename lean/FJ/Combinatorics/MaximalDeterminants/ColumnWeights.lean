import FJ.Combinatorics.MaximalDeterminants.PartitionSums

/-! The masked bilinear estimate, written first as a sum over columns
and then as a sum over the rows from which it can be computed. -/

namespace FJ.MaxDet.Recovery

open Coin

variable {α β γ : Type} {R : List α} {C : List β} {S F X : Matrix α β}
  {i : α} {j : β} {n k : Rat}

def keep (f : β → γ) (x : γ → Bool) (F : Matrix α β) : Matrix α β :=
  fun i j => bit x (f j)*F i j

def sketch (R : List α) (C : List β) (S F : Matrix α β) (f : β → γ) (x : γ → Bool) :=
  mm R (mm C S (transpose (keep f x F))) S

def columnTerms (R : List α) (S F : Matrix α β) (i : α) (j : β) :=
  fun a => S i a * mm R (transpose F) S a j

theorem sketch_total (R : List α) (C : List β) (S F : Matrix α β) (f : β → γ)
    (x : γ → Bool) (i : α) (j : β) :
    sketch R C S F f x i j = total C (fun a => bit x (f a)*columnTerms R S F i j a) := by
  rw [sketch,mm_assoc]
  apply total_congr
  intro a _
  have e : mm R (transpose (keep f x F)) S a j = bit x (f a) * mm R (transpose F) S a j := by
    unfold mm transpose keep
    simp only [Rat.mul_assoc,mul_total]
  rw [e,columnTerms]; grind

theorem sketch_bias [DecidableEq γ] {G : List γ} {f : β → γ} {B : Rat}
    (q : Groups C G f B) (e : C.Nodup) (R : List α) (S X : Matrix α β) (c : Coin)
    (x : γ → Bool) (i : α) (j : β) :
    c.centered G (fun g => total (slice C f g) (columnTerms R S (subM X S) i j)) x =
      sketch R C S (subM X S) f x i j-c.p*estimate R C S X i j := by
  rw [q.center e,sketch_total]; rfl

theorem column_budget (h : Signs S R C) (hi : i ∈ R) (F : Matrix α β) (j : β) :
    dot C (columnTerms R S F i j) (columnTerms R S F i j) =
      gram C (transpose (mm R (transpose F) S)) j j := by
  exact total_congr fun a ha => (h i hi a ha).square_mul _

theorem keep_energy (R : List α) (C : List β) (F : Matrix α β) (f : β → γ) (x : γ → Bool) :
    energy R C (keep f x F) ≤ energy R C F := by
  rw [energy_sum,energy_sum]
  apply total_mono
  intro i _
  apply total_mono
  intro j _
  unfold keep bit; split
  · rw [Rat.one_mul]; exact Rat.le_refl
  rw [Rat.zero_mul,Rat.mul_zero]; exact sq_nonneg _

theorem sketch_cost (op : OpBound R C S (2*n)) (p : 0 < n) (cost : energy R C F ≤ k*n)
    (f : β → γ) (x : γ → Bool) :
    energy R R (mm C S (transpose (keep f x F))) ≤ 2*k*n*n := by
  refine Rat.le_trans (op.left_product (by grind) _ _) ?_
  rw [← energy_transpose]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (keep_energy _ _ _ _ _) cost)
    (by grind)) (by grind)

end FJ.MaxDet.Recovery
