import FJ.Combinatorics.HadamardOrders.Masks

/-! A sum of tensor blocks contracts the shared column label.
The multiplier is the sum of the diagonal Gram matrices. -/
namespace Skew.Masks
open Poly Index
open scoped Classical
set_option linter.unusedSectionVars false

variable {α β I : Type} [Index α] [Index β] [Index I]
  [DecidableEq α] [DecidableEq β] {k v : Nat} {r a : Int}
variable (A : Masks I α k r)

def row (W : I → I → Mat β) (i : I) := total fun j => A.B i j ⊗ W i j
def weave (W : I → I → Mat β) := total (A.row W)

theorem tr_total (f : I → Mat β) : (total f)ᵀ = total (fun i => (f i)ᵀ) := rfl
theorem neg_total (f : I → Mat β) : -(total f) = total (fun i => -(f i)) := by
  ext i j
  simp only [neg_at,total_at]
  simpa using (sum_scale elems (-1) (fun t => f t i j)).symm

theorem row_mul (W : I → I → Mat β) (i u : I) :
    A.row W i * (A.row W u)ᵀ =
    A.E i u ⊗ total (fun j => W i j * (W u j)ᵀ) := by
  rw [row,row,tr_total,← total_mul,← total_tensor]
  apply total_congr
  intro j
  rw [← mul_total,total_at_one j]
  · rw [tr_tensor,tensor_mul,A.same]
  · intro l ne
    rw [tr_tensor,tensor_mul,A.diff _ _ _ _ (Ne.symm ne),zero_tensor]

theorem gram (W : I → I → Mat β)
    (H : ∀ i u, total (fun j => W i j * (W u j)ᵀ) =
      if i = u then a •ₘ (1 : Mat β) else 0) :
    A.weave W * (A.weave W)ᵀ = (r*a) •ₘ 1 := by
  rw [weave,tr_total,← total_mul,← scales (α:=α) (β:=β),← A.norm,← left_sum]
  apply total_congr
  intro i
  rw [← mul_total,total_at_one i]
  · rw [row_mul,H,if_pos rfl]
  · intro u ne
    rw [row_mul,H,if_neg (Ne.symm ne),tensor_zero]

def frames (v : Nat) : Coupled v k (α × Fin v) where
  left := A.L.over v
  right := A.R.over v
  same := rfl

theorem weave_skew (W : I → I → Mat (Fin v)) :
    (A.frames v).left.L * A.weave W = -(A.weave W * (A.frames v).right.L) := by
  change (A.L.H ⊗ (1 : Mat (Fin v))) * A.weave W =
    -(A.weave W * (A.R.H ⊗ (1 : Mat (Fin v))))
  simp only [weave,row,← mul_total,← total_mul,neg_total,tensor_mul,
    (A.link _ _).skew,one_mul,mul_one,neg_tensor]

theorem weave_sym (W : I → I → Mat (Fin v)) :
    (A.frames v).left.S * A.weave W = A.weave W * (A.frames v).right.S := by
  change (A.L.T ⊗ (1 : Mat (Fin v))) * A.weave W =
    A.weave W * (A.R.T ⊗ (1 : Mat (Fin v)))
  simp only [weave,row,← mul_total,← total_mul,tensor_mul,
    (A.link _ _).sym,one_mul,mul_one]

theorem at_one (W : I → I → Mat β) (x y : α) (s t : β) (i j : I)
    (h : Sign (A.B i j x y * W i j s t))
    (z : ∀ a b, ¬ (a = i ∧ b = j) → A.B a b x y * W a b s t = 0) :
    Sign (A.weave W (x,s) (y,t)) := by
  simp only [weave,row,total_at,tensor_at]
  rw [sum_single elems nodup i (mem _)]
  · rw [sum_single elems nodup j (mem _)]
    · exact h
    · exact fun b ne => z i b (by grind)
  · intro a ne
    exact sum_vanish _ _ (fun b => z a b (by grind))

theorem vanish (W : I → I → Mat β) (x y : α) (s t : β)
    (z : ∀ a b, W a b s t = 0) : A.weave W (x,s) (y,t) = 0 := by
  simp only [weave,row,total_at,tensor_at,z,Int.mul_zero]
  exact sum_vanish _ _ (fun _ => sum_vanish _ _ (fun _ => rfl))

end Skew.Masks
