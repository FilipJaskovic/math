import FJ.Combinatorics.HadamardOrders.LocalFrames
import FJ.Combinatorics.HadamardOrders.Border

/-! Integer matrices with prescribed row and column Gram matrices. -/
namespace Skew.Band
set_option linter.unusedSectionVars false

variable {α : Type} [Index α] [DecidableEq α] {X Y : Mat α} {x y : Int}

structure Norm (A : Mat α) (a : Int) : Prop where
  rows : A * Aᵀ = a •ₘ 1
  cols : Aᵀ * A = a •ₘ 1

@[simp] theorem neg_neg (X : Mat α) : - -X = X := by ext; simp
@[simp] theorem neg_zero : -(0 : Mat α) = 0 := by ext; simp
@[simp] theorem zero_mul (X : Mat α) : 0 * X = 0 := by
  have e : (0 : Mat α) = 0 •ₘ 1 := by ext; simp
  rw [e, scale_mul]; ext; simp
@[simp] theorem mul_zero (X : Mat α) : X * 0 = 0 := by
  have e : (0 : Mat α) = 0 •ₘ 1 := by ext; simp
  rw [e, mul_scale]; ext; simp
@[simp] theorem zero_add (X : Mat α) : 0 + X = X := by ext; simp
@[simp] theorem add_zero (X : Mat α) : X + 0 = X := by ext; simp
@[simp] theorem tr_zero : (0 : Mat α)ᵀ = 0 := rfl
@[simp] theorem tr_scale (q : Int) (X : Mat α) : (q •ₘ X)ᵀ = q •ₘ Xᵀ := rfl
@[simp] theorem twice (a b : Int) (X : Mat α) : a •ₘ b •ₘ X = (a*b) •ₘ X := by
  ext; simp [Int.mul_assoc]
theorem Norm.rev (h : Norm X x) : Norm Xᵀ x := ⟨h.cols,h.rows⟩
theorem Norm.prod (h : Norm X x) (g : Norm Y y) : Norm (X * Y) (x*y) := by
  constructor
  · rw [tr_mul,assoc,← assoc Y,g.rows,scale_mul,one_mul,mul_scale,h.rows,twice,Int.mul_comm y]
  · rw [tr_mul,assoc,← assoc Xᵀ,h.cols,scale_mul,one_mul,mul_scale,g.cols,twice]
theorem Norm.weight (h : Norm X x) (q : Int) : Norm (q •ₘ X) (q*q*x) := by
  constructor <;> simp only [tr_scale, scale_mul, mul_scale, h.rows, h.cols, twice, Int.mul_assoc]

end Skew.Band
