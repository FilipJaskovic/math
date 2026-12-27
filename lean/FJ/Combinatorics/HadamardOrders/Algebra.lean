import FJ.Combinatorics.HadamardOrders.Seed
namespace Skew
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [Index β] [DecidableEq α] [DecidableEq β]
variable {X Y Z : Mat α} {A B : Mat β} {a b : Int}

def Anti (X Y : Mat α) := X * Y = -(Y * X)
def Comm (X Y : Mat α) := X * Y = Y * X
def Square (X : Mat α) (a : Int) := X * X = a •ₘ 1

@[simp] theorem neg_neg (X : Mat α) : - -X = X := by ext; simp
@[simp] theorem tensor_neg (X : Mat α) (A : Mat β) : X ⊗ (-A) = -(X ⊗ A) := by ext; simp [Int.mul_neg]
@[simp] theorem neg_tensor (X : Mat α) (A : Mat β) : (-X) ⊗ A = -(X ⊗ A) := by ext; simp [Int.neg_mul]
@[simp] theorem zero_mul (X : Mat α) : 0 * X = 0 := by
  have e : (0 : Mat α) = 0 •ₘ 1 := by ext; simp
  rw [e, scale_mul]; ext; simp
@[simp] theorem mul_zero (X : Mat α) : X * 0 = 0 := by
  have e : (0 : Mat α) = 0 •ₘ 1 := by ext; simp
  rw [e, mul_scale]; ext; simp

theorem Anti.swap (h : Anti X Y) : Anti Y X := by unfold Anti at *; rw [h, neg_neg]
theorem Comm.swap (h : Comm X Y) : Comm Y X := Eq.symm h
theorem Anti.add (h : Anti X Y) (g : Anti X Z) : Anti X (Y + Z) := by
  unfold Anti at *; rw [add_mul,mul_add,h,g]; ext; simp; omega
theorem Comm.add (h : Comm X Y) (g : Comm X Z) : Comm X (Y + Z) := by
  unfold Comm at *; rw [add_mul,mul_add,h,g]
theorem Anti.neg (h : Anti X Y) : Anti X (-Y) := by
  unfold Anti at *; rw [neg_mul,mul_neg,h]
theorem Comm.neg (h : Comm X Y) : Comm X (-Y) := by
  unfold Comm at *; rw [neg_mul,mul_neg,h]
theorem Anti.tensor (h : Anti X Y) (g : Comm A B) : Anti (X ⊗ A) (Y ⊗ B) := by
  unfold Anti at h ⊢; unfold Comm at g; rw [tensor_mul,tensor_mul,h,g,neg_tensor]
theorem Comm.tensorAnti (h : Comm X Y) (g : Anti A B) : Anti (X ⊗ A) (Y ⊗ B) := by
  unfold Comm at h; unfold Anti at g ⊢; rw [tensor_mul,tensor_mul,h,g,tensor_neg]
theorem Comm.tensor (h : Comm X Y) (g : Comm A B) : Comm (X ⊗ A) (Y ⊗ B) := by
  unfold Comm at *; rw [tensor_mul,tensor_mul,h,g]
theorem comm_one (X : Mat α) : Comm 1 X := by simp [Comm]
theorem comm_self (X : Mat α) : Comm X X := rfl

theorem scales (a b : Int) :
    (a •ₘ (1 : Mat α)) ⊗ (b •ₘ (1 : Mat β)) = (a*b) •ₘ 1 := by
  rw [← tensor_one (α:=α) (β:=β)]
  ext i j; simp only [tensor_at,scale_at]; grind
theorem Square.tensor (h : Square X a) (g : Square A b) :
    Square (X ⊗ A) (a*b) := by
  unfold Square at *; rw [tensor_mul,h,g,scales]
theorem Square.add (h : Square X a) (g : Square Y b) (c : Anti X Y) :
    Square (X + Y) (a+b) := by
  unfold Square at *; unfold Anti at c
  rw [mul_add,add_mul,add_mul,h,g,c]
  ext i j; simp only [add_at,scale_at,neg_at]; grind
theorem sq_one : Square (1 : Mat α) 1 := by
  unfold Square; rw [one_mul]; ext; simp

/-- The new positive shift and its transpose have square zero. -/
def plus (T : Mat α) := C ⊗ T + (C ⊗ T)ᵀ
def minus (T : Mat α) := C ⊗ T + -(C ⊗ T)ᵀ

theorem shift_nil (T : Mat α) : C ⊗ T * (C ⊗ T) = 0 := by
  rw [tensor_mul, C_sq]; ext; simp

theorem plus_minus (T : Mat α) : Anti (plus T) (minus T) := by
  have e := congrArg tr (shift_nil T)
  rw [tr_mul] at e
  unfold Anti plus minus
  simp only [add_mul,mul_add,neg_mul,mul_neg,shift_nil,e]
  ext i j; simp; omega

theorem pair_norm (T : Mat α) (h : T * Tᵀ = a •ₘ 1) (g : Tᵀ * T = a •ₘ 1) :
    C ⊗ T * (C ⊗ T)ᵀ + (C ⊗ T)ᵀ * (C ⊗ T) = (32*a) •ₘ 1 := by
  rw [tr_tensor,tensor_mul,tensor_mul,h,g,← scales (α:=F) (β:=α),← C_norm]
  ext i j; simp only [add_at,tensor_at,Int.add_mul]

theorem plus_sq (T : Mat α) (h : T * Tᵀ = a •ₘ 1) (g : Tᵀ * T = a •ₘ 1) :
    Square (plus T) (32*a) := by
  have e := congrArg tr (shift_nil T)
  rw [tr_mul] at e
  unfold Square plus
  rw [← pair_norm T h g]
  simp only [add_mul,mul_add,shift_nil,e]
  ext i j; simp; omega

theorem minus_sq (T : Mat α) (h : T * Tᵀ = a •ₘ 1) (g : Tᵀ * T = a •ₘ 1) :
    Square (minus T) (-(32*a)) := by
  have e := congrArg tr (shift_nil T)
  rw [tr_mul] at e
  have q := pair_norm T h g
  unfold Square minus
  simp only [add_mul,mul_add,neg_mul,mul_neg,shift_nil,e]
  ext i j
  have p := congrArg (fun W : Mat (F × α) => W i j) q
  simp only [add_at,neg_at,tr_at,zero_at,scale_at] at p ⊢
  grind

end Skew
