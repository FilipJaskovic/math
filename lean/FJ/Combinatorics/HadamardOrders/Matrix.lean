import Std
namespace Skew
set_option linter.unusedSectionVars false

class Index (α : Type) where
  elems : List α
  nodup : elems.Nodup
  mem : ∀ x, x ∈ elems
open Index

instance (n : Nat) : Index (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

variable {α β : Type}

def pairs (l : List α) (r : List β) := l.flatMap fun x => r.map (x, ·)

theorem pairs_nodup {l : List α} {r : List β} (hl : l.Nodup) (hr : r.Nodup) :
    (pairs l r).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    apply List.nodup_append.mpr
    refine ⟨?_, ih hl, ?_⟩
    · clear ih
      induction r with
      | nil => simp
      | cons y r ih =>
        simp only [List.nodup_cons, List.map_cons] at hr ⊢
        exact ⟨by simpa using hr.1, ih hr.2⟩
    · simp only [List.mem_map]
      grind

instance [Index α] [Index β] : Index (α × β) where
  elems := pairs elems elems
  nodup := pairs_nodup nodup nodup
  mem x := List.mem_flatMap.mpr ⟨x.1, mem _, List.mem_map.mpr ⟨x.2,mem _,rfl⟩⟩

def size (α : Type) [Index α] := (elems (α := α)).length
@[simp] theorem size_fin (n : Nat) : size (Fin n) = n := List.length_finRange
@[simp] theorem size_prod [Index α] [Index β] : size (α × β) = size α * size β := by
  change (pairs elems elems : List (α × β)).length = _
  unfold size
  induction (elems (α := α)) with
  | nil => simp [pairs]
  | cons x l ih => simp [pairs, Nat.succ_mul, Nat.add_comm] at ih ⊢; omega

def sum (l : List α) (f : α → Int) := (l.map f).sum
theorem sum_add (l : List α) (f g : α → Int) :
    sum l (fun x => f x + g x) = sum l f + sum l g := by
  induction l <;> simp [sum] at * <;> omega
theorem sum_scale (l : List α) (a : Int) (f : α → Int) :
    sum l (fun x => a * f x) = a * sum l f := by
  induction l <;> simp [sum, Int.mul_add] at * <;> grind
theorem sum_pair (l : List α) (r : List β) (f : α → Int) (g : β → Int) :
    sum (pairs l r) (fun x => f x.1 * g x.2) = sum l f * sum r g := by
  induction l with
  | nil => simp [pairs, sum]
  | cons x l ih =>
    change sum (r.map (x, ·) ++ pairs l r) _ = _
    have h := sum_scale r (f x) g
    simp [sum, Function.comp_def, Int.add_mul] at h ih ⊢
    grind

theorem sum_delta [DecidableEq α] (l : List α) (hl : l.Nodup) (x : α) (f : α → Int) :
    sum l (fun y => if x = y then f y else 0) = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp [sum]
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp hl
    simp only [sum, List.map_cons, List.sum_cons, List.mem_cons] at ih ⊢
    rw [ih hl]
    split <;> grind

variable [Index α] [Index β] [DecidableEq α] [DecidableEq β]

structure Mat (α : Type) where
  at' : α → α → Int

instance : CoeFun (Mat α) (fun _ => α → α → Int) := ⟨Mat.at'⟩
@[ext] theorem Mat.ext {X Y : Mat α} (h : ∀ i j, X i j = Y i j) : X = Y := by
  cases X; cases Y; congr; exact funext fun i => funext (h i)

instance : Add (Mat α) := ⟨fun X Y => ⟨fun i j => X i j + Y i j⟩⟩
instance : Neg (Mat α) := ⟨fun X => ⟨fun i j => -X i j⟩⟩
instance : Zero (Mat α) := ⟨⟨fun _ _ => 0⟩⟩
instance : One (Mat α) := ⟨⟨fun i j => if i = j then 1 else 0⟩⟩
instance : Mul (Mat α) := ⟨fun X Y => ⟨fun i j => sum elems (fun k => X i k * Y k j)⟩⟩
def tr (X : Mat α) : Mat α := ⟨fun i j => X j i⟩
def scale (a : Int) (X : Mat α) : Mat α := ⟨fun i j => a * X i j⟩
def tensor (X : Mat α) (Y : Mat β) : Mat (α × β) :=
  ⟨fun i j => X i.1 j.1 * Y i.2 j.2⟩
infixl:72 " ⊗ " => tensor
postfix:max "ᵀ" => tr
infixr:73 " •ₘ " => scale

variable (X Y Z : Mat α) (A B : Mat β) (a b : Int)
@[simp] theorem add_at (i j) : (X + Y) i j = X i j + Y i j := rfl
@[simp] theorem neg_at (i j) : (-X) i j = -X i j := rfl
@[simp] theorem zero_at (i j : α) : (0 : Mat α) i j = 0 := rfl
@[simp] theorem one_at (i j : α) : (1 : Mat α) i j = if i = j then 1 else 0 := rfl
theorem mul_at (i j) : (X * Y) i j = sum elems (fun k => X i k * Y k j) := rfl
@[simp] theorem tr_at (i j) : Xᵀ i j = X j i := rfl
@[simp] theorem scale_at (i j) : (a •ₘ X) i j = a * X i j := rfl
@[simp] theorem tensor_at (i j) : (X ⊗ A) i j = X i.1 j.1 * A i.2 j.2 := rfl

theorem add_mul : (X + Y) * Z = X * Z + Y * Z := by
  ext i j; simp [mul_at, Int.add_mul, sum_add]
theorem mul_add : X * (Y + Z) = X * Y + X * Z := by
  ext i j; simp [mul_at, Int.mul_add, sum_add]
theorem scale_mul : (a •ₘ X) * Y = a •ₘ (X * Y) := by
  ext i j; simp [mul_at, Int.mul_assoc, sum_scale]
theorem mul_scale : X * (a •ₘ Y) = a •ₘ (X * Y) := by
  ext i j; simp only [mul_at, scale_at, Int.mul_left_comm (X i _) a, sum_scale]
theorem neg_mul : (-X) * Y = -(X * Y) := by
  have e : -X = (-1) •ₘ X := by ext; simp
  rw [e, scale_mul]; ext; simp
theorem mul_neg : X * (-Y) = -(X * Y) := by
  have e : -Y = (-1) •ₘ Y := by ext; simp
  rw [e, mul_scale]; ext; simp
theorem ite_mul {p : Prop} [Decidable p] (n : Int) :
    (if p then (1:Int) else 0) * n = if p then n else 0 := by split <;> simp
theorem mul_ite {p : Prop} [Decidable p] (n : Int) :
    n * (if p then (1:Int) else 0) = if p then n else 0 := by split <;> simp
@[simp] theorem one_mul : 1 * X = X := by
  ext i j; simp [mul_at, ite_mul, sum_delta elems nodup, mem]
@[simp] theorem mul_one : X * 1 = X := by
  ext i j; simp [mul_at, mul_ite, eq_comm (b := j), sum_delta elems nodup, mem]
@[simp] theorem tr_tr : Xᵀᵀ = X := rfl
@[simp] theorem tr_one : (1 : Mat α)ᵀ = 1 := by ext; simp [eq_comm]
@[simp] theorem tr_neg : (-X)ᵀ = -Xᵀ := rfl
@[simp] theorem tr_add : (X + Y)ᵀ = Xᵀ + Yᵀ := rfl
theorem tr_mul : (X * Y)ᵀ = Yᵀ * Xᵀ := by ext; simp [mul_at, Int.mul_comm]
@[simp] theorem tr_tensor : (X ⊗ A)ᵀ = Xᵀ ⊗ Aᵀ := rfl
@[simp] theorem tensor_one : (1 : Mat α) ⊗ (1 : Mat β) = 1 := by
  ext ⟨i,j⟩ ⟨u,v⟩; simp; split <;> simp_all
theorem tensor_mul : (X ⊗ A) * (Y ⊗ B) = (X * Y) ⊗ (A * B) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  simp only [mul_at,tensor_at]
  rw [← sum_pair]
  apply congrArg (sum (pairs elems elems))
  funext p; grind

end Skew
