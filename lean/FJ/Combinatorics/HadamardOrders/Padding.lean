import FJ.Combinatorics.HadamardOrders.Numbering
import FJ.Combinatorics.HadamardOrders.BandBasis
import FJ.Combinatorics.HadamardOrders.Turn

/-! Expand one block bit into three bits. A Walsh sandwich with F
keeps one input entry, with a sign, in each output position. -/
namespace Skew.Band
open Index Poly Numbering Block
set_option linter.unusedSectionVars false

variable {α β : Type} [Index α] [DecidableEq α] [Index β] [DecidableEq β]
  {q : Int}

theorem replace_mul {f : β → α} (e : Unique f) (X Y : Mat α) :
    change f X * change f Y = change f (X * Y) := by
  ext i j
  exact reindex e (fun x => X (f i) x * Y x (f j))

theorem replace_tr (f : β → α) (X : Mat α) :
    (change f X)ᵀ = change f Xᵀ := rfl

theorem norm_one : Norm (1 : Mat α) 1 := by constructor <;> ext <;> simp

theorem norm_of_rows {X : Mat α} (t : X * Xᵀ = q •ₘ 1) : Norm X q :=
  ⟨t,flip_gram t⟩

theorem tensor_weight (p : Int) (X : Mat α) (Y : Mat β) :
    (p •ₘ X) ⊗ Y = p •ₘ (X ⊗ Y) := by ext; simp [Int.mul_assoc]

theorem weight_tensor (p : Int) (X : Mat α) (Y : Mat β) :
    X ⊗ (p •ₘ Y) = p •ₘ (X ⊗ Y) := by ext; simp [Int.mul_left_comm]

theorem norm_left {X : Mat α} (n : Norm X q) :
    Norm (X ⊗ (1 : Mat β)) q := by
  simpa using tensor_norm n (norm_one (α:=β))

theorem norm_right {Y : Mat β} (n : Norm Y q) :
    Norm ((1 : Mat α) ⊗ Y) q := by
  simpa using tensor_norm (norm_one (α:=α)) n

theorem signs_tensor {X : Mat α} {Y : Mat β} (h : Full X) (k : Full Y) :
    Full (X ⊗ Y) :=
  fun i j => LocalFrames.Sign.prod (h i.1 j.1) (k i.2 j.2)

abbrev Four := Fin 4

def little : Mat Four := ⟨fun i j => parity
  (i.val / 2 * (j.val / 2) + (i.val % 2) * (j.val % 2))⟩

theorem little_norm : Norm little 4 := by
  apply norm_of_rows
  exact Mat.ext (show ∀ i j, (little * littleᵀ) i j = (4 •ₘ 1 : Mat Four) i j by decide +kernel)

def asBit (a : Nat) : Bool := decide (a = 1)
def bits (i : Eight) : Bool × Four := (asBit (upper i),⟨i.val%4,by omega⟩)
def merge (x : Bool × Four) : Eight :=
  ⟨(if x.1 then 4 else 0)+x.2.val,by split <;> omega⟩

def expandAt (x : α × Eight) : (Bool × α) × Four :=
  ((bits x.2 |>.1, x.1),(bits x.2).2)

theorem expand_unique : Unique (expandAt (α:=α)) := by
  have a : ∀ i, merge (bits i) = i := by decide +kernel
  have b : ∀ j, bits (merge j) = j := by
    rintro ⟨i,j⟩; revert j; cases i <;> decide +kernel
  refine Unique.inv _ (fun x => (x.1.2,merge (x.1.1,x.2))) ?_ ?_
  · rintro ⟨i,j⟩; exact Prod.ext rfl (a j)
  · rintro ⟨⟨i,j⟩,k⟩; simp [expandAt,b]

def lift (X : Mat (Bool × α)) := change expandAt (X ⊗ little)
def picked (X : Mat (Bool × α)) : Mat (α × Eight) := ⟨fun i j =>
  wt i.2 j.2 * X (asBit (rowBit i.2 j.2),i.1) (asBit (rowBit j.2 i.2),j.1)⟩

def baseF (α : Type) [DecidableEq α] := (1 : Mat α) ⊗ F

theorem baseF_symm : (baseF α)ᵀ = baseF α := by rw [baseF,tr_tensor,tr_one,F_symm]
theorem baseF_norm : Norm (baseF α) 8 := norm_right F_norm

theorem lift_norm {X : Mat (Bool × α)} (n : Norm X q) : Norm (lift X) (q*4) :=
  norm expand_unique (tensor_norm n little_norm)

theorem lift_at (X : Mat (Bool × α)) (x y : α) :
    atSite (lift X) x y = padded (fun i j => X (asBit i,x) (asBit j,y)) := by
  ext i j
  rw [padded_at]
  have h : ∀ a b, little (bits a).2 (bits b).2 = parity
      (mid a * mid b + low a * low b) := by decide +kernel
  change X ((bits i).1,x) ((bits j).1,y) * little (bits i).2 (bits j).2 = _
  rw [h]; rfl

theorem lifted_sign {X : Mat (Bool × α)} (h : Full X) : Full (lift X) := by
  intro i j
  exact LocalFrames.Sign.prod (h _ _) (show LocalFrames.Sign (little _ _) by
    simp only [LocalFrames.Sign,little,parity]; split <;> simp)

theorem picked_sign {X : Mat (Bool × α)} (h : Full X) : Full (picked X) := by
  intro i j
  have s (p q : Eight) : LocalFrames.Sign (wt p q) := by
    unfold LocalFrames.Sign wt parity; split <;> simp
  exact LocalFrames.Sign.prod (s _ _) (h _ _)

theorem select_one (X : Mat (Bool × α)) :
    baseF α * lift X * baseF α = 8 •ₘ picked X := by
  apply block_ext
  intro x y
  rw [baseF,site_right,site_left,lift_at,site_scale]
  ext i j
  have e := signed_block (fun a b => X (asBit a,x) (asBit b,y)) i j
  rw [F_symm,Int.mul_assoc] at e
  exact e

theorem exchange (X : Mat (Bool × α)) :
    lift X * baseF α = baseF α * picked X := by
  apply Growth.cancel (n:=8) (by decide)
  have f := (baseF_norm (α:=α)).rows
  rw [baseF_symm] at f
  rw [← mul_scale (baseF α),← select_one,← assoc,← assoc,f,scale_mul,one_mul,scale_mul]

theorem lift_left (A : Mat α) (X : Mat (Bool × α)) :
    (A ⊗ 1) * lift X = lift ((1 ⊗ A) * X) := by
  have e : A ⊗ (1 : Mat Eight) = change expandAt (((1 : Mat Bool) ⊗ A) ⊗ (1 : Mat Four)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    have d := (expand_unique (α:=α)).eq (i,j) (i,l)
    simp only [expandAt,Prod.mk.injEq, and_true] at d
    simp only [tensor_at,one_at,change,expandAt]
    split <;> split <;> split <;> simp_all
  rw [e,lift,lift,replace_mul expand_unique,tensor_mul,one_mul]

end Skew.Band
