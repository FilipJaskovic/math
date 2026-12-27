import FJ.Combinatorics.HadamardOrders.GrowthSupport

/-! The two-dimensional selector with one mask and no internal bits. -/
namespace Skew.Growth
open Poly Tree Index
private local instance (n : Nat) : Index (Bits n) := bitsIndex n

def walsh : Mat Bool := ⟨fun i j => if i && j then -1 else 1⟩
def skew : Mat Bool := ⟨fun i j => if i = j then 0 else if i then -1 else 1⟩
def swap : Mat Bool := ⟨fun i j => if i = j then 0 else 1⟩

def firstFrame : Base Bool 2 where
  H := skew
  T := walsh
  card := rfl
  ht := by ext i j; cases i <;> cases j <;> rfl
  tt := by ext i j; cases i <;> cases j <;> rfl
  anti := by unfold Anti; ext i j; cases i <;> cases j <;> decide +kernel
  hsq := by unfold Square; ext i j; cases i <;> cases j <;> decide +kernel
  tsq := by unfold Square; ext i j; cases i <;> cases j <;> decide +kernel
  hs := by intro i j; unfold On; cases i <;> cases j <;> decide +kernel
  ts := by intro i j; cases i <;> cases j <;> decide +kernel

def empty : Masks (Bits 0) Bool 2 2 where
  L := firstFrame
  R := firstFrame
  B _ _ := walsh
  E _ _ := 2 •ₘ 1
  link _ _ := ⟨firstFrame.anti,rfl⟩
  same := by intro i j u; ext a b; cases a <;> cases b <;> decide +kernel
  diff := by intro _ i _ j h; cases i; cases j; contradiction
  norm := by
    rw [total_at_one (β:=Bits 0) () _ (by intro j h; cases j; contradiction)]

def firstLeft : Turn firstFrame where
  W := 2 •ₘ walsh
  left := by ext i j; cases i <;> cases j <;> decide +kernel
  right := by ext i j; cases i <;> cases j <;> decide +kernel
  H := -skew
  T := walsh
  hw := by ext i j; cases i <;> cases j <;> decide +kernel
  tw := by ext i j; cases i <;> cases j <;> decide +kernel
  hs := by intro i j; unfold On; cases i <;> cases j <;> decide +kernel
  ts := firstFrame.ts

def firstRight : Turn firstFrame where
  W := 2 •ₘ (swap * walsh)
  left := by ext i j; cases i <;> cases j <;> decide +kernel
  right := by ext i j; cases i <;> cases j <;> decide +kernel
  H := skew
  T := swap * walsh * swap
  hw := by ext i j; cases i <;> cases j <;> decide +kernel
  tw := by ext i j; cases i <;> cases j <;> decide +kernel
  hs := firstFrame.hs
  ts := by intro i j; cases i <;> cases j <;> decide +kernel

def start : Prepared empty where
  left := firstLeft
  right := firstRight
  row _ _ := 1
  col _ _ := swap
  both _ _ := walsh * swap
  eqRow := by rintro ⟨⟩ ⟨⟩; ext i j; cases i <;> cases j <;> decide +kernel
  eqCol := by rintro ⟨⟩ ⟨⟩; ext i j; cases i <;> cases j <;> decide +kernel
  eqBoth := by rintro ⟨⟩ ⟨⟩; ext i j; cases i <;> cases j <;> decide +kernel
  signs := by
    rintro ⟨⟩ ⟨⟩ i j; unfold SplitSign Duel On
    cases i <;> cases j <;> decide +kernel

end Skew.Growth
