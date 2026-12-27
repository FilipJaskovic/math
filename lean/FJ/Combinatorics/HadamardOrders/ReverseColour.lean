import FJ.Combinatorics.HadamardOrders.ColourMask

/-! The second Gram identity of the colour selector. The nine small
matrix comparisons below use the same integer arrays as the first one. -/
namespace Skew.Opposite
open Split Poly Growth
set_option maxRecDepth 10000
set_option maxHeartbeats 30000000

def back (i j : Bool) := (d j i)ᵀ

theorem back_links (i j : Bool) : Links rightTile.base leftTile.base (back i j) := by
  have p := links_d j i
  have e := congrArg tr p.skew
  have f := congrArg tr p.sym
  rw [tr_mul,tr_neg,tr_mul,rightTile.base.ht,leftTile.base.ht,mul_neg,neg_mul,neg_neg] at e
  rw [tr_mul,tr_mul,rightTile.base.tt,leftTile.base.tt] at f
  exact ⟨e.symm,f.symm⟩

def colGram (i k : Bool) := back i false * (back k false)ᵀ

theorem back_same (i j k : Bool) : back i j * (back k j)ᵀ = colGram i k := by
  cases j
  · rfl
  · cases i <;> cases k <;> apply eq32 <;> decide +kernel

theorem back_zero (i k : Bool) : back i false * (back k true)ᵀ = 0 := by
  cases i <;> cases k <;> apply eq32 <;> decide +kernel

theorem back_norm : colGram false false + colGram true true = 16 •ₘ (1 : Mat J) := by
  apply eq32
  decide +kernel

def reverseColour : Masks Bool J 32 16 where
  L := rightTile.base
  R := leftTile.base
  B := back
  E := colGram
  link := back_links
  same := back_same
  diff := by
    intro i j k l h
    cases j <;> cases l <;>
      first | contradiction | exact back_zero i k | exact flip_zero (back_zero k i)
  norm := by rw [total_bool]; exact back_norm

end Skew.Opposite
