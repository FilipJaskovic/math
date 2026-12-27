import FJ.Combinatorics.PartialHadamards.DesignCore

/-!
# The skew core for the earlier row recursions

Each mask gives the negative entries of one row, starting with the
least significant bit. The diagonal is set to zero separately.
-/
namespace FJ.Combinatorics.PartialHadamards.Slices

open FJ.Lattices.LongShadows

def gMask (i : Fin 27) : Nat :=
  [0x3f6a0c8, 0x60df099, 0x0f848bb, 0x07d7b40, 0x7c81d49, 0x012be5b, 0x31e5c86,
   0x18e6738, 0x4c67067, 0x19d8157, 0x730630f, 0x46e8783, 0x1c1ee85, 0x6aaca54,
   0x7570a31, 0x45345dc, 0x2242df5, 0x2e5161e, 0x578b434, 0x2b3d521, 0x5a33992,
   0x340d3f2, 0x69926e2, 0x525cc6a, 0x24ba92e, 0x4949bac, 0x12b12ed][i.val]

def gRow (i j : Fin 27) : Int :=
  if i = j then 0 else if (gMask i).testBit j.val then -1 else 1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
def G : SkewCore 27 where
  Q := gRow
  skew := by decide +kernel
  offDiag i j h := by simp [gRow, h]
  rowSum := by decide +kernel
  gram := by decide +kernel

end FJ.Combinatorics.PartialHadamards.Slices
