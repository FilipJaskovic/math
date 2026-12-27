import FJ.Combinatorics.PartialHadamards.CodeBasic

/-!
# Outer designs

The complementary supports and three row identities of (outer) are
independent of the choice of local code and column normalization.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

/-- Two matrices of order `N` with row weights `u` and `q*u`. -/
structure OuterDesign (q u N : Nat) where
  X : Fin N → IntVec N
  Y : Fin N → IntVec N
  complementary : ∀ i j, ((X i j = 1 ∨ X i j = -1) ∧ Y i j = 0) ∨
    (X i j = 0 ∧ (Y i j = 1 ∨ Y i j = -1))
  XX : ∀ i j, dotI (X i) (X j) = if i = j then (u : Int) else 0
  YY : ∀ i j, dotI (Y i) (Y j) = if i = j then ((q*u : Nat) : Int) else 0
  XY : ∀ i j, dotI (X i) (Y j) + dotI (Y i) (X j) = 0

end FJ.Combinatorics.PartialHadamards
