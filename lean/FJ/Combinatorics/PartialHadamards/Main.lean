import FJ.Combinatorics.PartialHadamards.AffineCount
import FJ.Combinatorics.PartialHadamards.Base
import FJ.Combinatorics.PartialHadamards.CodeOptima
import FJ.Combinatorics.PartialHadamards.CodeSeven
import FJ.Combinatorics.PartialHadamards.DesignArray
import FJ.Combinatorics.PartialHadamards.DesignBases
import FJ.Combinatorics.PartialHadamards.DesignTensor
import FJ.Combinatorics.PartialHadamards.Even
import FJ.Combinatorics.PartialHadamards.FiniteField
import FJ.Combinatorics.PartialHadamards.LargePhase
import FJ.Combinatorics.PartialHadamards.Local
import FJ.Combinatorics.PartialHadamards.Outer
import FJ.Combinatorics.PartialHadamards.Paley
import FJ.Combinatorics.PartialHadamards.Paths
import FJ.Combinatorics.PartialHadamards.Product
import FJ.Combinatorics.PartialHadamards.Recognize
import FJ.Combinatorics.PartialHadamards.RecoveryCost
import FJ.Combinatorics.PartialHadamards.RecoveryCount
import FJ.Combinatorics.PartialHadamards.Separation
import FJ.Combinatorics.PartialHadamards.Signs
import FJ.Combinatorics.PartialHadamards.SlicesTwo
import FJ.Combinatorics.PartialHadamards.Tensor
import FJ.Combinatorics.PartialHadamards.TwentyLetters
import FJ.Combinatorics.PartialHadamards.TwentyMinimum

/-!
# Partial Hadamard matrices and self-dual codes

The rank consequences use the theta input of the lattice paper. The
extension and index calculations, Bessel bound, lower equality cases
and the path and construction lemmas are independent of it.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows IntLattice

variable {m n : Nat} {E : ModCode m n}

/-- The fixed-code estimate at odd modulus. -/
theorem ModCode.IsCode.row_bounds (θ : ThetaBound) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    8 * E.d ≤ E.r ∧ E.r ≤ 23 * E.d :=
  hE.row_bounds_of_rank (rank_bound θ) hn hm hodd

/-- The upper endpoint identifies the reduced lattice. -/
theorem ModCode.IsCode.row_eq (θ : ThetaBound) (hE : E.IsCode)
    (hn : n = 4*m) (hm : 3 ≤ m) (hodd : m%2 = 1) :
    E.r = 23 * E.d ↔ LatticeEquiv (hE.lattice hn hm hodd).reducedLattice (orthPow O23 E.d) :=
  hE.row_eq_of_rank (rank_eq θ) hn hm hodd

/-- The half-row version for arbitrary positive modulus. -/
theorem ModCode.IsAdmissible.row_bounds (θ : ThetaBound) (hE : E.IsAdmissible)
    (hn : n = 4*m) (hm : 0 < m) :
    8 * E.dA ≤ E.rA ∧ E.rA ≤ 23 * E.dA :=
  hE.row_bounds_of_rank (rank_bound θ) hn hm

end FJ.Combinatorics.PartialHadamards
