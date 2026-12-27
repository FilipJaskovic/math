import FJ.Combinatorics.PartialHadamards.DesignIntegral

/-!
# Input data for outer designs and choices of independent rows

The finite certificates use selected row and column indices, with the
integer kernel test modulo the indicated prime. In particular, column
bases are certified on the same row set at each stage.
-/
namespace FJ.Combinatorics.PartialHadamards

open FJ.Lattices.LongShadows

/-- An orthogonal design `OD(4a; a,a,a,a)`, given by its four coefficients. -/
structure BaumertHall (a : Nat) where
  A : Fin 4 → Fin (4*a) → IntVec (4*a)
  support : ∀ i j, ∃ t, (A t i j = 1 ∨ A t i j = -1) ∧ ∀ s, s ≠ t → A s i j = 0
  gram : ∀ t i j, dotI (A t i) (A t j) = if i = j then (a : Int) else 0
  mixed : ∀ t s, t ≠ s → ∀ i j, dotI (A t i) (A s j) + dotI (A s i) (A t j) = 0

/-- A choice of `r` distinct row indices. -/
structure RowSelection (N r : Nat) where
  rows : Fin r → Fin N
  inj : ∀ i j, rows i = rows j → i = j

variable {N r s q u : Nat}

def RowSelection.pred (I : RowSelection N r) (i : Fin N) : Prop := ∃ k, I.rows k = i

/-- Trivial left kernel modulo `p`. -/
def RowKernel (p : Nat) (M : Fin r → IntVec s) : Prop :=
  ∀ z : IntVec r, (∀ j, (p : Int) ∣ linCombInt z M j) → ∀ i, (p : Int) ∣ z i

/-- It suffices to test any subcollection of the columns. -/
theorem RowKernel.of_columns {p t : Nat} {M : Fin r → IntVec s} (J : Fin t → Fin s)
    (h : RowKernel p (fun i j => M i (J j))) : RowKernel p M :=
  fun z hz => h z (fun j => hz (J j))

def OuterDesign.IndexedIndependent (D : OuterDesign q u N) (I : RowSelection N r) (p : Nat) :
    Prop := RowKernel p (fun i => D.Y (I.rows i))

/-- The selected rows of a core remain independent modulo the constant row. -/
structure ProjectedRows (K : SkewCore q) (p r : Nat) where
  I : RowSelection q r
  base : Fin q
  rank : RowKernel p (fun i j => K.Q (I.rows i) j - K.Q (I.rows i) base)

/-- Four disjoint column bases on the selected rows of `Y` modulo three. -/
structure FourBases (D : OuterDesign q u N) (I : RowSelection N r) where
  cols : Fin 4 → Fin r → Fin N
  inj : ∀ t i s j, cols t i = cols s j → t = s ∧ i = j
  basis : ∀ t, RowKernel 3 (fun i j => D.Y (I.rows i) (cols t j))

/--
Each line selects 26 columns among the four 27-cores. A combination in
one field of each line has coefficient sum zero and equals the constant
column modulo three. Only the first 26 coordinates are needed.
-/
structure CoreCertificate where
  K : Fin 4 → SkewCore 27
  which : Fin 4 → Fin 26 → Fin 4
  col : Fin 4 → Fin 26 → Fin 27
  inj : ∀ l i m j, which l i = which m j → col l i = col m j → l = m ∧ i = j
  basis : ∀ l, RowKernel 3 (fun (i : Fin 26) j => (K (which l j)).Q i.castSucc (col l j))
  constants : ∀ l, ∃ (t : Fin 4) (z : IntVec 26),
    (∀ j, which l j ≠ t → z j = 0) ∧
    (3 : Int) ∣ sumFinInt z ∧
    ∀ i : Fin 26, (3 : Int) ∣ (sumFinInt (fun j => z j * (K t).Q i.castSucc (col l j)) - 1)

end FJ.Combinatorics.PartialHadamards
