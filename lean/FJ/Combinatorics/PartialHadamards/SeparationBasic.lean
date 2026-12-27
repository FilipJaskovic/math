import FJ.Combinatorics.PartialHadamards.OuterData

/-!
# Local signs and separation

Use actual sign vectors with both orientations. The same definition
applies after a local code changes, with the normalization held fixed.
-/

namespace FJ.Combinatorics.PartialHadamards.OuterDesign

open FJ.Lattices.LongShadows

variable {p q u N : Nat} (D : OuterDesign q u N)

/-- The sign is obtained at a single position, from a local sign
perpendicular to every counted row there. -/
def Local (δ : IntVec (N*q)) (B : Fin N → ModCode p (q+1)) (x : IntVec (N*q)) : Prop :=
  ∃ i f, IsSign f ∧ (∀ y, IsRow (B i) y → dotI f y = 0) ∧ D.embed δ i f = x

/-- All signs perpendicular to the counted global rows are local. -/
def Separates (δ : IntVec (N*q)) (B : Fin N → ModCode p (q+1)) : Prop :=
  ∀ x, IsSign x → (∀ y, IsRow (D.code δ B) y → dotI x y = 0) → D.Local δ B x

/-- No nontrivial linear relation modulo r among the rows of Y in P.
Coefficients and their sums are represented by arbitrary integer lifts. -/
def IndependentMod (P : Fin N → Prop) (r : Nat) : Prop :=
  ∀ z : IntVec N, (∀ i, ¬ P i → z i = 0) →
    (∀ j, (r : Int) ∣ linCombInt z D.Y j) → ∀ i, (r : Int) ∣ z i

end FJ.Combinatorics.PartialHadamards.OuterDesign
