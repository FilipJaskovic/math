import FJ.Combinatorics.PartialHadamards.CodeBasic

/-!
For even modulus we impose the Type II norm condition on the whole
inverse image. At odd modulus this would exclude the vectors `m eᵢ`, so
admissibility there consists of self-duality and the all-ones condition.
-/

namespace FJ.Combinatorics.PartialHadamards.ModCode

open FJ.Lattices.LongShadows

variable {m n : Nat} {C : ModCode m n}

/-- The Type II norm condition, considered separately from self-duality. -/
def IsTypeII (C : ModCode m n) : Prop :=
  ∀ ⦃x⦄, x ∈ C → (2*(m : Int)) ∣ dotI x x

/-- The codes over which to optimize at arbitrary modulus. -/
structure IsAdmissible (C : ModCode m n) : Prop where
  code : C.IsCode
  even : m%2 = 0 → C.IsTypeII

theorem IsCode.admissible_of_odd (hC : C.IsCode) (hodd : m%2 = 1) :
    C.IsAdmissible :=
  ⟨hC, fun h => False.elim (by omega)⟩

theorem IsTypeII.norm (hC : C.IsTypeII) {x : IntVec n} (hx : x ∈ C) :
    (2*(m : Int)) ∣ dotI x x := hC hx

theorem IsTypeII.of_le {D : ModCode m n} (hD : D.IsTypeII) (hle : C ≤ D) :
    C.IsTypeII := fun {_} hx => hD (hle hx)

end FJ.Combinatorics.PartialHadamards.ModCode
