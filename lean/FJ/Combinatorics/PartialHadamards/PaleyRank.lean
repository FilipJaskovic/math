import FJ.Combinatorics.PartialHadamards.PaleyFrame
import FJ.Combinatorics.PartialHadamards.PaleyOmega

/-!
# Rank witnesses for the replacement

Modulo the Paley code every replacement row is a combination of the
first three. A right inverse on three Paley rows shows that the three
coordinates are independent.
-/

namespace FJ.Combinatorics.PartialHadamards.Paley

open FJ.Lattices.LongShadows

/-- Decimal digits give the coefficients on rows 0, 1, 2 of R. -/
def relationDigits : Vector Nat 23 :=
  #v[100, 010, 001, 344, 452, 216, 255, 000, 035, 251, 032, 065,
     316, 455, 313, 000, 564, 516, 330, 052, 623, 065, 635]

def combination (j : Fin 23) : IntVec 28 :=
  let d := relationDigits.get j
  addInt (smulInt (d / 100 : Nat) (R 0))
    (addInt (smulInt (d / 10 % 10 : Nat) (R 1)) (smulInt (d % 10 : Nat) (R 2)))

theorem relation_mem : ∀ j, subInt (R j) (combination j) ∈ H := by
  simp only [mem_H]
  decide +kernel

/-- Columns of a right inverse of the leading three-by-three block
of RFᵀ modulo seven. -/
def witness (i : Fin 3) : IntVec 28 :=
  let a := (#v[4,0,0] : Vector Int 3).get i
  let b := (#v[1,6,1] : Vector Int 3).get i
  let c := (#v[2,5,1] : Vector Int 3).get i
  addInt (smulInt a (F 0)) (addInt (smulInt b (F 1)) (smulInt c (F 2)))

theorem witness_mem (i : Fin 3) : witness i ∈ H := by
  have hf (j : Fin 23) : F j ∈ H :=
    (mem_rows.mp (H₀_mem ⟨5+j.val, by omega⟩)).1.1
  simp only [witness]
  apply H.add_mem
  · apply H.smul_mem; exact hf 0
  apply H.add_mem
  · apply H.smul_mem; exact hf 1
  · apply H.smul_mem; exact hf 2

theorem witness_pairings : ∀ i j : Fin 3,
    dotI (witness i) (R ⟨j.val, by omega⟩) % 7 = if i = j then 1 else 0 := by
  decide +kernel

end FJ.Combinatorics.PartialHadamards.Paley
