import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Profiles

/-! The long power calculation for all wellorderable lengths at least K. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def rightMultiple (X T B : Fin n) : Formula n :=
  .ex ((cartesian v0 T.succ B.succ).and (sameSize X.succ v0))

theorem sat_multiple (X T B : Fin n) : Sat (rightMultiple X T B) v ↔
    v X ≈ₛ v T ⊗ v B := by
  simp only [rightMultiple,sat_ex,sat_and,sat_cartesian,sat_same,
    v0,zeroAt,entryAt,exists_eq_left]

def powerScale (K B H : Fin n) : Formula n :=
  .all ((wellord v0).imp ((smaller K.succ v0).imp
    (.ex ((powerset v0 v1).and (.ex (.and (width v1 v0)
      (.and (exponent v2 (up3 H) v1) (.and (exponent v2 (up3 B) v1)
        (rightMultiple v1 v0 (up3 B))))))))))

variable [Base V]

theorem sat_powerScale (K B H : Fin n) : Sat (powerScale K B H) v ↔
    ∀ L, WO L → v K ≼ L → ∃ T, Width (power L) T ∧
      functions L (v H) ≈ₛ power L ∧ functions L (v B) ≈ₛ power L ∧
        power L ≈ₛ T ⊗ v B := by
  simp only [powerScale,sat_all,sat_imp,sat_wellord,sat_smaller,sat_ex,sat_and,
    sat_powerset,sat_width,sat_exponent,sat_multiple,v2,v1,v0,up3,zeroAt,entryAt,
    exists_eq_left]

end ChoiceProofs.Logic.Paper
