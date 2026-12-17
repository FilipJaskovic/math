import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Profiles
import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Partition

/-! Grouping equal prescribed sizes. P sends an index to its label t. The
two sets R(t) and S(t) contribute to the lower total and to the wellordered
multiplicity respectively. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def labels (P F : Fin n) : Formula n :=
  .all (.all (.all (.all (.all (.all
    ((entry (up6 P) v5 v1).imp ((entry (up6 P) v4 v0).imp
      ((entry (up6 F) v5 v3).imp ((entry (up6 F) v4 v2).imp
        ((eq v1 v0).iff (sameSize v3 v2)))))))))))

theorem sat_labels (P F : Fin n) :
    Sat (labels P F) v ↔
      ∀ i j a b t u, Material.edge (v P) i t → Material.edge (v P) j u →
        Material.edge (v F) i a → Material.edge (v F) j b → (t = u ↔ a ≈ₛ b) := by
  simp only [labels,sat_all,sat_imp,sat_entry,sat_iff,sat_eq,sat_same,up6,up5,up4,
    v5,v4,v3,v2,v1,v0,entryAt,zeroAt]

def assigned (P F A : Fin n) : Formula n :=
  .all (.all (.all (.all
    ((entry (up4 P) v3 v2).imp ((entry (up4 F) v3 v1).imp
      ((entry (up4 A) v2 v0).imp (sameSize v1 v0)))))))

theorem sat_assigned (P F A : Fin n) :
    Sat (assigned P F A) v ↔
      ∀ i t x a, Material.edge (v P) i t → Material.edge (v F) i x →
        Material.edge (v A) t a → x ≈ₛ a := by
  simp only [assigned,sat_all,sat_imp,sat_entry,sat_same,up4,v3,v2,v1,v0,entryAt,zeroAt]

def multiplicity (y J a H : Fin n) : Formula n :=
  .ex (.ex (.and (copies (up2 J) (up2 H) v1)
    (.and (copies (up2 a) (up2 H) v0) (cartesian (up2 y) v1 v0))))

theorem sat_multiplicity (y J a H : Fin n) : Sat (multiplicity y J a H) v ↔
    ∃ d e, Copies (v J) (v H) d ∧ Copies (v a) (v H) e ∧ v y = d ⊗ e := by
  simp only [multiplicity,sat_ex,sat_and,sat_copies,sat_cartesian,up2,v1,v0,entryAt,zeroAt]

def block (P H t a x y : Fin n) : Formula n :=
  .ex (.and (fibre P.succ t.succ v0) (.and (cartesian x.succ v0 a.succ)
    (multiplicity y.succ v0 a.succ H.succ)))

def blocks (P H A R S : Fin n) : Formula n :=
  .all (.all (.all (.all ((entry (up4 A) v3 v2).imp
    ((entry (up4 R) v3 v1).imp ((entry (up4 S) v3 v0).imp
      (block (up4 P) (up4 H) v3 v2 v1 v0)))))))

theorem sat_blocks (P H A R S : Fin n) : Sat (blocks P H A R S) v ↔
    ∀ t a x y, Material.edge (v A) t a → Material.edge (v R) t x →
      Material.edge (v S) t y → ∃ J, Material.children (v P) t J ∧ x = J ⊗ a ∧
        ∃ d e, Copies J (v H) d ∧ Copies a (v H) e ∧ y = d ⊗ e := by
  simp only [blocks,block,sat_all,sat_imp,sat_entry,sat_ex,sat_and,sat_fibre,sat_cartesian,
    sat_multiplicity,up4,v3,v2,v1,v0,entryAt,zeroAt]

end ChoiceProofs.Logic.Paper
