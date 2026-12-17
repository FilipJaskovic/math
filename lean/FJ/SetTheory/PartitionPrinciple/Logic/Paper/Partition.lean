import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Orders
import FJ.SetTheory.PartitionPrinciple.Cardinals.Transport

/-! The surjection, its actual fibres, and the gap for all wellordered multipliers. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

def fibre (r i U : Fin n) : Formula n :=
  .all ((mem v0 U.succ).iff (entry r.succ v0 i.succ))

theorem sat_fibre (r i U : Fin n) :
    Sat (fibre r i U) v ↔ Material.children (v r) (v i) (v U) := by
  simp only [fibre,sat_all,sat_iff,sat_mem,sat_entry,v0,zeroAt,entryAt,Material.children]

def ontoWithFibres (B H : Fin n) : Formula n :=
  .ex (.and (functionGraph v0 B.succ H.succ)
    (.and (surjective v0 H.succ) (.all ((mem v0 (up2 H)).imp
      (.ex (.and (fibre v2 v1 v0) (sameSize v0 (up3 H))))))))

def partition (B H : Fin n) : Formula n :=
  .and (.ex (.and (cartesian v0 H.succ H.succ) (sameSize v0 H.succ)))
    (.and (ontoWithFibres B H) (.neg (withinProduct B H H)))

theorem sat_partition (B H : Fin n) : Sat (partition B H) v ↔
    Material.BadPartition (v B) (v H) := by
  simp only [partition,ontoWithFibres,sat_ex,sat_and,sat_cartesian,sat_sameSize,sat_graph,
    sat_onto,sat_all,sat_imp,sat_mem,sat_fibre,sat_neg,sat_within,v2,v1,v0,up3,up2,
    zeroAt,entryAt,exists_eq_left,Material.BadPartition,and_assoc]

def gap (B H : Fin n) : Formula n :=
  .all ((wellord v0).imp (.neg (withinProduct B.succ v0 H.succ)))

theorem sat_gap (B H : Fin n) : Sat (gap B H) v ↔
    ∀ I, WO I → ¬v B ≼ I ⊗ v H := by
  simp only [gap,sat_all,sat_imp,sat_wellord,sat_neg,sat_within,v0,zeroAt,entryAt]

def counterexample (o B H : Fin n) : Formula n :=
  .and (subset H B) (.and (exponent o H H) (.and (partition B H) (gap B H)))

variable [Base V]

theorem sat_counterexample (o B H : Fin n) : Sat (counterexample o B H) v ↔
    Material.sub (v H) (v B) ∧ functions (v o) (v H) ≈ₛ v H ∧
      Material.BadPartition (v B) (v H) ∧ ∀ I, WO I → ¬v B ≼ I ⊗ v H := by
  simp only [counterexample,sat_and,sat_subset,sat_exponent,sat_partition,sat_gap]

end ChoiceProofs.Logic.Paper
