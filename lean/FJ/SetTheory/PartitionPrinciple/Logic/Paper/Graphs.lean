import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Language
import FJ.SetTheory.PartitionPrinciple.Cardinals.Maps

/-! Function graphs and cardinal comparisons, evaluated in the same model. -/

namespace ChoiceProofs.Logic.Paper
open SymmetricTree.Shelf (push)
open Material (Language Pairing Sets)
open Material.Language Material.Sets
open Formula
variable {V : Type 2} [Language V] {n : Nat} {v : Fin n → V}

open Material.Cardinals
variable [Sets V] [Pairing V]

theorem sat_graph (f A B : Fin n) : Sat (functionGraph f A B) v ↔
    Material.sub (v f) (v A ⊗ v B) ∧ Material.Maps (Material.el (v A)) (Material.el (v B)) (v f) := by
  simp only [functionGraph,sat_and,sat_all,sat_imp,sat_mem,sat_ex,sat_pair,sat_entry,sat_eq,
    v2,v1,v0,up3,up2,zeroAt,entryAt,Material.sub,prod_mem]
  constructor
  · rintro ⟨b,d,s⟩
    have ends {x y} (e : Material.edge (v f) x y) : x ∈ v A ∧ y ∈ v B := by
      obtain ⟨a,c,t,u,h⟩ := b (pair x y) e
      obtain ⟨rfl,rfl⟩ := pair_eq h
      exact ⟨t,u⟩
    exact ⟨b,fun x => ⟨d x,fun ⟨_,h⟩ => (ends h).1⟩,fun _ _ h => (ends h).2,s⟩
  rintro ⟨b,d⟩
  exact ⟨b,fun x => (d.defined x).mp,d.unique⟩

theorem sat_oneToOne (f : Fin n) : Sat (oneToOne f) v ↔ Material.distinct (v f) := by
  simp only [oneToOne,sat_all,sat_imp,sat_entry,sat_eq,v2,v1,v0,up3,zeroAt,entryAt,
    Material.distinct]

theorem sat_onto (f B : Fin n) : Sat (surjective f B) v ↔
    Material.Onto (Material.el (v B)) (v f) := by
  simp only [surjective,sat_all,sat_ex,sat_imp,sat_mem,sat_entry,v1,v0,up2,zeroAt,entryAt,
    Material.Onto,Material.el]

theorem sat_sameSize (A B : Fin n) : Sat (sameSize A B) v ↔ Material.bijects (v A) (v B) := by
  simp only [sameSize,sat_ex,sat_and,sat_graph,sat_oneToOne,sat_onto,v0,zeroAt,entryAt]
  exact ⟨fun ⟨r,⟨u,t⟩,i,h⟩ => ⟨r,u,⟨t,i⟩,h⟩,
    fun ⟨r,u,t,h⟩ => ⟨r,⟨u,t.toMaps⟩,t.separates,h⟩⟩

def smaller (A B : Fin n) : Formula n :=
  .ex ((functionGraph v0 A.succ B.succ).and (oneToOne v0))

theorem sat_smaller (A B : Fin n) : Sat (smaller A B) v ↔ v A ≼ v B := by
  simp only [smaller,sat_ex,sat_and,sat_graph,sat_oneToOne,v0,zeroAt,entryAt]
  exact ⟨fun ⟨r,⟨u,t⟩,i⟩ => ⟨r,u,⟨t,i⟩⟩,
    fun ⟨r,u,t⟩ => ⟨r,⟨u,t.toMaps⟩,t.separates⟩⟩

theorem sat_same (A B : Fin n) : Sat (sameSize A B) v ↔ v A ≈ₛ v B :=
  (sat_sameSize A B).trans ⟨ofBij,fun h => h.bij⟩

end ChoiceProofs.Logic.Paper
