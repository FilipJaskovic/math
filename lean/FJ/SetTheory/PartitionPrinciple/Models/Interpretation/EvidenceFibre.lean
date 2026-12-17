import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceLists
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.InventoryFibre

/-! Fibre and square witnesses from their three evaluated names.
The diagram support can depend on the specified parent. -/

namespace Material
open SymmetricTree DiagramForcing ProductName LocalClasses
open DiagramStage.Construction.Setup
open LiftedProbe (Order)
open Language Sets
universe u
variable {V : Type u} [Language V] [Sets V] [Pairing V]
    {D N κ E : Type 1} [Order D] {B H r a l : V}
namespace Evidence

variable (A : Dictionary) (F : labels N → κ → Bool) (d : Cone D)


open Assemble (image OntoRows)
open Ground (FibreInventory)
open Tokens

def parents := image (fun i : labels N => i.1 = true) (reads F)

abbrev Rel (κ : Type 1) := (κ → Prop) → (κ → Prop) → Prop

structure Family (B H r : V) (R : Rel κ) : Prop where
  children : Displays A (L κ) (Atomic.child F) (el B)
  adults : Displays A (L κ) (parents F) (el H)
  graph : Entries A (L κ) (L κ) R r
  correct : OntoRows (Atomic.child F) (parents F) R

def atParent (V : Type u) [Language V] (R : Rel κ) (j : labels N) :=
  ∃ (P : Type 1) (q : D) (Y : FibreInventory (labels N) κ P q),
    d.seen q ∧ Y.Passed F ∧ Visible.closed Y.parents ∧
    image (unionAt (d.above q) Y.parents) (reads F) = parents F ∧
    image (unionAt (d.above q) Y.target) (reads F) = (fun b => R b (reads F j)) ∧
    Internal V (value F d (Y.first A)) ∧ Internal V (value F d (Y.second A)) ∧
    Internal V (value F d (Y.third A))

def fibres (V : Type u) [Language V] (R : Rel κ) :=
  ∀ j : labels N, j.1 = true → atParent A F d V R j

variable {A F d} {R : Rel κ}

theorem test (fam : Family A F B H r R) (fi : Function.Injective F)
    (a : fibres A F d V R) : FibreTest H r := by
  intro i k
  obtain ⟨_,⟨j,u,rfl⟩,v⟩ := fam.adults.only i k
  obtain ⟨P,q,Y,z,b,m,e,f,⟨x,t⟩,⟨y,l⟩,⟨w,h⟩⟩ := a j u
  have g := fam.graph.over v
  have n := fam.adults
  erw [← e] at n
  erw [← f] at g
  have p := Y.internal z fi b m n g t l h
  exact ⟨x,y,p.1,p.2.1⟩

end Evidence
end Material

#print axioms Material.Evidence.test
