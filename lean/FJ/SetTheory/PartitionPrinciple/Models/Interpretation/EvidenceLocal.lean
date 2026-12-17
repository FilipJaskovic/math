import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.EvidenceLists
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.InventoryModel

/-! Local PP from the reads of the clauses at the given filter.
The original names, inventory, record and graph witnesses can vary
with each individual relation and subset. -/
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


open Ground (Above)

def forPair (V : Type u) [Language V] (x y : Point D N κ) :=
  ∃ (W C P P' : Type 1) (q t : D)
    (R : Inventory (labels N) κ W C P P' q t)
    (T : LocalClasses.Language (Above q) (labels N) W) (S : Ledger T C),
    R.Input A F d (fun i => i.1 = false) (value F d x) (value F d y) ∧
    R.Passed F T S ∧ d.seen t ∧ OneFilter.generic T R.has t d ∧
    ordered A V (Subtype R.list) ∧ Internal V (value F d (R.terms.ordinary A))

def tables (B : V) :=
  ∀ u v, sub u B → Partition u v → ∃ x y,
    Read (value F d x) u ∧ Read (value F d y) v ∧ forPair A F d V x y

variable {A F d}

theorem compare (h : Displays A (L κ) (Atomic.child F) (el B))
    (tags : Tags A V) (fi : Function.Injective F) (b : tables A F d B) : Local B := by
  intro u v s k
  obtain ⟨x,y,p,q,W,C,P,P',m,n,R,T,Z,j,g,l,w,⟨a,z,o⟩,⟨t,r⟩⟩ := b u v s k
  exact Inventory.internal j g l w fi h p q s k (order o) tags r

end Evidence
end Material

#print axioms Material.Evidence.compare
