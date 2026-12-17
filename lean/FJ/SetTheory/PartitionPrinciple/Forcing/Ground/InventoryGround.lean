import FJ.SetTheory.PartitionPrinciple.Forcing.LocalClasses.InventoryBinary
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.InventoryModel
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ModelReadLocal

/-! The ground indices can be taken to be all the original tables.
The resulting explicit name is definitionally the symmetric name
prepared at the original condition. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M] [Capacity M]


open SymmetricTree Tree
namespace Setup
variable {S : Setup M N} {C : Type 1} [Action (permutations N) C]

open ProductName SymmetricTree.Name
open Material (Read Displays Entries el edge)
namespace Interpretation
universe u
variable {V : Type u} [Material.Language V] [Material.Sets V] [Material.Pairing V]
  {A : Dictionary} {F : labels N → κ → Bool} {d : Cone S.conditions}
  {B H r : V}

open Ground Alongside
variable {X E : S.Point κ} [Cuts κ] {c : Bits (labels N) κ} {d₀ : S.conditions}
    (e : PreparedInput (Setup.Atomic.tables A X E) c d₀)
    (k : Rules e.both.main) (l : Rules e.both.next)

def keys : Keys e.both.firstRows (Table S.ground κ) where
  list := ListOfTables.all _ _
  domain := (Atomic.tables A X E).X
  row := (Atomic.tables A X E).E
  agrees := rfl
  same := rfl
  rows _ := rfl

def inventory :=
  (e.together (Atomic.child_sort A X E)).inventory
    (k.mainClauses e.both.firstRows e.both.same)
    (l.goIn e.both.singleFibre (a:=e.both.inMiddle) rfl) (keys e)

theorem identical : (inventory e k l).terms.ordinary A = localName e k l := rfl

theorem supported : symmetric M (N:=N) ((inventory e k l).terms.ordinary A) :=
  localName_HS e k l

theorem spelled
    (real : (atoms S.ground κ).realized (marked F d) (on F d))
    (seen : ∃ r, d.seen r)
    (g : Atomic.met A X E F d) :
    (inventory e k l).Input A F d (fun i => i.1 = false) (val (on F d) X) (val (on F d) E) :=
  ⟨Atomic.set_mem A X E real seen g,Atomic.rel_mem A X E real seen g⟩

end Interpretation
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Interpretation

open DiagramStage.Construction.Setup.Interpretation
#print axioms identical
#print axioms supported
#print axioms spelled
