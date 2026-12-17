import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PresetParents

/-! The stage before forcing, specialized to the original diagram
system with its explicitly constructed index sizes. This theorem
uses the schedule of ground dense sets and has no filter input. -/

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
namespace Families

open CountableGround Material.Evidence
variable (S : Setup M N) (κ : Type 1) [FitsRows M κ]


abbrev questions := Schedule.all (Bits (labels N) κ) (grows (grid S κ).bit)

theorem differs (v : DiagramForcing.Ample κ κ) :
    Grid.separates (grid S κ) (questions S κ) := by
  intro i j e b
  obtain ⟨c,r,l,x,y⟩ := Bits.canSplit v e b b (Bits.Extends.self _)
  exact ⟨c,r,l,true,false,x,y,by decide⟩

def programme [Cuts κ] (A : Dictionary) (h : Size M κ) :
    Grid.Program (grid S κ) (library S κ) A (ParentGraph.roster S) where
  pairs _ _ := pairFamily A h
  fibres _ := parentFamily A h

end Families
end Setup

namespace Ordinals
open Setup.Families CountableGround

theorem before :
    (library S RowLength).Adequate (grid S RowLength).basis (grid S RowLength).mark ∧
    Grid.Fixed (grid S RowLength) (checks S RowLength) (library S RowLength)
      standard (Setup.ParentGraph.roster S) (appearances S) ∧
    Grid.separates (grid S RowLength) (questions S RowLength) ∧
    (programme S RowLength standard length).Written (questions S RowLength) :=
  ⟨supportsModel _ _,original _ _ _,differs _ _ large,Grid.Program.written _⟩

end Ordinals
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Ordinals.before
