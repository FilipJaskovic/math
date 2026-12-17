import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.RosterGround
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.RosterFibre
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.InventoryFibreGround

/-! The parent and target parts of the concrete inventory
satisfy the ground region conditions. -/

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

open ProductName Ground Material.Evidence
namespace AtParent
variable {j : labels N} {c : Bits (labels N) κ} {p : S.conditions}
    [Cuts κ] (b : AtParent S j c p) (k : Rules b.data)

theorem region : (ParentGraph.roster S).Region (b.inventory k) j where
  up := fun _ _ u _ t => ⟨Tile.subset u _ t.1,t.2⟩
  parent _ _ t := t.2
  reached _ _ _ e := ⟨Tile.Edge.target e,Tile.Edge.parent e⟩
  target _ _ := Iff.rfl

end AtParent
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.AtParent.region
