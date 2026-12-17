import FJ.SetTheory.PartitionPrinciple.Models.CountableGround.StaticGraphs

/-! Ground arrays through a fixed condition and a preassigned local code.
The proof treats every value of the auxiliary key simultaneously. -/
namespace DiagramForcing
open DiagramStage.Construction DiagramSelection LocalClasses
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {I G Ω : Type 1} [Group G] [Action G I] [Action G Ω]
local notation "K" => ArraySize.K

namespace Basis
variable (B : Basis G I K)

def onAll (c : Bits I K) (P : B.Trial → Prop) :=
  ∀ x : B.Trial, c.Read x.val → P x

end Basis
namespace Ground.Rules
variable {D H M V A : Type 1} [Order D] [Action G D] [OrderedAction G D]
  [Group H] [Action H I] {J : Ground D I G} {p q : D}
  [Action H (Above q)] [OrderedAction H (Above q)] {full : D → Prop}
  {Z : Data J p q H K M V A full} (k : Rules Z) (B : Basis H I K)

def routed := B.coding Z.paths (fun v => (k.stabilizers v).take) Z.encoder k.order.slots

end Ground.Rules
end
end DiagramForcing
