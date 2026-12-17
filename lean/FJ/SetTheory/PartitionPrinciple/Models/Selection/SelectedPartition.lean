import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedSquare
import FJ.SetTheory.PartitionPrinciple.Models.ModelPartitionGap

/-! Obtain the projection, its individual fibre bijections and the
obstruction to a global injection together with full PP. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable [ArraySize] {μ N : Type 1} [Index μ] [Columns μ]

open CountableGround.Closure
namespace Setup
variable {S : Setup μ N}
namespace Suborder

namespace Frame
variable {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.D R.I} {p q : R.D} {i j : R.I}


theorem partition (R : Frame S) : Possible (fun e =>
    ∀ [Material.Sets (R.V e)], ∃ B H : R.V e, Material.BadPartition B H) := by
  apply (R.good.and (R.family.and (R.fibres.and
    ((Conflict.trials R).and (R.square.and R.inhabited))))).map
  rintro e ⟨h,f,w,t,u,v⟩ _
  exact ⟨_,_,Material.badPartition (h.projection f) (w h f)
    (Conflict.excludes h f t) (u h f) (v h f)⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms partition
