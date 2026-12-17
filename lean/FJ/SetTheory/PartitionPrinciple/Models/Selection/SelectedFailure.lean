import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedComparisons
import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedGap

/-! The tagged child family contradicts uniqueness of sums in
the model, with no appeal to the partition principle. -/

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


theorem fibres (R : Frame S) : Possible (fun e => ∀ h : Good R e,
    Family R e → Material.FibreTest (h.sort true) h.parent) := by
  apply (Possible.each fun j : R.I => Possible.given fun u : j.1 = true => compareAt u).map
  intro e l h f z a
  obtain ⟨i,t,k,rfl⟩ := (h.onSide f _ _).mp a
  exact l i t k h f t

theorem sumFailure (R : Frame S) : Possible (fun e => ∀ [Material.Sets (R.V e)], ¬Material.FB (R.V e)) := by
  apply (R.good.and (R.family.and (R.fibres.and (Conflict.trials R)))).map
  rintro e ⟨h,f,u,w⟩ s
  exact Material.failure (fun _ _ => Classical.em _) (h.projection f) (u h f) (Conflict.excludes h f w)

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms sumFailure
