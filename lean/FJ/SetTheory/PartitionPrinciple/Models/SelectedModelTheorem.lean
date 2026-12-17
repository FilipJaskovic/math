import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedPartition
import FJ.SetTheory.PartitionPrinciple.Models.ModelWellorderedChoice

/-! For the selected interpretation, simultaneous testing gives a
single externally countable, well-founded model. No countable
transitive ground, comparison table or generic filter is an input. -/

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
variable {spec : Stage μ → Prop} {S : Setup μ N spec}
namespace Suborder

namespace Frame
variable [Presentation S] {R : Frame S}


open CountableGround Event SymmetricTree Tree Name Event.Stage
open ProductName SymmetricTree.Stock
variable {e : State R.Pos R.I} {p q : R.Pos} {i j : R.I}


theorem countable (h : Good R e) (u : Bound Nat (Subtype e.act)) : Bound Nat (R.V e) := by
  obtain ⟨f,b⟩ := u
  have a := h.read.total
  let tag (z : R.V e) : Subtype e.act :=
    ⟨Event.key₁ (Classical.choose (a z)),(Classical.choose_spec (a z)).1.active⟩
  refine ⟨fun z => f (tag z), fun x y eq => ?_⟩
  have l : Classical.choose (a x) = Classical.choose (a y) :=
    Event.distinct₁ (congrArg Subtype.val (b eq))
  exact (Classical.choose_spec (a x)).2.trans
    ((congrArg h.read.see l).trans (Classical.choose_spec (a y)).2.symm)

theorem foundation (R : Frame S) (e : State R.Pos R.I) :
    WellFounded (fun x y : R.V e => x ∈ y) :=
  ⟨fun a => Shelf.inductionOn (f:=fun x => Acc (fun x y : R.V e => x ∈ y) x)
    a (fun y h => Acc.intro y h)⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame

namespace DiagramStage.Construction
open CountableGround Event

theorem countermodel :
    ∃ (V : Type 2) (_l : Material.Language V) (_s : Material.Sets V),
      Nonempty (Material.Pairing V) ∧ Closure.Bound Nat V ∧
      WellFounded (fun x y : V => x ∈ y) ∧ Material.ZF V ∧ Material.PP V ∧ ¬Material.FB V ∧
      Material.ChoiceWO V ∧ ∃ B H : V, Material.BadPartition B H := by
  letI := ArraySize.wide
  let S : Setup ArraySize.K (AboveSize ArraySize.K) :=
    setup ArraySize.calendar (AboveSize.increase (Pairing.ofCapacity ArraySize.K))
  let R := Setup.Suborder.frame S
  obtain ⟨e,b,h,⟨z,⟨p⟩,⟨s⟩⟩,l,f,c,j,u⟩ := Possible.sample (Classical.choice R.initial)
    (R.good.and (R.zf.and (R.reversal.and (R.sumFailure.and
      (R.partition.and (R.family.and R.seed))))))
  letI := s
  letI := p
  exact ⟨R.V e,inferInstance,s,⟨p⟩,Setup.Suborder.Frame.countable h b,
    R.foundation e,z,l,f,(u h j).choiceWO,c⟩

end DiagramStage.Construction
#print axioms DiagramStage.Construction.countermodel
