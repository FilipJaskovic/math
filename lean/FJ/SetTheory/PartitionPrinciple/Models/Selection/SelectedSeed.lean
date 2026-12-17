import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedCover

/-! A single set of child labels suffices for the internal seed
property, simultaneously for names of all ranks. -/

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


theorem colourSeed (R : Frame S) : Possible (fun e => ∀ h : Good R e, Sides R e →
    ∀ [Material.Sets (R.V e)], Material.Seed (h.sort false)) := by
  have test : Possible (fun e => ∀ A s x, Used R.names e (node A s x) →
      Register.Printed x e ∧ (∀ h : Good R e, Sides R e → ∀ [Material.Sets (R.V e)],
        Material.Candidates (h.sort false) (h.read.see (numbers R.C (Register.Tag x))))) := by
    apply liftNode
    intro A s x u
    exact (Register.printTest (x:=x) (R.names.below u)).and (Pool.candidates (Register.Tag x) R)
  apply test.map
  intro e t h f d z
  obtain ⟨⟨A,s,x⟩,u,rfl⟩ := h.read.total z
  obtain ⟨w,c⟩ := t A s x u
  exact ⟨_,_,_,Register.cover h w f u,c h f⟩

theorem seed {U : Setup μ N} (R : Frame U) :
    Possible (fun e => ∀ h : Good R e, Family R e →
      ∀ [Material.Sets (R.V e)], Material.Seed (h.sort false)) :=
  R.colourSeed.map fun _ a h v _ => a h ⟨v.side,v.sub⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms seed
