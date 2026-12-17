import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedPool

/-! The internal choice test holds for every list of ground
digits. Only answers for active digits need to be retained. -/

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

variable {A : Type 1} {x : R.Point} {m : R.P}
namespace Pool
open Ground


theorem candidates (A : Type 1) (R : Frame S) : Possible (fun e => ∀ h : Good R e,
    Sides R e → ∀ [Material.Sets (R.V e)],
      Material.Candidates (h.sort false) (h.read.see (numbers R.C A))) := by
  have t : Possible (fun e => ∀ x, Used R.names e x → ∃ m, has e m ∧
      (R.run.filter e).seen m ∧ offered A x m e) := liftName fun _ v => decisions A v
  apply (t.and ((listTest R.C A).and ((listTest R.C R.I).and
    (Possible.each fun m : R.P => (sheet m.dia).prepare)))).map
  rintro e ⟨k,l,u,w⟩ h f s z a b
  obtain ⟨x,r,rfl⟩ := h.read.total z
  obtain ⟨m,g,d,o⟩ := k x r
  have v := w m g
  have r' := possible h l f r ⟨a,b⟩ d o
  refine ⟨_,_,_,h.read.order u,single h v u,?_⟩
  intro y n
  obtain ⟨j,c,rfl⟩ := (h.read.hasNumber l y).mp n
  obtain ⟨i,a,z,t⟩ := r' j c
  exact ⟨_,_,(h.read.hasNumber u _).mpr ⟨i,a,rfl⟩,
    (Picture.edges h v (supported _) _ _).mpr
      ⟨i,a,z,⟨fun _ _ _ y => y.elim,d.2⟩,rfl,rfl⟩,
    (reads h l r c a).mp t⟩

end Pool
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pool.candidates
