import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedEquivariance

/-! Read the two sets whose comparison is required at a single
parent. Diagrams may always be prolonged past the chosen support. -/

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


def adults (q : R.D) (r : Above q) (i : R.I) := R.ground.has r.val i ∧ i.1 = true

namespace Good
variable (h : Good R e) (f : Family R e)
include f

theorem parents (v : (Event.down e.d).seen q) :
    Decodes h (Tokens.simple (adults q)) point (Material.el (h.sort true)) := by
  apply h.simple
  intro z
  refine (h.onSide f _ z).trans ?_
  constructor
  · rintro ⟨i,u,l,b⟩
    obtain ⟨j,_,a|⟨p,_,g,o⟩⟩ := f.total i u
    · exact (Bool.noConfusion (a.types.1.symm.trans l))
    obtain ⟨r,d,t⟩ := h.above v g
    exact ⟨r,i,d,u,⟨R.ground.mono t (Tile.Edge.target o),l⟩,b⟩
  rintro ⟨_,i,_,u,⟨_,l⟩,b⟩
  exact ⟨i,u,l,b⟩

theorem children (v : (Event.down e.d).seen q) (u : has e j) :
    Decodes h (Tokens.simple (region q j)) point (fun z => Material.edge h.parent z (h.labAt j)) := by
  apply h.simple
  intro z
  refine (h.over f u z).trans ?_
  constructor
  · rintro ⟨i,a,⟨p,_,g,o⟩,b⟩
    obtain ⟨r,d,t⟩ := h.above v g
    exact ⟨r,i,d,a,R.roster.later t o,b⟩
  rintro ⟨r,i,d,a,o,b⟩
  exact ⟨i,a,⟨r.val,d.1,d.2,o⟩,b⟩

end Good

variable {spec : Stage μ → Prop} {S : Setup μ N spec}
variable [Presentation S] {R : Frame S}

theorem hitImage (out : R.P → R.P) (extendsAt : ∀ m, m ≤ out m) :
    Possible (fun e => ∃ m, has e m ∧ (R.run.filter e).seen (out m)) := by
  let A := fun r => ∃ m, out m = r
  have d : ∀ p, ∃ r, p ≤ r ∧ A r := fun p => ⟨out p,extendsAt p,p,rfl⟩
  apply ((R.run.meet A d).and
    (Possible.each fun r => Possible.given fun t : A r => Possible.choose t)).map
  rintro e ⟨⟨r,a,u,t⟩,v⟩
  obtain ⟨m,b,rfl⟩ := v r a t
  exact ⟨m,b,u⟩

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Good.parents
#print axioms hitImage
