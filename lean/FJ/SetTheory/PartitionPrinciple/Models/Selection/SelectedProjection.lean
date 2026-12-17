import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedFamily

/-! The projection is a function with exactly the intended domain.
These tests are on the graph itself, not on a chosen naming of its
points. -/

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


omit [Columns μ] in
theorem occurs.types (t : occurs e i j) : i.1 = false ∧ j.1 = true := by
  obtain ⟨_,_,_,l⟩ := t
  exact R.roster.types l

omit [Columns μ] in
theorem occurs.unique {k : R.I} (a : occurs e i j) (b : occurs e i k) : j = k := by
  obtain ⟨p,_,u,h⟩ := a
  obtain ⟨q,_,v,l⟩ := b
  obtain ⟨r,_,w,t⟩ := (Event.down e.d).common _ _ u v
  exact R.roster.single (R.roster.later w h) (R.roster.later t l)

namespace Good
variable (h : Good R e) (f : Family R e)
open Material (el edge)
include f

theorem apart (z : R.V e) (u : z ∈ h.sort true) : z ∉ h.sort false := by
  intro k
  obtain ⟨i,a,l,rfl⟩ := (h.onSide f _ _).mp u
  obtain ⟨j,b,d,v⟩ := (h.onSide f _ _).mp k
  exact Bool.noConfusion (l.symm.trans (((h.distinct a b v) ▸ d) : i.1 = false))

theorem projection :
    Material.Maps (el (h.sort false)) (el (h.sort true)) h.parent where
  defined z := by
    constructor
    · intro a
      obtain ⟨i,c,r,rfl⟩ := (h.onSide f _ _).mp a
      obtain ⟨j,l,g|g⟩ := f.total i c
      · exact ⟨_,(h.arc f _ _).mpr ⟨i,j,c,l,g,rfl,rfl⟩⟩
      exact Bool.noConfusion (r.symm.trans g.types.2)
    rintro ⟨y,t⟩
    obtain ⟨i,j,c,_,g,l,_⟩ := (h.arc f _ _).mp t
    exact (h.onSide f _ _).mpr ⟨i,c,g.types.1,l⟩
  within _ _ t := by
    obtain ⟨i,j,_,c,g,_,l⟩ := (h.arc f _ _).mp t
    exact (h.onSide f _ _).mpr ⟨j,c,g.types.2,l⟩
  unique _ _ _ t u := by
    obtain ⟨i,j,c,d,g,rfl,rfl⟩ := (h.arc f _ _).mp t
    obtain ⟨m,n,k,l,a,b,rfl⟩ := (h.arc f _ _).mp u
    cases h.distinct c k b
    exact congrArg h.labAt (g.unique a)

theorem over (t : has e j) (z : R.V e) :
    edge h.parent z (h.labAt j) ↔ ∃ i, has e i ∧ occurs e i j ∧ z = h.labAt i := by
  refine (h.arc f _ _).trans ?_
  constructor
  · rintro ⟨i,m,u,v,a,b,c⟩
    cases h.distinct t v c
    exact ⟨i,u,a,b⟩
  rintro ⟨i,u,a,b⟩
  exact ⟨i,j,u,t,a,b,rfl⟩

end Good
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Good.projection
