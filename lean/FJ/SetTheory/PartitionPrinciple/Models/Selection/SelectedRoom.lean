import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedPackets

/-! The new parent used at the second placement has its entire
fibre in the outside set of the first placement. -/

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


theorem Good.join (h : Good R e) {U V : Above q → R.I → Prop} {X Y : R.V e}
    (a : Decodes h (Tokens.simple U) point (Material.el X))
    (b : Decodes h (Tokens.simple V) point (Material.el Y)) :
    Decodes h (Tokens.simple fun r i => U r i ∨ V r i) point (Material.both X Y) := by
  apply h.simple
  intro z
  constructor
  · rintro (g|g)
    · obtain ⟨r,i,l,u,k,t⟩ := (a.names z).mp g
      exact ⟨r,i,l,u,.inl k,t⟩
    obtain ⟨r,i,l,u,k,t⟩ := (b.names z).mp g
    exact ⟨r,i,l,u,.inr k,t⟩
  rintro ⟨r,i,l,u,k|k,t⟩
  · exact .inl ((a.names z).mpr ⟨r,i,l,u,k,t⟩)
  exact .inr ((b.names z).mpr ⟨r,i,l,u,k,t⟩)

variable {m : Tests R} {c : Bin R.I}

namespace Pair
variable (s : Pair m p c)

theorem highIn :
    (picture s.inventory.bits twin s.inventory.main.highIn).Supported s.q :=
  translated (A:=s.outer.basis (a:=s.a) rfl) twin twinOld twinShift s.clauses.highIn

namespace Outside
variable {s} (v : s.Outside e) (h : Good R e) (f : Family R e)
include v f

theorem sub : Material.sub (h.read.see s.outsideName) (h.sort false) := by
  intro z u
  obtain ⟨r,i,_,k,l,rfl⟩ := ((v.labels h).names z).mp u
  refine (h.onSide f _ _).mpr ⟨i,k,?_,rfl⟩
  have o : i.1 ≠ true := fun t => s.both.link.apart r r i ⟨l.1,t⟩ l
  exact Bool.eq_false_iff.mpr o

theorem inside (k : has e s.j) (t : (Event.down e.d).seen s.t) (z : R.V e)
    (a : Material.edge h.parent z (h.labAt s.j)) :
    z ∈ h.read.see s.outsideName := by
  obtain ⟨r,i,d,u,g,l⟩ := ((h.children f t k).names z).mp a
  exact ((v.labels h).names z).mpr
    ⟨Cone.aboveAt s.over r,i,d,u,s.both.link.additional r i g,l⟩

theorem room (k : has e s.j) (t : (Event.down e.d).seen s.t)
    (a : Prepared s.inventory.more point s.inventory.other e)
    (b : Checked (Tokens.simple s.inventory.alt) (Tokens.simple s.inventory.fibre)
      (sliced s.inventory.more s.inventory.other e)) :
    ∃ J, Material.Injection (Material.el (h.sort true)) (Material.el (h.read.see s.outsideName)) J := by
  have l := injects (h.parents f t) (h.children f t k) a s.other b
  exact ⟨_,⟨⟨l.defined,fun _ z g => v.inside h f k t z (l.dst g),l.unique⟩,l.separates⟩⟩

end Outside
end Pair
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Pair.Outside.room
#print axioms Pair.highIn
