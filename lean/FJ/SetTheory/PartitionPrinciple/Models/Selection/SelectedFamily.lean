import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedSides

/-! The two sorts and one projection in the smaller interpretation.
Retaining a label retains a witness to its occurrence in an edge. -/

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


def links (R : Frame S) : Picture R (R.D × R.I × R.I) where
  used v := Edge v.1 v.2.1 v.2.2
  mark v := bareGuard v.1
  x v := point v.2.1
  y v := point v.2.2

theorem linksOld (R : Frame S) (q : R.D) : R.links.Supported q where
  first _ _ := pointOld _
  second _ _ := pointOld _
  shift g _ := by
    rintro ⟨p,i,j⟩ v
    exact ⟨(g • p,g • i,g • j),moveEdge g v,bareMove _ _,moveBadge _ _,moveBadge _ _⟩

def occurs (e : State R.D R.I) (i j : R.I) :=
  ∃ p, has e p ∧ (Event.down e.d).seen p ∧ Edge p i j

structure Family (R : Frame S) (e : State R.D R.I) : Prop where
  side : ∀ b, Used R.names e (R.side b)
  sub : ∀ b, restricts e (fun i : R.I => i.1 = b)
  links : R.links.ready e
  ii : combo e R.I R.I
  dii : combo e R.D (R.I × R.I)
  total : ∀ i : R.I, has e i → ∃ j, has e j ∧ (occurs e i j ∨ occurs e j i)

theorem covered (i : R.I) : Possible (fun e : State R.D R.I =>
    ∃ j, has e j ∧ (occurs e i j ∨ occurs e j i)) := by
  have t (p : R.D) (u : R.roster.covers i p) : ∃ j, Edge p i j ∨ Edge p j i :=
    u.elim (fun ⟨j,r⟩ => ⟨j,.inl r⟩) (fun ⟨j,r⟩ => ⟨j,.inr r⟩)
  have v := Possible.each (D:=R.D) (I:=R.I) fun p =>
    Possible.given fun h => Possible.choose (t p h)
  apply ((Possible.diagram (E:=R.roster.covers i) (R.covers i)).and
    (Possible.keeps.and v)).map
  rintro e ⟨⟨p,a,b⟩,k,d⟩
  obtain ⟨j,u,w⟩ := d _ (k _ a) b
  exact ⟨j,u,w.imp (fun h => ⟨_,k _ a,Event.old a,h⟩) (fun h => ⟨_,k _ a,Event.old a,h⟩)⟩

theorem family (R : Frame S) : Possible (Family R) := by
  have s : Size Nat Bool := ⟨fun b => if b then 1 else 0,
    by intro a b h; cases a <;> cases b <;> simp_all⟩
  have z := Possible.all (D:=R.D) (I:=R.I) s fun b =>
    (Possible.haveAt₁ (R.side b)).and (restrictTest (fun i : R.I => i.1 = b))
  apply (z.and (R.links.prepare.and ((Event.Stage.combine R.I R.I).and
    ((Event.Stage.combine R.D (R.I × R.I)).and (Possible.each covered))))).map
  rintro e ⟨a,b,c,d,w⟩
  exact ⟨fun i => ⟨sideOld _ _,(a i).1⟩,fun i => (a i).2,b,c,d,w⟩

namespace Good
variable (h : Good R e) (f : Family R e)

def parent := h.read.see R.links.name

include f
theorem onSide (b : Bool) (z : R.V e) :
    z ∈ h.sort b ↔ ∃ i : R.I, has e i ∧ i.1 = b ∧ z = h.labAt i :=
  h.inSide ⟨f.side,f.sub⟩ b z

theorem arc (x y : R.V e) :
    Material.edge h.parent x y ↔ ∃ i j : R.I, has e i ∧ has e j ∧ occurs e i j ∧
      x = h.labAt i ∧ y = h.labAt j := by
  obtain ⟨p,_,_⟩ := h.lab.live
  refine (Picture.edges h f.links (R.linksOld p) x y).trans ?_
  constructor
  · rintro ⟨⟨q,i,j⟩,l,b,g,r,t⟩
    obtain ⟨d,s⟩ := (f.dii q (i,j)).mp l
    obtain ⟨a,m⟩ := (f.ii i j).mp s
    exact ⟨i,j,a,m,⟨q,d,g.2,b⟩,r,t⟩
  rintro ⟨i,j,k,l,⟨q,d,g,b⟩,r,t⟩
  exact ⟨(q,i,j),(f.dii _ _).mpr ⟨d,(f.ii i j).mpr ⟨k,l⟩⟩,b,⟨fun _ _ _ a => a.elim,g⟩,r,t⟩

end Good
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Good.arc
#print axioms family
