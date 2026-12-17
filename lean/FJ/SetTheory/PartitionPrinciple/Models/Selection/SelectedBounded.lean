import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedWordGraphs

/-! A domain whose indices all occur in one placement is
wellordered internally by the ground order on its labels. -/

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

variable {m : Tests R} {x y : R.Point} {w : WordIndex R}

variable {L : Speech q} {r t : Above q} {a : R.P} {c : Bin R.I}


namespace Bounded
open Zermelo (earlier)
def order (p : R.Pos) : Picture R (R.I × R.I) where
  used z := R.board.has p z.1 ∧ R.board.has p z.2 ∧ ¬earlier z.2 z.1
  mark _ := bareGuard p
  x z := point z.1
  y z := point z.2

theorem supported (p : R.Pos) : (order p).Supported p where
  first _ _ := pointOld _
  second _ _ := pointOld _
  shift g k i v := by
    have l : g • p = p := R.board.rigidity _ _ k
    have z (i : R.I) (r : R.board.has p i) : move g (point i) ≈ₜ point i := by
      have a := moveBadge (D:=R.Pos) g i
      rw [k i r] at a
      exact a
    exact ⟨i,v,(bareMove g p).trans (congrArg bareGuard l),z _ v.1,z _ v.2.1⟩

structure Ready (p : R.Pos) (e : State R.Pos R.I) : Prop where
  table : (order p).ready e
  label : combo e R.I R.I

omit [Columns μ] in
theorem prepare (p : R.Pos) : Possible (Ready p) :=
  ((order p).prepare.and (Event.Stage.combine R.I R.I)).map fun _ v => ⟨v.1,v.2⟩

variable (h : Good R e) (z : Ready p e) (v : (Event.down e.d).seen p)
include z v

theorem compare (a : has e i) (b : has e j) (t : R.board.has p i) (u : R.board.has p j) :
    Material.edge (h.read.see (order p).name) (h.labAt i) (h.labAt j) ↔ ¬earlier j i := by
  refine (Picture.edges h z.table (supported p) _ _).trans ?_
  constructor
  · rintro ⟨⟨k,l⟩,g,⟨_,_,o⟩,_,e,r⟩
    obtain ⟨w,x⟩ := (z.label _ _).mp g
    rw [h.distinct a w e,h.distinct b x r]
    exact o
  intro n
  exact ⟨(i,j),(z.label _ _).mpr ⟨a,b⟩,⟨t,u,n⟩,⟨fun _ _ _ w => w.elim,v⟩,rfl,rfl⟩

theorem wellordered {X : R.V e}
    (b : ∀ a, a ∈ X → ∃ i, has e i ∧ R.board.has p i ∧ a = h.labAt i) :
    Material.OrderOn X (h.read.see (order p).name) := by
  constructor
  · intro a c d f g k
    obtain ⟨i,s,l,rfl⟩ := b _ d
    obtain ⟨j,t,r,rfl⟩ := b _ f
    exact congrArg h.labAt (((Zermelo.line i j).resolve_left
      ((compare h z v t s r l).mp k)).resolve_right ((compare h z v s t l r).mp g))
  rintro Y w ⟨a,g⟩
  obtain ⟨i,k,l,rfl⟩ := b _ (w _ g)
  obtain ⟨j,⟨c,d,u⟩,m⟩ := Zermelo.first
    (fun j => has e j ∧ R.board.has p j ∧ h.labAt j ∈ Y) ⟨i,k,l,g⟩
  refine ⟨_,u,?_⟩
  intro a t
  obtain ⟨r,y,o,rfl⟩ := b _ (w _ t)
  exact (compare h z v c y d o).mpr (fun q => m _ q ⟨y,o,t⟩)

end Bounded
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Bounded.wellordered
