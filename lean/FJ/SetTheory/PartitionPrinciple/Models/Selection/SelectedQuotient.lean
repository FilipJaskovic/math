import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedWordValues

/-! The active domain and class tokens denote exactly the elements
of the input and its quotient in the internal structure. -/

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

variable {m : Tests R} {z : Tab R} {x y : R.Point} {w : WordIndex R}

variable {L : Speech q} {r t : Above q} {a : R.P} {c : Bin R.I}

namespace Input
variable {h : Good R e} [Material.Sets (R.V e)] (d : Input h x y)
  (b : Meaning (input x y) L e) (f : Lexicon (input x y) e)

include d b

theorem listed (u : has e i) :
    h.labAt i ∈ h.read.see x ↔ ∃ r, here e r ∧ L.domain r i :=
  (d.domain u).symm.trans (b.set h d.family u)

theorem elements : Decodes h (Tokens.simple L.domain) point (Material.el (h.read.see x)) := by
  apply h.simple
  intro z
  constructor
  · intro a
    obtain ⟨i,k,_,rfl⟩ := (h.inSide d.family.toSides _ _).mp (d.sub _ a)
    obtain ⟨r,l,w⟩ := (d.listed b k).mp a
    exact ⟨r,i,l,k,w,rfl⟩
  rintro ⟨r,i,l,k,w,rfl⟩
  exact (d.listed b k).mpr ⟨r,l,w⟩

include f
theorem quotient : Decodes h L.tokens (wordName (input x y))
    (Material.rows (h.read.see x) (h.read.see y)) where
  names z := by
    constructor
    · rintro ⟨u,a,c⟩
      obtain ⟨i,k,_,rfl⟩ := (h.inSide d.family.toSides _ _).mp (d.sub _ a)
      obtain ⟨r,t,v⟩ := (d.listed b k).mp a
      have n := L.canonical v
      rw [b.row] at n
      exact ⟨r,_,t,f.index _ k,n,
        Material.Sets.ext fun w => (c w).trans (d.row f k w).symm⟩
    rintro ⟨r,w,k,l,t,rfl⟩
    obtain ⟨s,g,i,u,n,v⟩ := b.heard.row r k w l t
    rw [b.row] at v
    rw [b.coincide h f g l (f.index _ u) v]
    exact ⟨_,(d.listed b u).mpr ⟨s,g,n⟩,d.row f u⟩
  same := fun _ _ c u v a t j k =>
    b.same h f c u v (L.up j a) (L.up k t)

end Input
end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
open DiagramStage.Construction.Setup.Suborder.Frame
#print axioms Input.elements
#print axioms Input.quotient
