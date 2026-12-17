import FJ.SetTheory.PartitionPrinciple.Models.Selection.SelectedCopies

/-! A cone above a retained placement has every original
contraction of each of its elements. In particular a vertex in
this cone gives a vertex of the original order with the same
chain of contractions. -/

namespace DiagramStage.Construction
open LiftedProbe (Order)
open HorizontalProbe (Monoid)
open DiagramStage.System (source endpt root)
open DiagramForcing DiagramSelection LocalClasses
open Ground (Above)
noncomputable section

variable {M N κ : Type 1} [Index M]

open CountableGround.Closure
namespace Setup
variable {S : Setup M N}
namespace Suborder

namespace Frame
variable {R : Frame S}

variable {q : R.D} {r s : Above q} {v w : Vertex (Above q)}

def up (r : Above q) : Above q.val := ⟨r.val.val,r.over⟩

theorem up_inj : Function.Injective (@up _ _ _ S R q) :=
  fun _ _ h => Above.ext (eqD (congrArg Above.val h))

def back (t : Above q.val) (h : t ≤ up r) : Above q :=
  ⟨⟨t.val,down r.val h⟩,t.over⟩

def extend (v : Vertex (Above q)) : Vertex (Above q.val) where
  root := up v.root
  has t := ∃ r, v.has r ∧ up r = t
  top := ⟨_,v.top,rfl⟩
  inside := by rintro _ ⟨r,h,rfl⟩; exact v.inside h
  up := by
    rintro _ t ⟨s,e,rfl⟩ u h
    exact ⟨back t h,v.up e u h,rfl⟩
  pair := by
    rintro _ _ ⟨s,a,rfl⟩ ⟨r,b,rfl⟩
    obtain ⟨t,k,g,h⟩ := v.pair a b
    exact ⟨up t,⟨t,k,rfl⟩,g,h⟩

theorem hasUp : (extend v).has (up r) ↔ v.has r := by
  constructor
  · rintro ⟨_,e,h⟩
    exact up_inj h ▸ e
  exact fun h => ⟨_,h,rfl⟩

theorem extend_inj : Function.Injective (@extend _ _ _ S R q) := by
  intro v w h
  apply Vertex.ext (up_inj (congrArg Vertex.root h))
  intro t
  rw [← hasUp,← hasUp (v:=w),h]

theorem onUp (h : v.On w) : (extend v).On (extend w) := by
  refine ⟨h.below,fun x => ?_⟩
  constructor
  · rintro ⟨s,u,rfl⟩
    obtain ⟨e,a⟩ := (h.exact _).mp u
    exact ⟨⟨s,e,rfl⟩,a⟩
  rintro ⟨⟨s,e,rfl⟩,b⟩
  exact ⟨s,(h.exact s).mpr ⟨e,b⟩,rfl⟩

theorem linkUp (h : v.Link w) : (extend v).Link (extend w) :=
  let ⟨t,a,b⟩ := h
  ⟨extend t,onUp a,onUp b⟩

def contract (h : (extend v).has (up r)) := v.restrict (hasUp.mp h)

theorem shrinkPath (h : (extend v).has (up r)) :
    extend (contract h) = (extend v).restrict h :=
  Vertex.sameRoot ((onUp (v.contract (hasUp.mp h))).comparable
    ((extend v).contract h) Order.rfl) rfl

variable [Capacity M]
theorem countVertices [SmallFrame R] (q : R.D) : Size M (Vertex (Above q)) := by
  apply (R.sizeD.pair (fun t => here q.val t.val)).via
    (fun v => ⟨v.root.val,extend v,rfl⟩)
  intro v w h
  have e := congrArg
    (fun z : (Σ t : R.D, At q.val t.val) => z.2.val) h
  exact extend_inj e

theorem profile {i : R.I} : Ground.HasProfile R.ground v i ↔
    Ground.HasProfile S.ground (extend v) (R.forget i) := by
  constructor
  · intro m a e
    exact hasUp.trans (m (back a e) e)
  intro m a e
  exact hasUp.symm.trans (m (up a) e)

end Frame
end Suborder
end Setup
end
end DiagramStage.Construction
#print axioms DiagramStage.Construction.Setup.Suborder.Frame.countVertices
