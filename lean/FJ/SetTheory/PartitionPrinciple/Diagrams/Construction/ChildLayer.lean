import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Attachment

/-!
The second sort in one layer. This is a system of positions acted
on by old arrows. A continuation can always be calculated in a single
copy. The projection of a least common continuation is a least common
continuation on the first sort, even if there are several representatives.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords DiagramMerger MergerWords
open DiagramStage.System (endpt root source fits)
open Monoid
open Order (trans)
noncomputable section

variable {P T I : Type 1} [Monoid T] [Joins T] [Order P] [Mul P] [System P T]
open Action (push)

class ChildLayer (L : Type 1) (P T K : outParam (Type 1)) [Monoid T] [Action T K]
    [Order P] [Mul P] [System P T] extends Order L where
  tip : L → K
  last : L → K
  act : L → P → L
  bound : ∀ x, tip x ≤ last x
  hor : ∀ {x y}, x ≤ y → tip x ≤ tip y
  active : ∀ {x y}, x ≤ y → last x ≤ last y
  vertical : ∀ {x y z}, x ≤ y → x ≤ z → tip y = tip x → last y ≤ last z → y ≤ z
  restrictTo : ∀ {x d}, last x ≤ d → ∃ y, x ≤ y ∧ tip y = tip x ∧ last y = d
  actEnd : ∀ {x p}, last x ≤ push (tip x) (root p) → tip (act x p) = push (tip x) (endpt p)
  actRoot : ∀ {x p}, last x ≤ push (tip x) (root p) → last (act x p) = push (tip x) (root p)
  extend : ∀ {x p}, last x ≤ push (tip x) (root p) → x ≤ act x p
  divide : ∀ {x y}, x ≤ y → ∃ p, last x ≤ push (tip x) (root p) ∧ y = act x p
  order : ∀ {x p q}, last x ≤ push (tip x) (root p) → last x ≤ push (tip x) (root q) →
    (act x p ≤ act x q ↔ p ≤ q)
  sameLeft : ∀ {x y p}, x ≤ y → tip y = tip x → last x ≤ push (tip x) (root p) →
    last y ≤ push (tip y) (root p) → act x p = act y p
  assoc : ∀ {x p q}, last x ≤ push (tip x) (root p) → fits p q →
    last x ≤ push (tip x) (root (p*q)) → act (act x p) q = act x (p*q)
  joins : ∀ {x y}, Compatible x y → ∃ z, Join x y z ∧ Join (tip x) (tip y) (tip z)

namespace Attachment
variable (D : Attachment I P T)
variable {i j : I} {p q t : P} {x y z : D.Child}

def projection : Projection D.layer D.parent.layer where
  old := endpt
  project := D.front
  respects h := (D.frontRep h).symm
  monotone := System.hor
  oldJoins := System.joins
  starts := D.starts

theorem compare {a b : T} :
    D.parent.atPoint i a ≤ D.parent.atPoint i b ↔ a ≤ b :=
  D.parent.layer.within rfl rfl

omit [Joins T] in
theorem oneToOne {a b : T} (e : D.parent.atPoint i a = D.parent.atPoint i b) : a = b :=
  D.parent.inside (D.parent.equal.mp e)

theorem whenFits (h : D.Is i p x) :
    D.last x ≤ push (D.front x) (root q) ↔ fits p q := by
  rw [D.frontRep h,D.lastRep h]
  exact D.compare

open Classical in
def thenOld (x : D.Child) (t : P) : D.Child :=
  if h : fits (D.point x) t then
    D.label (D.coord x) (D.point x*t) (trans (D.default x).choose (System.active (System.extend h)))
  else x

omit [Joins T] in
theorem thenRep (h : D.Is i p x) (l : fits p q) : D.Is i (p*q) (D.thenOld x q) := by
  obtain ⟨v,e,t,k⟩ := D.advance h (D.default x) l
  have r : D.Is (D.coord x) (D.point x*q) (D.thenOld x q) := by
    rw [thenOld,dif_pos k]
    exact D.placed
  exact D.sameChild t r ▸ e

omit [Joins T] in
theorem atMore (h : D.Is i p x) (k : D.layer.below x y) :
    ∃ q, D.Is i q y ∧ p ≤ q := D.layer.reflect h k

theorem verticalChild (a : D.layer.below x y) (b : D.layer.below x z)
    (e : D.front y = D.front x) (k : D.last y ≤ D.last z) : D.layer.below y z := by
  obtain ⟨i,p,h⟩ := D.covers x
  obtain ⟨q,l,t⟩ := D.atMore h a
  obtain ⟨r,m,u⟩ := D.atMore h b
  rw [D.frontRep l,D.frontRep h] at e
  rw [D.lastRep l,D.lastRep m,D.compare] at k
  exact (D.layer.within l m).mpr (System.vertical t u (D.oneToOne e) k)

theorem restrictChild {d : D.parent.Space} (k : D.last x ≤ d) :
    ∃ y, D.layer.below x y ∧ D.front y = D.front x ∧ D.last y = d := by
  obtain ⟨i,p,h⟩ := D.covers x
  rw [D.lastRep h] at k
  obtain ⟨v,e,t⟩ := D.parent.layer.reflect (i := i) (a := root p) rfl k
  obtain ⟨q,u,a,b⟩ := System.restrictTo (p := p) t
  obtain ⟨y,w⟩ := D.layer.complete h u
  refine ⟨y,(D.layer.within h w).mpr u,?_,?_⟩
  · rw [D.frontRep w,D.frontRep h,a]
  rw [D.lastRep w,b]
  exact e


instance children : ChildLayer D.Child P T D.parent.Space where
  toOrder := D.layer.order
  tip := D.front
  last := D.last
  act := D.thenOld
  bound := by
    intro x
    obtain ⟨_,_,h⟩ := D.covers x
    rw [D.frontRep h,D.lastRep h,D.compare]
    exact System.bound _
  hor := D.projection.movesUp
  active := by
    intro x y k
    obtain ⟨_,_,h⟩ := D.covers x
    obtain ⟨_,l,t⟩ := D.atMore h k
    rw [D.lastRep h,D.lastRep l,D.compare]
    exact System.active t
  vertical := D.verticalChild
  restrictTo := D.restrictChild
  actEnd := by
    intro x p k
    obtain ⟨_,_,h⟩ := D.covers x
    have l := (D.whenFits h).mp k
    rw [D.frontRep h,D.frontRep (D.thenRep h l),System.mulEnd l]
    rfl
  actRoot := by
    intro x p k
    obtain ⟨_,_,h⟩ := D.covers x
    have l := (D.whenFits h).mp k
    rw [D.frontRep h,D.lastRep (D.thenRep h l),System.mulRoot l]
    rfl
  extend := by
    intro x p k
    obtain ⟨_,_,h⟩ := D.covers x
    have l := (D.whenFits h).mp k
    exact (D.layer.within h (D.thenRep h l)).mpr (System.extend l)
  divide := by
    intro x y k
    obtain ⟨_,_,h⟩ := D.covers x
    obtain ⟨_,l,t⟩ := D.atMore h k
    obtain ⟨p,f,rfl⟩ := System.divide t
    exact ⟨p,(D.whenFits h).mpr f,D.sameChild l (D.thenRep h f)⟩
  order := by
    intro x p q e t
    obtain ⟨_,_,h⟩ := D.covers x
    have a := (D.whenFits h).mp e
    have b := (D.whenFits h).mp t
    exact (D.layer.within (D.thenRep h a) (D.thenRep h b)).trans (System.order a b)
  sameLeft := by
    intro x y p k l a b
    obtain ⟨_,_,h⟩ := D.covers x
    obtain ⟨_,s,w⟩ := D.atMore h k
    rw [D.frontRep s,D.frontRep h] at l
    have u := (D.whenFits h).mp a
    have v := (D.whenFits s).mp b
    apply D.sameChild (D.thenRep h u)
    rw [System.sameLeft w (D.oneToOne l) u v]
    exact D.thenRep s v
  assoc := by
    intro x p q a k l
    obtain ⟨_,_,h⟩ := D.covers x
    have r := (D.whenFits h).mp a
    have t := (D.whenFits h).mp l
    obtain ⟨z,y⟩ := System.assoc r k t
    apply D.sameChild (D.thenRep (D.thenRep h r) z)
    rw [y]
    exact D.thenRep h t
  joins := by
    letI := D.layer.order
    rintro x y ⟨w,k,l⟩
    obtain ⟨z,u,v⟩ := D.projection.joined k l
    exact ⟨z,⟨u.left,u.right,u.least⟩,⟨v.left,v.right,v.least⟩⟩

end Attachment
end
end DiagramStage
#print axioms DiagramStage.Attachment.children
