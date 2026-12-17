import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Category
import FJ.SetTheory.PartitionPrinciple.Diagrams.MergerWords

/-!
A simultaneous prescription on the two sorts. Shared roots
and shared horizontal starts are part of its input. The action
on equivalence classes of children is derived from this input.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords DiagramMerger MergerWords
open DiagramStage.System (endpt root source fits)
open Monoid
open Order (trans)
noncomputable section

variable {P T I : Type 1} [Monoid T] [Joins T] [Order P] [Mul P] [System P T]
section Helper
omit [Joins T]
namespace System
variable {p q r g : P}
theorem longFits (a : fits p q) (b : fits q r) : fits p (q*r) :=
  trans a ((cancelLe _).mpr (active (extend b)))

theorem after (a : fits p q) : fits (p*q) r ↔ fits q r := by
  unfold fits Composable
  rw [mulRoot a,mulEnd a,Monoid.assoc,cancelLe]

theorem divideFit (a : fits p q) (b : p*q ≤ p*r) (c : fits p r) :
    q ≤ r := (order a c).mp b
end System
end Helper

structure Place (P : Type 1) [Order P] [Mul P] [System P T] (start : I → T) where
  index : I
  val : P
  ok : start index ≤ root val

/-- A paired overlap relates exactly those two suffixes coming from
one common position in either sort. -/
structure Joint (D : Prescription I T) (start : I → T) (rel : Setoid (Place P start))
    (i j : I) where
  l : P
  r : P
  li : start i ≤ root l
  rj : start j ≤ root r
  domain : source l = source r
  parents : ∀ u v, D.atPoint i u = D.atPoint j v ↔ ∃ w, u = endpt l * w ∧ v = endpt r * w
  leaves : ∀ {p q : P} (a : start i ≤ root p) (b : start j ≤ root q),
    rel.r ⟨i,p,a⟩ ⟨j,q,b⟩ ↔ ∃ w, fits l w ∧ p = l*w ∧ q = r*w

structure Attachment (I P T : Type 1) [Monoid T] [Order P] [Mul P] [System P T] where
  start : I → T
  parent : Prescription I T
  rel : Setoid (Place P start)
  own : ∀ {i p q a b}, rel.r ⟨i,p,a⟩ ⟨i,q,b⟩ → p = q
  meet : ∀ {x y}, rel.r x y → Nonempty (Joint parent start rel x.index y.index)

namespace Joint
variable {D : Prescription I T} {s : I → T} {R : Setoid (Place P s)} {i j : I}
variable (w : Joint D s R i j) {p q : P}
omit [Joins T] in
theorem sameFits (w : Joint D s R i j) : fits w.l p ↔ fits w.r p := by
  rw [System.fitsIff,System.fitsIff,w.domain]

omit [Joins T] in
theorem eqv : R.r ⟨i,w.l,w.li⟩ ⟨j,w.r,w.rj⟩ := by
  obtain ⟨e,t,v⟩ := System.idAt (P := P) (source w.l)
  have h : fits w.l e := System.fitsIff.mpr (leOfEq v.symm)
  exact (w.leaves _ _).mpr ⟨e,h,(System.rightUnit t v).symm,
    (System.rightUnit t (v.trans w.domain)).symm⟩

include w
omit [Joins T] in
theorem projected {a : s i ≤ root p} {b : s j ≤ root q}
    (k : R.r ⟨i,p,a⟩ ⟨j,q,b⟩) :
    D.atPoint i (endpt p) = D.atPoint j (endpt q) ∧
    D.atPoint i (root p) = D.atPoint j (root q) := by
  obtain ⟨v,h,rfl,rfl⟩ := (w.leaves a b).mp k
  have l := w.sameFits.mp h
  exact ⟨(w.parents _ _).mpr ⟨_,System.mulEnd h,System.mulEnd l⟩,
    (w.parents _ _).mpr ⟨_,System.mulRoot h,System.mulRoot l⟩⟩

omit [Joins T] in
theorem append {a : s i ≤ root p} {b : s j ≤ root q}
    (k : R.r ⟨i,p,a⟩ ⟨j,q,b⟩) {t : P} (h : fits p t) :
    ∃ f : fits q t, R.r ⟨i,p*t,trans a (System.active (System.extend h))⟩
      ⟨j,q*t,trans b (System.active (System.extend f))⟩ := by
  obtain ⟨v,e,rfl,rfl⟩ := (w.leaves a b).mp k
  have g := w.sameFits.mp e
  have u := (System.after e).mp h
  have f := (System.after g).mpr u
  exact ⟨f,(w.leaves _ _).mpr ⟨_,System.longFits e u,
    (System.assoc e u (System.longFits e u)).2,(System.assoc g u (System.longFits g u)).2⟩⟩

end Joint


namespace Attachment
variable (D : Attachment I P T)
abbrev Child := Quotient D.rel
def label (i : I) (p : P) (h : D.start i ≤ root p) : D.Child :=
  Quotient.mk D.rel ⟨i,p,h⟩

def Is (i : I) (p : P) (x : D.Child) := ∃ a, D.label i p a = x

section
omit [Joins T]
variable {i j : I} {p q t : P} {x y : D.Child}

theorem placed {k : D.start i ≤ root p} : D.Is i p (D.label i p k) := ⟨k,rfl⟩

theorem covers (x : D.Child) : ∃ i p, D.Is i p x := by
  induction x using Quotient.inductionOn with
  | _ v => exact ⟨v.index,v.val,v.ok,rfl⟩

theorem compatible (h : D.Is i p x) (k : D.Is j q x) :
    Nonempty (Joint D.parent D.start D.rel i j) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,l⟩ := k
  exact D.meet (Quotient.exact l.symm)

theorem agree (h : D.Is i p x) (k : D.Is j q x) :
    D.parent.atPoint i (endpt p) = D.parent.atPoint j (endpt q) ∧
    D.parent.atPoint i (root p) = D.parent.atPoint j (root q) := by
  obtain ⟨w⟩ := D.compatible h k
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,l⟩ := k
  exact w.projected (a := a) (b := b) (Quotient.exact l.symm)

theorem advance (h : D.Is i p x) (k : D.Is j q x) (u : fits p t) :
    ∃ y, D.Is i (p*t) y ∧ D.Is j (q*t) y ∧ fits q t := by
  obtain ⟨w⟩ := D.compatible h k
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,l⟩ := k
  obtain ⟨v,e⟩ := w.append (a := a) (b := b) (Quotient.exact l.symm) u
  exact ⟨_,⟨_,Quotient.sound e⟩,⟨_,rfl⟩,v⟩

theorem sameChild (h : D.Is i p x) (k : D.Is i p y) : x = y := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  rfl

def layer : Layer I P D.Child where
  atPoint := D.Is
  cover := D.covers
  faithful := by
    rintro i p q x ⟨_,rfl⟩ ⟨_,l⟩
    exact D.own (Quotient.exact l.symm)
  single := D.sameChild
  complete := by
    rintro i p q x ⟨a,_⟩ h
    exact ⟨_,D.placed (k := trans a (System.active h))⟩
  continueAcross := by
    intro i j p q u x y h k f m
    obtain ⟨v,l,rfl⟩ := System.divide m
    obtain ⟨z,a,b,c⟩ := D.advance h k l
    exact ⟨q*v,D.sameChild a f ▸ b,System.extend c⟩

def coord (x : D.Child) : I := (D.covers x).choose
def point (x : D.Child) : P := (D.covers x).choose_spec.choose
theorem default (x : D.Child) : D.Is (D.coord x) (D.point x) x :=
  (D.covers x).choose_spec.choose_spec

def front (x : D.Child) := D.parent.atPoint (D.coord x) (endpt (D.point x))
def last (x : D.Child) := D.parent.atPoint (D.coord x) (root (D.point x))

theorem frontRep (h : D.Is i p x) : D.front x = D.parent.atPoint i (endpt p) :=
  (D.agree (D.default x) h).1
theorem lastRep (h : D.Is i p x) : D.last x = D.parent.atPoint i (root p) :=
  (D.agree (D.default x) h).2

theorem starts (h : D.layer.inside i x) (k : D.layer.inside j x) :
    ∃ v, D.layer.Start i j v ∧ D.parent.layer.Start i j (D.front v) := by
  obtain ⟨p,r⟩ := h
  obtain ⟨q,s⟩ := k
  obtain ⟨w⟩ := D.compatible r s
  let v := D.label i w.l w.li
  have a : D.Is i w.l v := D.placed
  have b : D.Is j w.r v := ⟨w.rj,(Quotient.sound w.eqv).symm⟩
  refine ⟨v,⟨⟨_,a⟩,⟨_,b⟩,?_⟩,⟨_,(D.frontRep a).symm⟩,⟨_,(D.frontRep b).symm⟩,?_⟩
  · rintro z ⟨p' ,l⟩ ⟨q',t⟩
    obtain ⟨e,u⟩ := l
    obtain ⟨f,d⟩ := t
    obtain ⟨g,r,m,_⟩ := (w.leaves e f).mp (Quotient.exact (u.trans d.symm))
    exact (D.layer.within a ⟨e,u⟩).mpr (trans (System.extend r) (leOfEq m.symm))
  · rintro z ⟨c,e⟩ ⟨d,u⟩
    obtain ⟨g,r,_⟩ := (w.parents c d).mp (e.trans u.symm)
    exact (D.parent.layer.within (D.frontRep a).symm e).mpr (leIff.mpr ⟨g,r⟩)
end
end Attachment
end
end DiagramStage
#print axioms DiagramStage.Attachment.layer
#print axioms DiagramStage.Attachment.starts
