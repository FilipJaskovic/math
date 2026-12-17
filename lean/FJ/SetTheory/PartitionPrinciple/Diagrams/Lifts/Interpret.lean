import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.PositionLaws
import FJ.SetTheory.PartitionPrinciple.Diagrams.Survival

/-!
A word reading for a segment out of a chosen cut. The word includes
its final cut. Divisibility in a reading allows arbitrary suffixes,
whereas segments carry normalized suffixes.
-/
namespace ProbeWords.Segment
variable {X : Type 1} [Alphabet X] [Laws X] {a b c : Segment X} {i j k : X}
open ProbeReadings (suffixNormal)

def read (a : Segment X) (h : a.left = i) : ProbeReadings.At i :=
  h ▸ (⟨a.right,a.arrow.val⟩ : ProbeReadings.At a.left)

theorem readEnd (h : a.left = i) : (a.read h).1 = a.right := by
  subst i
  rfl

theorem Link.div (l : Link a b c) (h : a.left = i) (t : c.left = i) :
    ProbeReadings.At.Div (a.read h) (c.read t) := by
  subst i
  cases l with
  | join f g => exact ⟨g.val,rfl⟩

theorem readIff (h : a.left = i) (t : b.left = i) :
    a.Below b ↔ ProbeReadings.At.Div (a.read h) (b.read t) := by
  constructor
  · rintro ⟨_,l⟩
    exact l.div h t
  cases a with
  | mk x y f =>
    cases b with
    | mk u z g =>
      change x = i at h
      change u = i at t
      subst i u
      intro l
      obtain ⟨v,e⟩ := l
      change g.val = ProbeWords.run f.val v at e
      let p : Arrow y z := ⟨v,suffixNormal f.val v (e ▸ g.property)⟩
      have d : cat f p = ⟨x,z,g⟩ := by
        refine Segment.ext rfl rfl ?_
        exact heq_of_eq e.symm
      rw [←d]
      exact ⟨_,Link.join f p⟩
end ProbeWords.Segment


namespace LiftedIntervals
open HorizontalProbe LiftedProbe ProbeWords DiagramAlignments
open Monoid
open Order (trans)
open scoped LiftedLetters
attribute [local instance] mode
noncomputable section

variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
  {d e g x y : H}
open Data
open OldStages (divAt OldSystem)
open LiftedLetters (Symbol)

namespace Span

variable {a b c : Span P d} {p q : P} {x y z : Cut P d}

theorem plainIff (f : Lift x y) (l : Lift x z) :
    (plain f).Below (plain l) ↔ ∃ v, l = comp f v := by
  rw [Segment.readIff (i := x) rfl rfl]
  exact DivWord.last_iff

theorem singleIff (f : Lift x y) (l : Symbol x z) :
    (plain f).Below (single l) ↔ DivLetter (x := x) (y := y) (z := z) f l := by
  rw [Segment.readIff (i := x) rfl rfl]
  exact DivWord.more_iff

def Rep (a : Span P d) (p : P) :=
  ∃ (x y : Cut P d) (f : Lift x y), a = plain f ∧ At f p

namespace Rep

theorem fromAt {f : Lift x y} (h : At f p) : Rep (plain f) p :=
  ⟨_,_,_,rfl,h⟩

theorem ends (h : Rep a p) : a.left.val * hor p = a.right.val := by
  obtain ⟨_,_,_,rfl,k⟩ := h
  exact k.valid.endpt

theorem root (h : Rep a p) : a.left.val * act p ≤ d := by
  obtain ⟨_,_,_,rfl,k⟩ := h
  exact (Cut.via _).mp k.valid.root

theorem empty (h : Rep a p) : a.size = 0 := by
  obtain ⟨_,_,_,rfl,_⟩ := h
  rfl

theorem map (h : Rep a p) (u : Shift d e) : Rep (a.change (u.change P)) p := by
  obtain ⟨_,_,f,rfl,k⟩ := h
  rw [changePlain]
  exact fromAt (u.mapAt k)

theorem below (h : Rep a p) (k : Rep b q) (m : a.left = b.left) :
    a.Below b ↔ divAt a.left.tail p q := by
  obtain ⟨x,y,f,rfl,h⟩ := h
  obtain ⟨u,v,l,rfl,k⟩ := k
  change x = u at m
  subst u
  exact (plainIff f l).trans (compFactor h k)

theorem next (h : Rep a p) (k : Rep b q) (m : Segment.Link a b c) (t : Fits p q) :
    Rep c (p*q) := by
  obtain ⟨x,y,f,rfl,h⟩ := h
  obtain ⟨u,v,l,rfl,k⟩ := k
  have e : y = u := m.mid
  subst u
  rw [m.unique (Segment.Link.join (plain f).arrow (plain l).arrow)]
  exact fromAt (h.compAt k t)

theorem start (h : Rep a p) (m : a.left.val = 1) : act p ≤ d := by
  have t := h.root
  rw [m,oneMul] at t
  exact t

theorem endpoint (h : Rep a p) (m : a.left.val = 1) : a.right.val = hor p := by
  have t := h.ends
  rw [m,oneMul] at t
  exact t.symm

theorem test (h : Rep a p) (k : Rep b q) (m : a.left.val = 1) (l : b.left.val = 1) :
    a.Below b ↔ divAt d p q := by
  have t : a.left = Cut.first P d := Cut.ext m
  rw [h.below k (Cut.ext (m.trans l.symm)),t,firstTail]

end Rep
end Span


namespace Position
variable {p q : Position P H} {a b : P}

def originalAt (a : P) (h : act a ≤ d) : Position P H :=
  let x := Cut.first P d
  let y : Cut P d := ⟨hor a,trans (Original.range _) h⟩
  let r : Describes x y a := ⟨oneMul _, by rw [firstTail]; exact h⟩
  ⟨d,Span.plain (lift r),rfl⟩

theorem descAt (a : P) (h : act a ≤ d) : Span.Rep (originalAt a h).arc a :=
  Span.Rep.fromAt (ofLift _)

theorem present (h : size p = 0) : ∃ a, Span.Rep p.arc a := by
  obtain ⟨_,_,f,t⟩ := Span.plainOfZero (a := p.arc) h
  obtain ⟨a,k⟩ := At.someRep f
  exact ⟨a,_,_,_,t,k⟩

theorem orderTest (h : Span.Rep p.arc a) (k : Span.Rep q.arc b) :
    p ≤ q ↔ p.root ≤ q.root ∧ divAt q.root a b := by
  constructor
  · intro l
    have m := prior l
    have z : Span.Rep (p.widen m) a := h.map _
    exact ⟨m,(z.test k (widenStart _) q.origin).mp (Prefix.inside l)⟩
  rintro ⟨m,u⟩
  have z : Span.Rep (p.widen m) a := h.map _
  exact ⟨m,(z.test k (widenStart _) q.origin).mpr u⟩

def presentation (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    ProbeOrigin.Presentation P (Position P H) H where
  rep a p := Span.Rep p.arc a
  endpoint := fun {_ p} h => h.endpoint p.origin
  zero := fun h => h.empty
  cover := present
  extend := by
    intro a d t
    exact ⟨originalAt a t,descAt _ _,rfl⟩
  orderTest := orderTest

def old (a : P) : Position P H := originalAt a Order.rfl

theorem oldRoot (a : P) : (old a).root = act a := rfl

theorem oldRep (a : P) : Span.Rep (old a).arc a := descAt _ _

theorem oldHor (a : P) : (old a).endpt = hor a := (oldRep _).endpoint (old a).origin

theorem oldOrder : old a ≤ old b ↔ a ≤ b := by
  rw [orderTest (oldRep _) (oldRep _),oldRoot,oldRoot]
  constructor
  · rintro ⟨_,z,x,y,h,k⟩
    exact trans x (Cones.vertical y Order.rfl h k)
  intro l
  exact ⟨Cones.active l,b,l,Order.rfl,rfl,Order.rfl⟩

theorem identified (r : Span.Rep p.arc a) (h : p.root = act a) : old a = p := by
  apply Order.antisymm
  · exact (orderTest (oldRep a) r).mpr ⟨leOfEq h.symm,OldStages.divRefl (leOfEq h.symm)⟩
  exact (orderTest r (oldRep a)).mpr ⟨leOfEq h,OldStages.divRefl Order.rfl⟩

theorem oldStage (h : Step.prior p.root) (k : size p = 0) : ∃ a, old a = p := by
  obtain ⟨a,x,y,f,l,m⟩ := present k
  have t : x = Cut.first P p.root := Cut.ext
    ((congrArg (fun z => z.left.val) l.symm).trans p.origin)
  have o : p.root ≤ x.tail := by rw [t,firstTail]; exact Order.rfl
  have w := (show Span.Rep p.arc a from ⟨_,_,_,l,m⟩).start p.origin
  obtain ⟨b,u,_,_,v⟩ := m.atRoot h w o
  exact ⟨b,identified ⟨_,_,_,l,u⟩ v.symm⟩

def copy (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    ProbeSurvival.Copy (presentation (H := H) P) where
  j := old
  root := oldRoot
  name := oldRep
  order := oldOrder
  back := oldStage

theorem oldFits (t : Fits a b) : Fits (old a) (old b) := by
  change (old a).root ≤ (old a).endpt*(old b).root
  rw [oldHor,oldRoot,oldRoot]
  exact t

theorem oldMul (t : Fits a b) : old (a*b) = old a * old b := by
  have m := multiply (oldFits t)
  have k := (oldRep a).map (Shift.up m.up)
  have u := (oldRep b).map (Shift.exactAt _ m.root.symm)
  exact identified (k.next u m.pieces t)
    (m.root.trans (by rw [oldHor,oldRoot,Cones.actProduct t]))

end Position
end
end LiftedIntervals

#print axioms LiftedIntervals.Position.copy
#print axioms LiftedIntervals.Position.oldMul
