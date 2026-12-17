import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Products

/-!
Derive the structural laws used by the probe induction, including
the decrease in length on passage to a displayed suffix. No
intersection hypothesis is made about the new positions.
-/
namespace LiftedIntervals
open HorizontalProbe LiftedProbe ProbeWords DiagramAlignments
open Monoid
open Order (trans)
open scoped LiftedLetters
attribute [local instance] mode
noncomputable section

variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
  {d e g x y : H}
open LiftedLetters (Symbol)
open Word

namespace Span
variable {x y z : Cut P d} {a b t : Span P d}

def plain (f : Lift x y) : Span P d := ⟨x,y,⟨last f, lastNormal _⟩⟩

def single (p : Symbol x y) : Span P d :=
  ⟨x,y,⟨more p (last (Alphabet.unit y)),by
    rw [←putUnit]
    exact putNormal _ (lastNormal _)⟩⟩

def One (a : Span P d) : Prop := ∃ (x y : Cut P d) (p : Symbol x y), a = single p

theorem One.sizeOne (h : One a) : a.size = 1 := by
  obtain ⟨_,_,_,rfl⟩ := h
  rfl

theorem One.project (h : One a) : Band a.left a.right := by
  obtain ⟨_,_,p,rfl⟩ := h
  exact Shift.typed p

theorem changePlain (u : Shift d e) (f : Lift x y) :
    (plain f).change (u.change P) = plain (u.map f) := rfl

theorem changeSingle (u : Shift d e) (p : Symbol x y) :
    (single p).change (u.change P) = single (u.send p) := by
  refine Segment.ext rfl rfl ?_
  apply heq_of_eq
  let F := u.change P
  change put (F.symbol p) (last (F.arrow (Alphabet.unit y))) =
    more (F.symbol p) (last (Alphabet.unit (F.obj y)))
  rw [F.units]
  exact putUnit _

theorem One.change (h : One a) (u : Shift d e) : One (a.change (u.change P)) := by
  obtain ⟨_,_,_,rfl⟩ := h
  exact ⟨_,_,_,changeSingle _ _⟩

theorem plainOfZero (h : a.size = 0) :
    ∃ (x y : Cut P d) (f : Lift x y), a = plain f := by
  cases a with
  | mk x y w =>
    change len w.val = 0 at h
    cases w with
    | mk w _ =>
      cases w with
      | last f => exact ⟨x,y,f,rfl⟩
      | more => contradiction

theorem takeFirst (h : a.size ≠ 0) :
    ∃ b t : Span P d, Segment.Link b t a ∧ One b ∧ t.size < a.size := by
  cases a with
  | mk x y w =>
    change len w.val ≠ 0 at h
    cases w with
    | mk w n =>
      cases w with
      | last => contradiction
      | more p u =>
        rename_i a
        obtain ⟨k,b⟩ := (moreNormal p).mp n
        let t : Arrow a y := ⟨u,k⟩
        have e : Segment.cat (single p).arrow t = ⟨x,y,⟨more p u,n⟩⟩ := by
          refine Segment.ext rfl rfl ?_
          apply heq_of_eq
          change put p (pre (Alphabet.unit _) u) = more p u
          rw [preUnit,putNo b]
        refine ⟨single p,⟨a,y,t⟩,?_,⟨x,a,p,rfl⟩,Nat.lt_succ_self _⟩
        rw [←e]
        exact Segment.Link.join (single p).arrow t
end Span

namespace Position
instance data : Data (Position P H) H where
  hor := endpt
  act := root
  size f := f.arc.size
  letter f := Span.One f.arc

variable {p q r : Position P H}

theorem project (h : Data.letter p) : Step.symbol p.endpt := by
  obtain ⟨s,l,k⟩ := Span.One.project h
  rw [p.origin,oneMul] at k
  change Step.symbol p.arc.right.val
  exact k ▸ l

theorem plainHor (h : Data.size p = 0) : Step.prior p.endpt := by
  obtain ⟨x,y,f,e⟩ := Span.plainOfZero (a := p.arc) h
  obtain ⟨a,r⟩ := At.someRep f
  have k := r.valid.endpt
  have s : x.val = 1 := (congrArg (fun t => t.left.val) e.symm).trans p.origin
  rw [s,oneMul] at k
  have t : Data.hor a = p.endpt := k.trans (congrArg (fun m => m.right.val) e.symm)
  exact t ▸ Original.oldStep a

theorem startsWith {a b : Span P p.root} (h : Segment.Link a b p.arc) (l : Span.One a)
    (s : b.size < p.arc.size) : ∃ u v, Begins p u v := by
  let u : Position P H := ⟨p.root,a,(congrArg Cut.val h.start.symm).trans p.origin⟩
  obtain ⟨v,k,w⟩ := readAt b (x := u.endpt) (congrArg Cut.val h.mid.symm)
  have fit : u.root ≤ u.endpt*v.root := leOfEq k.symm
  have j : Joins u v p := by
    refine ⟨fit,k.symm,?_⟩
    rw [w]
    have e : u.widen (show u.root ≤ p.root from Order.rfl) = a := same u
    rw [e]
    exact h
  rw [←w,drawLen _ k] at s
  exact ⟨u,v,l,fit,j.value,rfl,s⟩

theorem front (h : Data.letter p) : Front p p := by
  obtain ⟨q,k⟩ := suffix (Order.rfl (a := p))
  have e := k.pieces
  rw [same] at e
  have t := e.cancel (Segment.Link.atEnd _)
  have s := congrArg Segment.size t
  rw [drawLen _ k.root.symm] at s
  have n : q.arc.size = 0 := s
  exact Or.inr ⟨q,h,k.fits,k.value,rfl,by
    change q.arc.size < p.arc.size
    rw [n,Span.One.sizeOne h]
    exact Nat.zero_lt_succ _⟩

theorem restriction (h : p.root ≤ d) : Restricts p (p.atRoot h) d :=
  ⟨toRoot h,widthRoot h,rfl,widenLen h⟩

instance algebra : Algebra (Position P H) H where
  range := bound
  horiz := endLe
  active := prior
  vertical := vertical
  restrictTo h := ⟨_,restriction h⟩
  mulHor h := (multiply h).ends
  mulAct h := (multiply h).root
  extendsLeft h := (multiply h).left
  factor h := by
    obtain ⟨q,k⟩ := suffix h
    exact ⟨q,k.fits,k.value⟩
  mulOrder h k := (multiply h).order (multiply k)
  sameLeft h e k l := Joins.sameFirst h e (multiply k) (multiply l)
  lenOld h := (multiply h).old
  assocFit := assocFit
  split h := by
    obtain ⟨_,_,k,l,s⟩ := Span.takeFirst h
    exact startsWith k l s
  zeroHor := plainHor
  letterFresh h := (start _).notOld (project h)
  intervalOld := by
    intro p u h k t
    have e := (multiply t).root
    have v := atOld (project h) k p.bound
    have r : Step.b ≤ u.root := (cancelLe p.endpt).mp (trans v t)
    change Step.prior (p*u).root ↔ Step.prior u.root
    rw [e]
    exact translateOld (project h) r

end Position
end
end LiftedIntervals
#print axioms LiftedIntervals.Position.algebra
