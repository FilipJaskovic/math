import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.ReadingRoot

/-!
The marker at the activation root of the prescribed old coefficient.
Its product with the old return arrow is exactly that coefficient.
This calculation also applies after an open marker has closed.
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
open Data Plan
open LiftedLetters (Symbol Gate)
open Position

namespace Span
variable {a b : Span P d} {p : P}

theorem Rep.unique (h : Rep a p) (k : Rep b p) (l : a.left = b.left) : a = b := by
  have j : a.right = b.right := Cut.ext (h.ends.symm.trans (by rw [l,k.ends]))
  apply atSame _ j
  exact (h.below k l).mpr (OldStages.divRefl ((Cut.via _).mpr h.root))

theorem Rep.read (h : Rep a p) {x : Cut P d} (l : a.left = x) :
    ∃ (y : Cut P d) (f : Lift x y), a.read l = ProbeReadings.At.terminal f ∧ At f p := by
  obtain ⟨i,j,f,rfl,k⟩ := h
  subst x
  exact ⟨j,f,rfl,k⟩

theorem betaAfter {x y z : Cut P d} {s : Symbol x y} {f : Lift y z} {g : Lift x z}
    (k : Gate s f g) : At f (beta : P) := by
  cases k
  exact ofLift _

theorem afterCoeff {x y : Cut P d} {s : Symbol x y} (k : Shift.Coeff s (target : P)) :
    ∃ b c, Clears (single s) b c ∧ Rep b (beta : P) ∧ Rep c (target : P) := by
  obtain ⟨z,f,g,t,a⟩ := k
  exact ⟨plain f,plain g,⟨x,y,z,s,f,g,t,rfl,rfl,rfl⟩,Rep.fromAt (betaAfter t),Rep.fromAt a⟩

end Span

namespace Marker
variable {p : Position P H}
variable (P : Type 1) [Data P H] [Original P H] [Plan P H]

omit [Bands H] in
theorem reached : mark P * Step.b = act (target : P) :=
  (stop (P := P)).trans (full (P := P)).symm

omit [Bands H] in
theorem bound : mark P ≤ act (target : P) := leIff.mpr ⟨_,(reached P).symm⟩

def finalCut : Cut P (act (target : P)) := ⟨mark P,bound P⟩

omit [Bands H] in
theorem ended : Ended (finalCut P) := leOfEq (reached P)

omit [Bands H] in
theorem band : Band (Cut.first P (act (target : P))) (finalCut P) :=
  ⟨_,fresh,oneMul _⟩

omit [Bands H] in
theorem finalDesc : Describes (Cut.first P (act (target : P))) (tip (finalCut P))
    (target : P) := by
  refine ⟨?_,by rw [firstTail]; exact Order.rfl⟩
  rw [tipVal (ended P)]
  exact (oneMul _).trans (stop (P := P)).symm

def closedLetter : Symbol (Cut.first P (act (target : P))) (finalCut P) :=
  Symbol.closed (band P) (ended P) (lift (finalDesc P))

theorem coeff : Shift.Coeff (closedLetter P) (target : P) :=
  ⟨_,_,_,Gate.cross _ _ _,ofLift (finalDesc P)⟩

def closed : Position P H :=
  ⟨act (target : P),Span.single (closedLetter P),rfl⟩

theorem ends : (closed P).endpt = mark P := rfl

theorem root : (closed P).root = act (target : P) := rfl


theorem fits : Fits (closed P) (old (beta : P)) := by
  change (closed P).root ≤ (closed P).endpt*(old (beta : P)).root
  rw [root,ends,oldRoot,betaRoot,reached]
  exact Order.rfl

theorem product : closed P * old (beta : P) = old (target : P) := by
  have eq : (old (target : P)).root = (closed P).endpt*(old (beta : P)).root := by
    rw [oldRoot,ends,oldRoot,betaRoot,reached]
  suffices m : Position.Joins (closed P) (old (beta : P)) (old (target : P)) from m.value.symm
  refine ⟨fits P,eq,?_⟩
  obtain ⟨b,c,k,h,u⟩ := Span.afterCoeff (coeff P)
  let v := Shift.exactAt _ eq.symm
  have a := (oldRep (beta : P)).map v
  have j : (old (beta : P)).draw (leOfEq eq.symm) = b := by
    refine Span.Rep.unique a h ?_
    refine Cut.ext ((drawStart (leOfEq eq.symm)).trans ?_)
    exact congrArg Cut.val k.link.mid
  have y : (old (target : P)).arc = c :=
    (oldRep _).unique u (Cut.ext ((old _).origin.trans (congrArg Cut.val k.link.start.symm)))
  have l : (closed P).widen (show (closed P).root ≤ (old (target : P)).root from Order.rfl) =
      Span.single (closedLetter P) := same _
  rw [l,j,y]
  exact k.link

theorem rowInside (i : Nat) : old (row i : P) ≤ closed P := by
  let a : P := row i
  have h : (old a).root ≤ (closed P).root := Cones.active (under i)
  have z : Span.Rep ((old a).widen h) a := (oldRep _).map _
  refine ⟨h,?_⟩
  have m : ((old a).widen h).left = Cut.first P (act (target : P)) :=
    Cut.ext (widenStart h)
  obtain ⟨x,y,f,e,k⟩ := z
  rw [e] at m
  change x = Cut.first P (act (target : P)) at m
  subst x
  have l : y ≤ finalCut P := by
    have w := k.valid.endpt
    change 1 * hor a = y.val at w
    rw [oneMul] at w
    change y.val ≤ mark P
    exact trans (leOfEq w.symm) (visible (P := P) i)
  have j := (compFactor k (ofLift (finalDesc P))).mpr (by
    erw [firstTail]
    exact ⟨_,under i,Order.rfl,rfl,Order.rfl⟩)
  rw [e]
  exact (Span.singleIff f (closedLetter P)).mpr (LiftedLetters.closedPrefix l j)

end Marker
end
end LiftedIntervals

#print axioms LiftedIntervals.Marker.product
#print axioms LiftedIntervals.Marker.rowInside
