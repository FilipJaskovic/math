import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.ClosedCopy

/-!
The marker of the open probe. Its initial class has one representative
for each row. At the specified later root its restriction is the
closed marker, with the prescribed coefficient.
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
open Data Plan Position
open LiftedLetters (Entry Symbol ofEntry)
open Shift (basis)

namespace Marker
variable {p q : P}
omit [Bands H] [Plan P H] in
theorem firstFactor (h : hor p = 1) (t : p ≤ q) : factorOf t = q := by
  have u := Cones.sameLeft (Original.start p) (h.trans Original.horId.symm)
    (starts _) (needed t)
  rwa [factorEq,Original.unit] at u

structure Start (P : Type 1) [Data P H] [Original P H] [Plan P H] : Prop where
  first : hor (row 0 : P) = 1
  active : enabled P

def top (P : Type 1) [Data P H] [Original P H] [Plan P H] : Cut P (mark P) :=
  ⟨_,Order.rfl⟩

omit [Bands H] in
theorem notYet (P : Type 1) [Data P H] [Original P H] [Plan P H] : ¬Ended (top P) := by
  intro k
  apply Step.proper (T := H)
  apply (cancelLe (mark P)).mp
  rw [mulOne]
  exact k

namespace Start
variable (a : Start (H := H) P)

def init : Node (top P) :=
  ⟨0,Cut.first P _,a.active,by
    have t := rowPos (P := P) 0
    rw [a.first] at t
    exact t,notYet P⟩

def level (i : Nat) : Node (top P) :=
  ⟨i,⟨hor (row i : P),visible i⟩,a.active,rowPos (P := P) i,notYet P⟩

def initial : Entry (Cut.first P (mark P)) (top P) := ⟨a.init,ident _⟩

def free : Position P H :=
  ⟨mark P,Span.single (basis a.init),rfl⟩

theorem letters : letter a.free := ⟨_,_,basis a.init,rfl⟩

theorem endFree : a.free.endpt = mark P := rfl

theorem rootFree : a.free.root = mark P := rfl

omit [Bands H] in
theorem terminalAt : terminal P a.init.level = (target : P) := firstFactor a.first _

omit [Bands H] in
theorem update {i : Node (top P)} (h : Node.Follows a.init i) :
    At (comp (ident a.init.cut) (Node.next h)) (row i.level : P) := by
  rw [compLeft]
  have e : inc P h.le = row i.level := firstFactor a.first _
  rw [←e]
  exact ofLift (Node.incDesc h)

omit [Bands H] in
theorem runs (i : Nat) : Node.Follows a.init (a.level i) := by
  refine ⟨Nat.zero_le _,?_⟩
  rw [show inc P (show a.init.level ≤ (a.level i).level from Nat.zero_le _) =
    row i from firstFactor a.first _]
  exact oneMul _

theorem closedAt : a.free ≤ closed P := by
  let u := Shift.up (bound P)
  have x : u.obj a.init.cut = Cut.first P (act (target : P)) := Cut.ext (oneMul _)
  have y : u.obj (top P) = finalCut P := Cut.ext (oneMul _)
  have o : Ended (u.obj (top P)) := y.symm ▸ ended P
  have k := u.finalCoeff o a.init
  rw [a.terminalAt] at k
  have l := Shift.sameCoeff x y k (coeff P)
  refine ⟨bound P,?_⟩
  change ((Span.single (basis a.init)).change (u.change P)).Below
    (Span.single (closedLetter P))
  rw [Span.changeSingle]
  have same : ∀ {v w v' w' : Cut P (act (target : P))} {p : Symbol v w}
      {q : Symbol v' w'}, v = v' → w = w' → HEq p q →
      (Span.single p).Below (Span.single q) := by
    intro v w v' w' p q e t l
    subst v' w'; cases l
    exact Segment.refl _
  exact same x y l

theorem fitsFree : Fits a.free (old (beta : P)) := by
  change a.free.root ≤ a.free.endpt*(old (beta : P)).root
  rw [rootFree,endFree,oldRoot,betaRoot]
  exact append _ _

theorem freeProduct : a.free * old (beta : P) = old (target : P) :=
  (Algebra.sameLeft a.closedAt rfl a.fitsFree (fits P)).trans (product P)


theorem rowInside (i : Nat) : old (row i : P) ≤ a.free := by
  have t : (old (row i : P)).root ≤ a.free.root := ready a.active i
  have h : Span.Rep ((old (row i : P)).widen t) (row i : P) := (oldRep _).map _
  let s := comp (ident a.init.cut) (Node.next (a.runs i))
  have l : Span.Rep (Span.plain s) (row i : P) := Span.Rep.fromAt (a.update _)
  have e : ((old (row i : P)).widen t) = Span.plain s :=
    h.unique l (Cut.ext (widenStart _))
  refine ⟨t,?_⟩
  rw [e]
  apply (Span.singleIff s (basis a.init)).mpr
  have y : ofEntry a.initial = ofEntry (⟨a.level i,s⟩ : Entry a.init.cut (top P)) :=
    LiftedLetters.entryExtended a.initial (a.runs i)
  change LiftedLetters.DivLetter s (Symbol.fresh (ofEntry a.initial))
  rw [y]
  exact LiftedLetters.entryPrefix (⟨a.level i,s⟩ : Entry a.init.cut (top P))

theorem name (o : P) (l : old o ≤ a.free) :
    ∃ (y : Cut P (mark P)) (f : Lift (Cut.first P (mark P)) y),
      read (mark P) (old o) = ProbeReadings.At.terminal f ∧ At f o := by
  have t : (old o).root ≤ mark P := prior l
  rw [readAtRoot t]
  have k : Span.Rep ((old o).widen t) o := (oldRep _).map _
  exact k.read _

def view : ProbeSurvival.OpenView (copy P) crosses a.free (row (P := P))
    (Cut P (mark P)) where
  chart := chart P _
  endCut := top P
  initial := a.initial
  markerRead := readHere _
  names := reading P _
  oldRead := a.name
  updates := fun i h => ⟨(i : Node (top P)).level,a.update h⟩

end Start
end Marker
end
end LiftedIntervals

#print axioms LiftedIntervals.Marker.Start.freeProduct
#print axioms LiftedIntervals.Marker.Start.rowInside
#print axioms LiftedIntervals.Marker.Start.view
