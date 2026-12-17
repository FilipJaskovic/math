import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Before

/-!
The interpretation at any one root used to transfer the comparison
and crossing lemmas from words to positions.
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
open Data
open LiftedLetters (Symbol Gate)
open ProbeReadings (Slice)
namespace Span
variable {a b c : Span P d} {x y z i : Cut P d}

theorem readPlain (f : Lift i y) :
    (plain f).read (i := i) rfl = ProbeReadings.At.terminal f := rfl

theorem readSingle (p : Symbol i y) :
    (single p).read (i := i) rfl = ProbeReadings.At.singleton p := rfl

theorem readOld (h : a.left = i) (z : a.size = 0) :
    ProbeReadings.At.IsOld (a.read h) := by
  obtain ⟨_,_,f,rfl⟩ := plainOfZero z
  subst i
  exact ⟨_,f,rfl⟩

theorem readLetter (h : a.left = i) (l : One a) :
    ProbeReadings.At.IsLetter (a.read h) := by
  obtain ⟨_,_,p,rfl⟩ := l
  subst i
  exact ⟨_,p,rfl⟩

def Clears (a b c : Span P d) : Prop :=
  ∃ (x y z : Cut P d) (p : Symbol x y) (f : Lift y z) (l : Lift x z),
    Gate p f l ∧ a = single p ∧ b = plain f ∧ c = plain l

namespace Clears

theorem later (h : Clears a b c) (u : Shift d e) :
    Clears (a.change (u.change P)) (b.change (u.change P)) (c.change (u.change P)) := by
  obtain ⟨x,y,z,p,f,l,k,rfl,rfl,rfl⟩ := h
  exact ⟨_,_,_,u.send p,u.map f,u.map l,(u.change P).survives k,changeSingle _ _,rfl,rfl⟩

theorem test (h : Clears a b c) (l : a.left = i) (t : c.left = i) :
    ProbeReadings.At.Match (a.read l) (c.read t) := by
  obtain ⟨x,y,z,p,f,g,k,rfl,rfl,rfl⟩ := h
  subst i
  exact ⟨_,_,p,f,g,k,rfl,rfl⟩

theorem link (h : Clears a b c) : Segment.Link a b c := by
  obtain ⟨x,y,z,p,f,g,k,rfl,rfl,rfl⟩ := h
  have r : Alphabet.gate (x := x) (y := y) (z := z) p f g := k
  have e := putGate r (Word.last (Alphabet.unit z))
  simp only [pre,Laws.compUnit] at e
  have l : Segment.cat (single p).arrow (plain f).arrow = plain g := by
    refine Segment.ext rfl rfl ?_
    apply heq_of_eq
    change put p (pre (Alphabet.unit y) (Word.last f)) = Word.last g
    rw [preUnit]
    exact e
  rw [←l]
  exact Segment.Link.join _ _

theorem sizes (h : Clears a b c) : b.size = 0 ∧ c.size = 0 := by
  obtain ⟨_,_,_,_,_,_,_,rfl,rfl,rfl⟩ := h
  exact ⟨rfl,rfl⟩

theorem endpoint (h : Clears a b c) : c.right.val = a.right.val * Step.b := by
  obtain ⟨x,y,z,p,f,g,k,rfl,rfl,rfl⟩ := h
  cases k with
  | cross s o l => exact tipVal o
end Clears

theorem clearOne (l : One a) (t : Ended a.right) : ∃ b c, Clears a b c := by
  obtain ⟨x,y,p,rfl⟩ := l
  obtain ⟨l,k⟩ := Shift.hasCoeff (p := p) t
  exact ⟨_,_,x,y,_,p,bridge t,l,k,rfl,rfl,rfl⟩
end Span


namespace Position
variable {p q r b : Position P H}

open Classical in
def read (d : H) (p : Position P H) : ProbeReadings.At (Cut.first P d) :=
  if h : p.root ≤ d then (p.widen h).read (Cut.ext (widenStart h))
  else ProbeReadings.At.terminal (ident (Cut.first P d))

theorem readAtRoot (h : p.root ≤ d) :
    read d p = (p.widen h).read (Cut.ext (widenStart h)) := by
  simp only [read,dif_pos h]

theorem readHere (p : Position P H) :
    read p.root p = p.arc.read (i := Cut.first P p.root) (Cut.ext p.origin) := by
  rw [readAtRoot Order.rfl]
  congr 1
  exact p.same

theorem readVal (h : p.root ≤ d) : (read d p).1.val = p.endpt := by
  rw [readAtRoot h,Segment.readEnd,widenEnd]

theorem readLe (h : p.root ≤ d) (k : q.root ≤ d) :
    (p.widen h).Below (q.widen k) ↔ ProbeReadings.At.Div (read d p) (read d q) := by
  rw [readAtRoot h,readAtRoot k]
  exact Segment.readIff _ _

theorem readTest (h : p.root ≤ d) (k : q.root = d) :
    p ≤ q ↔ ProbeReadings.At.Div (read d p) (read d q) := by
  subst d
  rw [←readLe h Order.rfl,same]
  exact ⟨fun n => Prefix.inside n,fun n => ⟨h,n⟩⟩

theorem verticalRead (t : Restricts p q d) : read d p = read d q := by
  have e : q.root = d := t.root
  subst d
  rw [readAtRoot (prior t.below),readHere]
  congr 1
  exact Prefix.sameEnd t.below t.same

theorem oldRead (h : p.root ≤ d) (k : size p = 0) :
    ProbeReadings.At.IsOld (read d p) := by
  rw [readAtRoot h]
  exact Span.readOld _ (Nat.eq_zero_of_le_zero
    (Nat.le_trans (widenLen _) (Nat.le_of_eq k)))

theorem letterRead (h : p.root ≤ d) (k : letter p) :
    ProbeReadings.At.IsLetter (read d p) := by
  rw [readAtRoot h]
  exact Span.readLetter _ (Span.One.change k _)

theorem realize {v : ProbeReadings.At (Cut.first P d)} (h : ProbeReadings.At.IsOld v) :
    ∃ p : Position P H, p.root = d ∧ size p = 0 ∧ read d p = v := by
  obtain ⟨y,f,rfl⟩ := h
  let p : Position P H := ⟨d,Span.plain f,rfl⟩
  exact ⟨p,rfl,rfl,readHere p⟩


def crosses (p b : Position P H) :=
  ∀ d : H, p.root ≤ d → ProbeReadings.At.Match (read d p) (read d (p*b))

theorem existsCrossing {a c : Span P p.root} (k : Span.Clears p.arc a c) :
    ∃ b : Position P H, crosses p b ∧ Fits p b ∧ act (p*b) = act p ∧ size b = 0 ∧
      size (p*b) = 0 ∧ hor (p*b) = ProbeOrigin.edge (hor p) := by
  obtain ⟨b,h,r⟩ := readAt a (x := p.endpt) (congrArg Cut.val k.link.mid.symm)
  let t : Position P H := ⟨p.root,c,(congrArg Cut.val k.link.start).trans p.origin⟩
  have l : Joins p b t := by
    refine ⟨leOfEq h.symm,h.symm,?_⟩
    rw [same,r]
    exact k.link
  have s : b.arc.size = 0 := by
    have w := k.sizes.1
    rw [←r,drawLen _ h] at w
    exact w
  refine ⟨b,?_,l.fits,?_,s,?_,?_⟩
  · intro d h
    rw [←l.value,readAtRoot h,readAtRoot (p := t) h]
    exact (k.later (Shift.up h)).test _ _
  · rw [←l.value]; rfl
  · rw [←l.value]; exact k.sizes.2
  · rw [←l.value]; exact k.endpoint

def chart (P : Type 1) [Data P H] [Original P H] [Plan P H] (d : H) :
    Slice (Position P H) d crosses (Cut P d) where
  start := Cut.first P d
  read := read d
  compare := by
    intro p q h k
    change p.endpt ≤ q.endpt ↔ (read d p).1.val ≤ (read d q).1.val
    rw [readVal h,readVal k]
  vertical := verticalRead
  test := readTest
  zero := oldRead
  one := letterRead
  allOld := realize
  cross := fun h k => k _ h

theorem records (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    ProbeReadings.RootData (Position P H) H ProbeOrigin.edge crosses where
  fields := fun d => ⟨Cut P d,inferInstance,inferInstance,inferInstance,⟨chart P d⟩⟩
  prescribed := by
    intro p l h
    obtain ⟨_,_,k⟩ := Span.clearOne l h
    exact existsCrossing k

theorem rules (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    Rules (Position P H) H := ProbeOrigin.rules (symbols P) (presentation P) (records P)

theorem intersections (c : Compatible p q) : ∃ j, Result p q j :=
  ProbeOrigin.joins (symbols P) (presentation P) (records P) c

theorem cones (P : Type 1) [Data P H] [Original P H] [Plan P H] :
    Cones (Position P H) H := by
  letI := rules (H := H) P
  exact fromProbe
end Position
end
end LiftedIntervals

#print axioms LiftedIntervals.Position.intersections
#print axioms LiftedIntervals.Position.cones
