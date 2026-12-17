import FJ.SetTheory.PartitionPrinciple.Diagrams.Tests
import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Letters

/-!
Comparison at one root via actual arrows of the word category.
A reading of a position includes its endpoint. The word is the
restriction to the indicated root, so it can be shorter than the
original word. Only restrictions of single symbols need be specified.
-/
namespace ProbeReadings
open LiftedProbe ProbeTests ProbeWords Word
open Alphabet (Old Letter unit gate)
open Order (trans)

abbrev At {X : Type 1} [Alphabet X] (x : X) := Σ y, Word x y

namespace At
variable {X : Type 1} [Alphabet X] {x y z : X}
variable {u v w a : At x}

def terminal (f : Old x y) : At x := ⟨_,last f⟩
def singleton (p : Letter x y) : At x := ⟨_,more p (last (unit y))⟩

def IsOld (u : At x) : Prop := ∃ (y : X) (f : Old x y), u = terminal f
def IsLetter (u : At x) : Prop := ∃ (y : X) (p : Letter x y), u = singleton p
def IsStep (u : At x) : Prop := IsOld u ∨ IsLetter u
def Match (u v : At x) : Prop :=
  ∃ (y z : X) (p : Letter x y) (b : Old y z) (c : Old x z),
    gate p b c ∧ u = singleton p ∧ v = terminal c

variable [Laws X]

def Div (u v : At x) : Prop := ∃ t, v.2 = run u.2 t

omit [Laws X] in
theorem termDiv (f : Old x y) : Div (terminal f) v ↔ DivWord f v.2 := Iff.rfl

theorem singleDiv (p : Letter x y) :
    Div (singleton p) v ↔ ∃ t, v.2 = put p t := by
  change (∃ t, v.2 = put p (pre (unit _) t)) ↔ _
  simp only [preUnit]

theorem reflSingle (p : Letter x y) : Div (singleton p) (singleton p) :=
  (singleDiv p).mpr ⟨last (unit _),(putUnit p).symm⟩

variable [Order X] [LetterRules X]

theorem inside (hu : IsOld u) (hv : IsOld v) (p : Div u w) (q : Div v w) :
    ∃ a, IsOld a ∧ Div u a ∧ Div v a ∧ Div a w := by
  obtain ⟨_,f,rfl⟩ := hu
  obtain ⟨_,g,rfl⟩ := hv
  obtain ⟨_,a,fa,ga,ha⟩ := commonOld ((termDiv _).mp p) ((termDiv _).mp q)
  exact ⟨terminal a,⟨_,a,rfl⟩,(termDiv _).mpr (DivWord.last_iff.mpr fa),
    (termDiv _).mpr (DivWord.last_iff.mpr ga),(termDiv _).mpr ha⟩

theorem sameSingle (m : Letter x y) (n : Letter x z) (h : y = z)
    (a : Div (singleton m) w) (b : Div (singleton n) w) :
    Div (singleton m) (singleton n) := by
  subst z
  obtain ⟨_,e⟩ := (singleDiv _).mp a
  obtain ⟨_,e'⟩ := (singleDiv _).mp b
  rw [parallelLetter (e.symm.trans e')]
  exact reflSingle _

theorem rigid (k : (IsOld u ∧ u.1 ≤ v.1) ∨ (IsLetter u ∧ u.1 = v.1))
    (hv : IsLetter v) (p : Div u w) (q : Div v w) : Div u v := by
  obtain ⟨_,g,rfl⟩ := hv
  obtain ⟨t,e⟩ := (singleDiv _).mp q
  rcases k with ⟨⟨_,f,rfl⟩,h⟩ | ⟨⟨_,f,rfl⟩,h⟩
  · have a := (termDiv _).mp p
    rw [e] at a
    exact (termDiv _).mpr (DivWord.more_iff.mpr (oldVsLetter h a))
  · exact sameSingle f g h p q

theorem force (k : Match u a) (hv : IsStep v)
    (n : ¬ v.1 ≤ u.1) (p : Div u w) (q : Div v w) : Div a w := by
  obtain ⟨_,_,f,b,c,g,rfl,rfl⟩ := k
  obtain ⟨t,e⟩ := (singleDiv _).mp p
  have red : Red f t (put f t) := by
    rcases hv with ⟨_,m,rfl⟩ | ⟨_,m,rfl⟩
    · have h := (termDiv _).mp q
      rw [e] at h
      exact forcedByOld n h
    obtain ⟨_,h⟩ := (singleDiv _).mp q
    exact forcedByLetter n (e.symm.trans h)
  obtain ⟨s,_,d⟩ := exitAt g red
  exact (termDiv _).mpr ⟨s,e.trans d⟩

end At

/-- The prefix test can use arbitrary suffix words. A suffix producing
a normal output is normal by cancellation and associativity. -/
theorem suffixNormal {X : Type 1} [Alphabet X] [Laws X] {x y z : X}
    (w : Word x y) (t : Word y z) (h : Normal (run w t)) : Normal t := by
  unfold Normal at h ⊢
  rw [runAssoc] at h
  exact runInj _ h

open Data Algebra

variable {P H : Type 1} [Horizontal H] [Data P H]
variable {edge : H → H} {crossing : P → P → Prop} {d : H}

/-- These are the interpretation data at a single root. The final
clause reads the prescribed step together with its old coefficient.
No assertion about any common continuation is included. -/
structure Slice (P : Type 1) [Data P H] (d : H) (crossing : P → P → Prop)
    (X : Type 1) [Order X] [Alphabet X] [Laws X] where
  start : X
  read : P → At start
  compare : ∀ {p q}, act p ≤ d → act q ≤ d →
    (hor p ≤ hor q ↔ (read p).1 ≤ (read q).1)
  vertical : ∀ {p q}, Restricts p q d → read p = read q
  test : ∀ {p r}, act p ≤ d → act r = d → (p ≤ r ↔ At.Div (read p) (read r))
  zero : ∀ {p}, act p ≤ d → size p = 0 → At.IsOld (read p)
  one : ∀ {p}, act p ≤ d → letter p → At.IsLetter (read p)
  allOld : ∀ {w}, At.IsOld w → ∃ v, act v = d ∧ size v = 0 ∧ read v = w
  cross : ∀ {p b}, act p ≤ d → crossing p b → At.Match (read p) (read (p*b))

namespace Slice
variable {X : Type 1} [Order X] [Alphabet X] [Laws X] [LetterRules X]
    (a : Slice P d crossing X) {f g r t p q q' b : P}

include a
theorem oldInside (sf : size f = 0) (sg : size g = 0) (fr : f ≤ r) (gr : g ≤ r)
    (fd : act f ≤ d) (gd : act g ≤ d) (rd : act r = d) :
    ∃ u, size u = 0 ∧ f ≤ u ∧ g ≤ u ∧ u ≤ r := by
  obtain ⟨w,ow,fw,gw,wr⟩ := At.inside (a.zero fd sf) (a.zero gd sg)
    ((a.test fd rd).mp fr) ((a.test gd rd).mp gr)
  obtain ⟨v,dv,sv,e⟩ := a.allOld ow
  subst w
  exact ⟨v,sv,(a.test fd dv).mpr fw,(a.test gd dv).mpr gw,
    (a.test (leOfEq dv) rd).mpr wr⟩

theorem rigid (s : Simple p q) (pr : p ≤ r) (qr : q ≤ r)
    (pp : act p ≤ d) (qq : act q ≤ d) (rd : act r = d)
    (qr' : Restricts q q' d) : p ≤ q' := by
  apply (a.test pp qr'.root).mpr
  rw [← a.vertical qr']
  apply At.rigid _ (a.one qq s.2) ((a.test pp rd).mp pr) ((a.test qq rd).mp qr)
  rcases s.1 with ⟨sp,h⟩ | ⟨lp,e⟩
  · exact Or.inl ⟨a.zero pp sp,(a.compare pp qq).mp h⟩
  exact Or.inr ⟨a.one pp lp,Order.antisymm
    ((a.compare pp qq).mp (leOfEq e)) ((a.compare qq pp).mp (leOfEq e.symm))⟩

variable [Algebra P H]
theorem force (k : crossing p b) (ep : act (p*b) = act p)
    (front : Front g t) (n : ¬hor t ≤ hor p)
    (pr : p ≤ r) (gr : g ≤ r) (rd : act r = d) : p*b ≤ r := by
  have pd := trans (active pr) (leOfEq rd)
  have tr : t ≤ r := by
    rcases front with ⟨_,rfl⟩ | ⟨_,z⟩
    · exact gr
    exact trans z.le gr
  have td := trans (active tr) (leOfEq rd)
  apply (a.test (trans (leOfEq ep) pd) rd).mpr
  refine At.force (a.cross pd k) ?_ (fun h => n ((a.compare td pd).mpr h))
    ((a.test pd rd).mp pr) ((a.test td rd).mp tr)
  rcases front with ⟨st,rfl⟩ | ⟨_,z⟩
  · exact Or.inl (a.zero td st)
  exact Or.inr (a.one td z.kind)

end Slice

open LiftedLetters (Base Geometry)
open scoped LiftedLetters

/-- The local alphabet consists of the open classes and the closed
symbols of Letters.lean. The remaining condition on the horizontal
endpoint of a crossing is a property of the horizontal monoid alone. -/
structure RootData (P H : Type 1) [Horizontal H] [Data P H]
    (edge : H → H) (crossing : P → P → Prop) : Prop where
  fields : ∀ d : H, ∃ (X : Type 1) (_ : Order X) (_ : Base X) (_ : Geometry X),
    Nonempty (Slice P d crossing X)
  prescribed : ∀ {p : P}, letter p → edge (hor p) ≤ act p →
    ∃ b : P, crossing p b ∧ Fits p b ∧ act (p*b) = act p ∧ size b = 0 ∧
      size (p*b) = 0 ∧ hor (p*b) = edge (hor p)

structure Readings (P H : Type 1) [Horizontal H] [Data P H]
    (edge : H → H) (crossing : P → P → Prop)
    extends RootData P H edge crossing where
  horizontal : ∀ {p g t : P} {x : H}, letter p → Front g t → ¬hor t ≤ hor p →
    hor p ≤ x → hor g ≤ x → edge (hor p) ≤ x

variable [Algebra P H] (A : Readings P H edge crossing)
include A
theorem tests : Tests P H edge where
  oldInside := by
    intro f g r sf sg fr gr
    obtain ⟨X,ord,base,geo,⟨a⟩⟩ := A.fields (act r)
    exact a.oldInside sf sg fr gr (active fr) (active gr) rfl
  rigid := by
    intro p q r q' s pr qr qr'
    obtain ⟨X,ord,base,geo,⟨a⟩⟩ := A.fields (act r)
    exact a.rigid s pr qr (active pr) (active qr) rfl qr'
  shut := by
    intro p lp h
    obtain ⟨b,k,u,v,s,t,e⟩ := A.prescribed lp h
    refine ⟨b,u,v,s,t,?_,?_⟩
    · intro g t r ft n pr gr
      obtain ⟨X,ord,base,geo,⟨a⟩⟩ := A.fields (act r)
      exact a.force k v ft n pr gr rfl
    · intro g t x ft n px gx
      rw [e]
      exact A.horizontal lp ft n px gx

variable [Facts P H edge]

theorem intersection {p q : P} (c : Compatible p q) : ∃ j, Result p q j :=
  ProbeTests.intersection (tests A) c

theorem persistence {a m k f : P} {path : Nat → P}
    (pf : Profile a m path (act k)) (ak : a ≤ k) (mk : m ≤ k)
    (fa : f ≤ a) (outside : ∀ i, ¬f ≤ path i) :
    ∃ j, Result f m j ∧ act j = act k := by
  letI := rules (tests A)
  exact exactProfile pf ak mk fa outside

end ProbeReadings

#print axioms ProbeReadings.tests
#print axioms ProbeReadings.intersection
#print axioms ProbeReadings.persistence
