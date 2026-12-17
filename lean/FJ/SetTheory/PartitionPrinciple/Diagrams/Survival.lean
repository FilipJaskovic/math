import FJ.SetTheory.PartitionPrinciple.Diagrams.Origin

/-!
Two uses of the omission theorem. At the insertion step, reduce to
old prefixes of the initial open letter and check these by the stage
test. In a subsequent extension, descend to an old common multiple
without assuming that the visible root is old.
-/
namespace ProbeSurvival
open LiftedProbe ProbeTests ProbeReadings ProbeOrigin Data
open Order (trans)
open HorizontalProbe
open OldStages (OldSystem divAt)
open Algebra

local instance mode (H : Type 1) [Monoid H] [Step H] : Horizontal H :=
  ProbeOrigin.mode H

variable {H P O : Type 1} [Monoid H] [Step H] [Data P H] [Data O H]

/-- The embedding of the old square of endpoints and activation roots.
All positions with old root and old word are old positions. -/
structure Copy (A : Presentation O P H) where
  j : O → P
  root : ∀ q, act (j q) = act q
  name : ∀ q, A.rep q (j q)
  order : ∀ {p q}, (j p ≤ j q ↔ p ≤ q)
  back : ∀ {v : P}, Step.prior (act v) → size v = 0 → ∃ q, j q = v

def Early (a m k : P) (path : Nat → P) : Prop :=
  ∀ {g w d}, g ≤ a → Step.prior (act g) → size g = 0 →
    Restricts m w d → g ≤ w → d ≤ act k → d ≠ act k → ∃ i, g ≤ path i

def Misses (a m k : P) (path : Nat → P) : Prop :=
  ∀ f, f ≤ a → (∀ i, ¬ f ≤ path i) → ∃ j, Result f m j ∧ act j = act k

structure Inputs (a m k : P) (path : Nat → P) : Prop where
  trace : Trace (hor a) (hor m) (act k) (fun n => act (path n))
  full : act a = hor a
  marker : act m = hor m
  before : ∀ n, act (path n) ≤ hor m
  inside : ∀ n, path n ≤ a
  ranks : ∀ n, Step.prior (act (path n))
  anchor : size a = 0
  left : a ≤ k
  right : m ≤ k

variable [Algebra P H] {a m k : P} {path : Nat → P}
variable (letters : ProbeOrigin.Symbols P H)

omit [Algebra P H] in
theorem Inputs.earlyBound (c : Inputs a m k path)
    {v d : H} (h : v ≤ act a) (h' : v ≤ d) (md : act m ≤ d) (dk : d ≤ act k)
    (n : d ≠ act k) : v ≤ act m := by
  obtain ⟨i,hi⟩ := c.trace.early (trans h (leOfEq c.full)) h'
    (trans (leOfEq c.marker.symm) md) (fun e => n (Order.antisymm dk e))
  exact trans hi (trans (c.before i) (leOfEq c.marker.symm))

include letters in
/-- Before the stop all old divisors involved in the computation
are already available at the inserted letter itself. -/
theorem testAtInsertion (c : Inputs a m k path) (lm : letter m)
    (stop : edge (hor m) = act k)
    (test : ∀ {g}, Step.prior (act g) → size g = 0 → g ≤ m → ∃ i, g ≤ path i) :
    Early a m k path := by
  intro g w d ga og sg mw gw dk n
  have md := trans (active mw.below) (leOfEq mw.root)
  have v := c.earlyBound (active ga) (trans (active gw) (leOfEq mw.root)) md dk n
  obtain ⟨g',gg⟩ := restrictTo v
  have gm : hor g' ≤ hor m := by
    rw [gg.same,←c.marker]
    exact trans (Algebra.range g) v
  have z : size g' = 0 := Nat.eq_zero_of_le_zero (sg ▸ gg.bound)
  have u : ¬edge (hor m) ≤ d := fun h => n (Order.antisymm dk (stop ▸ h))
  have w' : g' ≤ w := takeRest gg gw (trans md (leOfEq mw.root.symm))
  exact test og sg (trans gg.below
    (letters.before ⟨Or.inl ⟨z,gm⟩,lm⟩ gg.root mw u w'))

variable [OldSystem O H] {A : Presentation O P H} (C : Copy A)
variable {α marker stop : O} {chain : Nat → O}

include C in
omit [OldSystem O H] in
theorem testAtLaterStep
    (earlier : ∀ {g v : O}, g ≤ α → g ≤ v → marker ≤ v → act v ≤ act stop →
      act v ≠ act stop → ∃ i, g ≤ chain i) :
    Early (C.j α) (C.j marker) (C.j stop) (fun n => C.j (chain n)) := by
  intro f w d fa of' sf mw fw dk n
  obtain ⟨g,rfl⟩ := C.back of' sf
  have rw' : A.rep marker w := by
    have le := trans (active mw.below) (leOfEq mw.root)
    have md : act marker ≤ d := trans (leOfEq (C.root marker).symm) le
    obtain ⟨y,py,dy⟩ := A.extend md
    have yy := (A.orderTest (C.name marker) py).mpr
      ⟨trans le (leOfEq dy.symm), OldStages.divRefl (trans md (leOfEq dy.symm))⟩
    have horEq := (A.endpoint py).trans (A.endpoint (C.name marker)).symm
    have e := Order.antisymm
      (Algebra.vertical yy mw.below horEq (leOfEq (dy.trans mw.root.symm)))
      (Algebra.vertical mw.below yy mw.same (leOfEq (mw.root.trans dy.symm)))
    exact e ▸ py
  obtain ⟨v,gv,mv,_,vw⟩ := ((A.orderTest (C.name g) rw').mp fw).2
  have dv := trans vw (leOfEq mw.root)
  have vk := trans (trans dv dk) (leOfEq (C.root _))
  have nv : act v ≠ act stop := by
    intro e
    exact n (Order.antisymm dk (trans (leOfEq ((C.root _).trans e.symm)) dv))
  obtain ⟨i,gi⟩ := earlier (C.order.mp fa) gv mv vk nv
  exact ⟨i,C.order.mpr gi⟩

variable {crossing : P → P → Prop} (R : RootData P H edge crossing)

open LiftedLetters (Base Geometry Entry Symbol ofEntry)
open scoped LiftedLetters

/-- Description of the initial marker only. At root act m it is the
class of the distinguished open entry. Its updated representatives
are old arrows of the given path. -/
structure OpenView (C : Copy A) (crossing : P → P → Prop) (m : P) (chain : Nat → O)
    (X : Type 1) [Order X] [Base X] [Geometry X] where
  chart : Slice P (act m) crossing X
  endCut : X
  initial : Entry chart.start endCut
  markerRead : chart.read m = At.singleton (Symbol.fresh (ofEntry initial))
  names : OldStages.Reading O (act m) chart.start
  oldRead : ∀ o, C.j o ≤ m → ∃ (y : X) (f : Base.O chart.start y),
    chart.read (C.j o) = At.terminal f ∧ names.represents f o
  updates : ∀ (i : Geometry.Node endCut) (a : Geometry.follows initial.node i),
    ∃ n, names.represents (Base.mul initial.word (Geometry.next a)) (chain n)

variable {X : Type 1} [Order X] [Base X] [Geometry X]

include C in
theorem oldAtInsertion
    (view : OpenView C crossing m chain X)
    (mono : ∀ {i j}, i ≤ j → chain i ≤ chain j)
    (full : ∀ d, Step.prior d → d ≤ act m → ∃ i, d ≤ act (chain i))
    {g : P} (og : Step.prior (act g)) (sg : size g = 0) (gm : g ≤ m) :
    ∃ i, g ≤ C.j (chain i) := by
  obtain ⟨o,rfl⟩ := C.back og sg
  obtain ⟨y,f,e,n⟩ := view.oldRead o gm
  have w := (view.chart.test (active gm) rfl).mp gm
  rw [view.markerRead,e] at w
  have h : ProbeWords.DivLetter (x := view.chart.start) (y := y) (z := view.endCut)
      f (Symbol.fresh (ofEntry view.initial)) := by
    apply (ProbeWords.DivWord.more_iff
      (w := ProbeWords.Word.last (x := view.endCut) (y := view.endCut) (Base.idO _))).mp
    exact w
  obtain ⟨i,k⟩ := OldStages.insertion chain mono full view.names f view.initial n view.updates h
  exact ⟨i,C.order.mpr k⟩

include letters R C
theorem insertion
    (c : Inputs a m k (fun n => C.j (chain n))) (lm : letter m)
    (stop : edge (hor m) = act k)
    (view : OpenView C crossing m chain X)
    (mono : ∀ {i j}, i ≤ j → chain i ≤ chain j)
    (full : ∀ d, Step.prior d → d ≤ act m → ∃ i, d ≤ act (chain i)) :
    Misses a m k (fun n => C.j (chain n)) := by
  have h : Early a m k (fun n => C.j (chain n)) :=
    testAtInsertion letters c lm stop (oldAtInsertion C view mono full)
  intro f fa n
  exact omitted letters A R c.trace c.full c.marker c.before c.inside c.ranks c.anchor
    (Or.inr lm) h c.left c.right fa n

theorem persistence
    (c : Inputs (C.j α) (C.j marker) (C.j stop) (fun n => C.j (chain n)))
    (earlier : ∀ f, f ≤ α → (∀ i, ¬ f ≤ chain i) →
      ∃ j, Join f marker j ∧ act j = act stop) :
    Misses (C.j α) (C.j marker) (C.j stop) (fun n => C.j (chain n)) := by
  have h : Early (C.j α) (C.j marker) (C.j stop) (fun n => C.j (chain n)) := by
    apply testAtLaterStep
    intro g v ga gv mv vk notEnd
    apply Classical.byContradiction
    intro n
    obtain ⟨j,w,e⟩ := earlier _ ga (fun i gi => n ⟨i,gi⟩)
    exact notEnd (Order.antisymm vk
      (trans (leOfEq e.symm) (DiagramAlignments.Cones.active (w.least gv mv))))
  intro f fa n
  exact omitted letters A R c.trace c.full c.marker c.before c.inside c.ranks c.anchor
    (Or.inl (A.zero (C.name marker))) h c.left c.right fa n

end ProbeSurvival

#print axioms ProbeSurvival.testAtInsertion
#print axioms ProbeSurvival.testAtLaterStep
#print axioms ProbeSurvival.insertion
#print axioms ProbeSurvival.persistence
