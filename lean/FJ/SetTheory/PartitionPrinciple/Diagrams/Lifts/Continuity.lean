import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.Outcome

/-!
Conservativity and persistence through an arbitrary further probe.
The trace of the old path is tested only on old horizontal data.
The conclusion includes new divisors of an old arrow.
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
open ProbeSurvival (Inputs)

namespace Position
variable {a b u m k : P} {path : Nat → P}

theorem oldZero (a : P) : size (old a) = 0 := (oldRep a).empty
theorem oldAt (a : P) : Step.prior (old a).root := OldStages.OldSystem.original a

theorem preserve (c : Compatible (old a) (old b)) :
    ∃ j, Join a b j ∧ Join (old a) (old b) (old j) := by
  obtain ⟨v,h⟩ := intersections c
  have s : size v = 0 := Nat.eq_zero_of_le_zero (by
    have n := h.bound (Or.inl (oldZero a))
    rwa [oldZero,oldZero] at n)
  obtain ⟨j,rfl⟩ := oldStage (h.root (oldAt a) (oldAt b)) s
  exact ⟨j,⟨oldOrder.mp h.diagram.left,oldOrder.mp h.diagram.right,fun l r =>
    oldOrder.mp (h.diagram.least (oldOrder.mpr l) (oldOrder.mpr r))⟩,h.diagram⟩

theorem conserve (j : Join a b u) : Join (old a) (old b) (old u) := by
  obtain ⟨v,w,z⟩ := preserve ⟨old u,oldOrder.mpr j.left,oldOrder.mpr j.right⟩
  exact w.unique j ▸ z

/-- Horizontal test restricted to the previous monoid. -/
structure PriorTrace (h m z : H) (s : Nat → H) : Prop where
  apart : ¬m ≤ h
  early : ∀ {x r}, Step.prior x → Step.prior r → x ≤ h → x ≤ r → m ≤ r →
    ¬ z ≤ r → ∃ i, x ≤ s i

omit [Bands H] in
theorem PriorTrace.next {h m z : H} {s : Nat → H}
    (t : PriorTrace h m z s) (p : Step.prior h) (q : Step.prior m) :
    Trace h m z s := HorizontalProbe.persist p q t.apart t.early

theorem openAgain (r : Recorded a m k path)
    (t : PriorTrace (hor a) (hor m) (act k) (fun i => act (path i)))
    (ha : act a = hor a) (hm : act m = hor m) (u : ∀ i, path i ≤ a) :
    Recorded (old a) (old m) (old k) (fun i => old (path i)) := by
  have h : Inputs (old a) (old m) (old k) (fun i => old (path i)) := by
    refine ⟨?_,ha.trans (oldHor _).symm,hm.trans (oldHor _).symm,?_,
      fun i => oldOrder.mpr (u i),fun i => oldAt (path i),oldZero _,
      oldOrder.mpr r.above,oldOrder.mpr r.marker⟩
    · rw [Marker.oldTop,Marker.oldTop]
      exact t.next (Original.oldStep a) (Original.oldStep m)
    intro i
    rw [Marker.oldTop,Marker.oldAct,←hm]
    exact Cones.active (r.inside i)
  have c := ProbeSurvival.persistence (symbols P) (copy P) (records P)
    (α := a) (marker := m) (stop := k) (chain := path) h r.exactAt
  refine ⟨h.left,h.right,fun i => oldOrder.mpr (r.inside i),?_⟩
  intro f fa n
  obtain ⟨j,q,d⟩ := c f fa n
  exact ⟨j,q.diagram,d⟩

theorem closedAgain (r : HorizontalRecord a m k path)
    (t : PriorTrace (hor a) (hor m) (hor k) (fun i => hor (path i)))
    (hk : act k = hor k) (u : ∀ i, path i ≤ a) (v : ∀ {i j}, i ≤ j → path i ≤ path j)
    (w : ∃ i, act (path i) = act a) :
    HorizontalRecord (old a) (old m) (old k) (fun i => old (path i)) := by
  letI := cones (H := H) P
  refine horizontalRecord (fun q => q.bound) (hk.trans (oldHor _).symm)
    (oldOrder.mpr r.above) (oldOrder.mpr r.marker) (fun i => oldOrder.mpr (u i))
    (fun k => oldOrder.mpr (v k)) (fun i => oldOrder.mpr (r.inside i)) w ?_
  simp only [Marker.oldTop]
  exact t.next (Original.oldStep a) (Original.oldStep m)
end Position
end
end LiftedIntervals

#print axioms LiftedIntervals.Position.preserve
#print axioms LiftedIntervals.Position.openAgain
#print axioms LiftedIntervals.Position.closedAgain
