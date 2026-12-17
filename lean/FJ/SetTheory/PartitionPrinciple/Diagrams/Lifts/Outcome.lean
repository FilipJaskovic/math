import FJ.SetTheory.PartitionPrinciple.Diagrams.Lifts.OpenCopy

/-!
The copy test in each case. The open version uses the trace on active
roots. The closed version uses the trace on horizontal endpoints and
the fact that one of the rows has already reached the final root.
-/
namespace LiftedIntervals
open LiftedProbe DiagramAlignments Data HorizontalProbe
open Order (trans)

attribute [local instance] mode
section Result
variable {D H : Type 1} [Horizontal H] [Data D H]

/-- The property to carry to later stages. No word lengths or references
to the alphabet occur in this statement. -/
structure Recorded (α m k : D) (path : Nat → D) : Prop where
  above : α ≤ k
  marker : m ≤ k
  inside : ∀ i, path i ≤ m
  exactAt : ∀ f, f ≤ α → (∀ i, ¬ f ≤ path i) →
    ∃ j, Join f m j ∧ act j = act k

structure HorizontalRecord (α m k : D) (path : Nat → D) : Prop extends Recorded α m k path where
  parents : ∀ f, f ≤ α → (∀ i, ¬ f ≤ path i) →
    ∃ j, Join f m j ∧ hor j = hor k

end Result

section Stable
variable {D H : Type 1} [Monoid H] [Step H] [Data D H] [Cones D H]
variable {α m k : D} {path : Nat → D}

theorem byEndpoints (u : ∀ i, path i ≤ α) (v : ∀ {i j}, i ≤ j → path i ≤ path j)
    (r : ∃ i, act (path i) = act α)
    {f : D} (fa : f ≤ α) {i : Nat} (l : hor f ≤ hor (path i)) :
    ∃ j, f ≤ path j := by
  obtain ⟨x,w⟩ := r
  let n := max i x
  have e := trans l (Cones.horiz (v (Nat.le_max_left i x)))
  obtain ⟨j,k,a⟩ := Cones.intersection ⟨α,fa,u n⟩
  have y : act j ≤ act (path n) :=
    trans (Cones.active (k.least fa (u n)))
      (trans (leOfEq w.symm) (Cones.active (v (Nat.le_max_right i x))))
  exact ⟨n,trans k.left (Cones.vertical k.right Order.rfl (a.lowerOfLe e) y)⟩

theorem horizontalRecord (range : ∀ p : D, hor p ≤ act p) (top : act k = hor k)
    (ak : α ≤ k) (mk : m ≤ k) (u : ∀ i, path i ≤ α)
    (v : ∀ {i j}, i ≤ j → path i ≤ path j) (w : ∀ i, path i ≤ m)
    (r : ∃ i, act (path i) = act α)
    (t : Trace (hor α) (hor m) (hor k) (fun i => hor (path i))) :
    HorizontalRecord α m k path := by
  have h : ∀ f, f ≤ α → (∀ i, ¬ f ≤ path i) →
      ∃ j, Join f m j ∧ hor j = hor k ∧ act j = act k := by
    intro f fa n
    obtain ⟨j,a,_⟩ := Cones.intersection ⟨k,trans fa ak,mk⟩
    have l := a.least (trans fa ak) mk
    have d : hor k ≤ hor j := by
      apply Classical.byContradiction
      intro z
      obtain ⟨i,s⟩ := t.early (Cones.horiz fa) (Cones.horiz a.left) (Cones.horiz a.right) z
      obtain ⟨i,g⟩ := byEndpoints u v r fa s
      exact n i g
    exact ⟨j,a,Order.antisymm (Cones.horiz l) d,Order.antisymm (Cones.active l)
      (trans (leOfEq top) (trans d (range _)))⟩
  refine ⟨⟨ak,mk,w,?_⟩,?_⟩
  · intro f fa n
    obtain ⟨j,c,_,l⟩ := h f fa n
    exact ⟨j,c,l⟩
  intro f fa n
  obtain ⟨j,c,l,_⟩ := h f fa n
  exact ⟨j,c,l⟩
end Stable


namespace Marker
open Plan Position ProbeSurvival
noncomputable section
variable {P H : Type 1} [Monoid H] [Step H] [Bands H] [Data P H] [Original P H] [Plan P H]
variable {α : P}

/-- Data shared by the two insertion tests. -/
structure Datum (α : P) : Prop where
  below : ∀ i, row i ≤ α
  full : act α = hor α
  top : α ≤ target
  later : ¬act (target : P) ≤ hor α

def samples (P : Type 1) [Data P H] [Original P H] [Plan P H] (n : Nat) :=
  old (row n : P)

theorem oldTop (q : P) : hor (old q) = hor q := oldHor q

theorem oldAct (q : P) : act (old q) = act q := rfl

theorem closedResult (a : Datum α)
    (r : ∃ i, act (row i : P) = act α)
    (s : ∀ d, Step.prior d → d ≤ mark P → ∃ i, d ≤ hor (row i : P)) :
    HorizontalRecord (old α) (closed P) (old (target : P)) (samples P) := by
  letI := cones (H := H) P
  refine horizontalRecord (fun p => p.bound) ?_ (oldOrder.mpr a.top) ?_
    (fun i => oldOrder.mpr (a.below i)) (fun k => oldOrder.mpr (mono k))
    (rowInside P) r ?_
  · exact (full (P := P)).trans (oldHor _).symm
  · rw [←product P]
    exact (multiply (fits P)).left
  · have t : hor (closed P) * Step.b = hor (old (target : P)) :=
      (stop (P := P)).trans (oldHor _).symm
    rw [←t]
    apply HorizontalProbe.insertion
    · exact fresh
    · rw [oldTop]; exact Original.oldStep _
    · rw [t,oldTop,oldTop,←full]
      exact a.later
    intro d u l
    obtain ⟨i,g⟩ := s d u l
    exact ⟨i,trans g (leOfEq (oldHor _).symm)⟩

theorem openResult (a : Datum α) (z : Start (H := H) P)
    (s : ∀ d, Step.prior d → d ≤ mark P → ∃ i, d ≤ act (row i : P)) :
    Recorded (old α) z.free (old (target : P)) (samples P) := by
  have l : old α ≤ old (target : P) := oldOrder.mpr a.top
  have h : z.free ≤ old (target : P) := by
    rw [←z.freeProduct]
    exact (multiply z.fitsFree).left
  have stopAt : ProbeOrigin.edge (hor z.free) = act (old (target : P)) := reached P
  have c : Inputs (old α) z.free (old (target : P)) (samples P) := by
    refine ⟨?_,a.full.trans (oldHor _).symm,rfl,ready z.active,
      fun i => oldOrder.mpr (a.below i),fun i => OldStages.OldSystem.original (row i : P),
      (oldRep _).empty,l,h⟩
    rw [←stopAt]
    apply HorizontalProbe.insertion
    · exact fresh
    · rw [oldTop]; exact Original.oldStep _
    · rw [oldTop]
      exact fun k => a.later (trans (leOfEq (reached P).symm) k)
    exact fun {d} => s d
  have m : Misses (old α) z.free (old (target : P)) (samples P) :=
    ProbeSurvival.insertion (symbols P) (copy P) (records P) c z.letters stopAt z.view mono s
  refine ⟨l,h,z.rowInside,?_⟩
  intro f fa n
  obtain ⟨j,k,g⟩ := m f fa n
  exact ⟨j,k.diagram,g⟩
end
end Marker
end LiftedIntervals

#print axioms LiftedIntervals.Marker.closedResult
#print axioms LiftedIntervals.Marker.openResult
