import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Rounds
import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Initial

/-! Persistence by well-founded induction, and the final diagram
requirements that follow from the two scheduling rules. -/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section


variable {I : Type 1} [Index I] {i j k : I}
namespace Tower
variable (D : Tower I)

open DiagramForcing (Holes Builds)
open DiagramForcing.Final (Rich overBase)

theorem chain (a : i ≤ j) (b : j ≤ k) :
    D.next (trans a b) = (D.next a).onward (D.next b) :=
  Pass.ext (fun x => (D.chainLow a b x).symm) (fun x => (D.chainHigh a b x).symm)

theorem stationary (i : I) : D.next (Order.rfl (a := i)) = Pass.identity (D.P i) :=
  Pass.ext (fun x => D.sameLow x) (fun x => D.sameHigh x)

def prior (i j : I) := i ≤ j ∧ i ≠ j

/-- A successor is reached by a map preserving records. At a limit, the
two sorts are separately covered by earlier images. -/
def Steps (D : Tower I) : Prop :=
  ∀ i j, prior i j →
    (∃ k, i ≤ k ∧ ∃ a : prior k j, (D.next a.1).Preserves) ∨
    ((∀ y : D.T j, ∃ (k : I) (_ : i ≤ k) (a : prior k j) (x : D.T k),
      y = (D.next a.1).low.run x) ∧
    (∀ y : D.P j, ∃ (k : I) (_ : i ≤ k) (a : prior k j) (x : D.P k),
      y = (D.next a.1).high.run x))

theorem continuous (wf : WellFounded (prior (I := I))) (s : D.Steps) : D.Continuous := by
  intro i j h
  induction j using wf.induction with
  | h j ih =>
    by_cases e : i = j
    · subst j
      rw [D.stationary]
      exact fun k => k
    rcases s _ _ ⟨h,e⟩ with ⟨k,l,t,v⟩ | ⟨u,v⟩
    · rw [D.chain l t.1]
      exact Pass.Preserves.comp (ih k t l) v
    apply Pass.glue
    · intro y
      obtain ⟨k,l,t,x,r⟩ := u y
      exact ⟨D.T k,D.P k,inferInstance,inferInstance,inferInstance,inferInstance,
        D.next l,D.next t.1,x,ih k t l,D.chain l t.1,r⟩
    intro y
    obtain ⟨k,l,t,x,r⟩ := v y
    exact ⟨D.T k,D.P k,inferInstance,inferInstance,inferInstance,inferInstance,
      D.next l,D.next t.1,x,ih k t l,D.chain l t.1,r⟩


theorem holesFrom {P T K : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
    {E : P} (b : endpt E ≠ 1) (f : K → P)
    (t : ∀ i, System.source (f i) = 1 ∧ f i * E = E)
    (s : ∀ i j, i ≠ j → Join (f i) (f j) E) : Nonempty (Holes E K) := by
  have k (i) : fits (f i) E := by
    rw [System.fitsIff]
    change System.source _ ≤ _
    rw [(t i).1]
    exact initial _
  have r (i) : endpt (f i) * endpt E = endpt E :=
    (System.mulEnd (k i)).symm.trans (congrArg endpt (t i).2)
  have m (i) : ¬ endpt E ≤ endpt (f i) := by
    intro p
    obtain ⟨x,z⟩ := Monoid.leIff.mp p
    have g := r i
    rw [z,Monoid.assoc] at g
    have l : x * endpt E = 1 := Monoid.cancel (g.trans (Monoid.mulOne _).symm)
    exact b (smaller (trans (leOfEq l) (initial _)))
  refine ⟨Holes.ofParents b (fun i => endpt (f i)) ?_ m⟩
  intro i j e
  apply Classical.byContradiction
  intro h
  obtain ⟨u,q,w⟩ := System.joins ⟨_,(s i j h).left,(s i j h).right⟩
  exact m i (trans (leOfEq (congrArg endpt ((s i j h).unique q))) (w.least Order.rfl (leOfEq e.symm)))

theorem holes {P T K : Type 1} [Monoid T] [Order P] [Mul P] [System P T]
    {E : P} (a : root E = endpt E) (b : endpt E ≠ 1) (h : Rich E K) :
    Nonempty (Holes E K) := by
  obtain ⟨f,t,s⟩ := overBase h a b a b
  exact holesFrom b f t s

structure Plan (D : Tower I) (K : Type 1) (E : D.A) : Prop where
  founded : WellFounded (prior (I := I))
  uncountable : Long I
  steps : D.Steps
  full : root E = endpt E
  proper : endpt E ≠ 1
  pairs : D.Meets DiagramForcing.Two
  triples : D.Meets (Option DiagramForcing.Two)
  copies : ∀ i, ∀ B : Request (D.P i) (D.T i), D.put i B.ret = E →
    Nonempty (D.Scheduled K B)

theorem final {K : Type 1} {E : D.A} (p : D.Plan K E) :
    Builds D.A D.H DiagramForcing.Two ∧ Builds D.A D.H (Option DiagramForcing.Two) ∧ Rich E K ∧ Nonempty (Holes E K) := by
  have h := rich (D.continuous p.founded p.steps) p.uncountable p.copies
  obtain ⟨a,b⟩ := D.both p.pairs p.triples
  exact ⟨a,b,h,holes p.full p.proper h⟩

end Tower
end
end DiagramStage

#print axioms DiagramStage.Tower.continuous
#print axioms DiagramStage.Tower.holes
#print axioms DiagramStage.Tower.final
