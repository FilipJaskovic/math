import FJ.SetTheory.PartitionPrinciple.Diagrams.Construction.Archive

/-!
Starting with an infinite initial ordinal of uncountable cofinality
which stores countable sequences, obtain one system satisfying all the
requirements on the diagrams, including both arities used by descent.
-/
namespace DiagramStage
open LiftedProbe HorizontalProbe HorizontalWords
open Order (trans)
open DiagramStage.System (endpt root fits)
noncomputable section

namespace Construction
open HorizontalSuffix
variable {I : Type 1} [Index I] [Capacity I] {i j k : I}

open DiagramForcing (Builds Holes Gauge)
open DiagramForcing.Final (Rich)

structure TwoSort (A : Stage I) : Prop where
  mergers : ∀ n, Builds A.P A.T (DiagramForcing.FiniteLabel n)
  two : Builds A.P A.T DiagramForcing.Two
  three : Builds A.P A.T (Option DiagramForcing.Two)
  rich : Rich A.E I

structure Complete (I : Type 1) [Index I] (spec : Stage I → Prop := TwoSort) where
  A : Stage I
  gauge : Gauge A.T
  history : History I A.T
  spare : Holes A.E I
  checks : spec A

abbrev Complete.two (D : Complete I) := D.checks.two
abbrev Complete.three (D : Complete I) := D.checks.three
abbrev Complete.rich (D : Complete I) := D.checks.rich

def system (o : Calendar I) : Complete I :=
  let r := construct o
  let h := r.supply
  ⟨r.result,Heights.Sound.gauge r.result.valid,r.history,Classical.choice h.2.2.2,⟨r.all,h.1,h.2.1,h.2.2.1⟩⟩

omit [Capacity I] in
theorem Complete.bound (D : Complete I) (n : Nat → D.A.T) :
    ∃ l : Nat → D.A.T, ∀ S : Nat → D.A.T → Prop, (∃ i x, S i x) →
    (∀ i x, S i x → ∃ j, x ≤ n j) →
    (∀ i x, S i x → ∀ N, ∃ k d, i ≤ k ∧ n i*d = n k ∧ S k (x*d) ∧ n N ≤ x*d) →
    ∃ i j, S i (l j) := D.history.ops.control D.history.rules n

theorem existsSystem (o : Calendar I) : Nonempty (Complete I) := ⟨system o⟩

end Construction
end
end DiagramStage

#print DiagramStage.Construction.existsSystem
#print axioms DiagramStage.Construction.existsSystem
#print axioms DiagramStage.Construction.Complete.bound
