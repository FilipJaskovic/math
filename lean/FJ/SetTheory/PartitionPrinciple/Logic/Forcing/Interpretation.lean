import FJ.SetTheory.PartitionPrinciple.Logic.Forcing.Proofs

/-! The forcing interpretation. A proof over the chosen axioms yields a
witnessing marked extension below any specified binary and diagram data. -/

namespace ChoiceProofs.Logic.Forcing
open CountableGround Event DiagramStage.Construction DiagramForcing LocalClasses
open SymmetricTree Tree Name Shelf
open LiftedProbe (Order)
noncomputable section
variable [ArraySize] {D I P C : Type 1} [Order D] [Order P]

open ProductName DiagramSelection
variable {G : Type 1} [Group G] [Action G I] [Action G D] [OrderedAction G D]
  {J : Ground D I G} {full : D → Prop}
  (w : J.Wide ArraySize.K full) (S : Shelf (Guard D I)) {T : Theory}

/-- The two inputs can be established independently of any derivation. -/
structure Interprets (T : Theory) : Prop where
  enumeration : Enumerated (markedStage w) S
  axioms : ∀ s, T s → Valid (markedStage w) S s

namespace Interprets
variable {w S} (a : Interprets w S T)
include a

theorem proof {s : Sentence} (d : Proves T s) : Valid (markedStage w) S s :=
  valid w S (derivation _ _ a.enumeration a.axioms d)

theorem below {s : Sentence} (d : Proves T s) (c : Guard D I) :
    ∃ q : Mark J, c ≤ mark q ∧ Says (markedStage w) S s q := by
  obtain ⟨p,u⟩ := mark_dense w c
  obtain ⟨q,l,h⟩ := a.proof d p
  exact ⟨q,Order.trans u (mark_le.mpr l),h⟩

theorem sound (c : Guard D I) : Consistent T := by
  obtain ⟨p,_⟩ := mark_dense w c
  exact consistent _ _ ⟨p⟩ (fun _ => a.proof)

end Interprets
/-- A single collection of tests can realize the entire theory. -/
theorem establish (h : Possible (fun e : State D I => Closure.Bound Nat (Subtype e.act) →
    ∃ d : Listing ((markedStage w).Model S e), models d.rel T)) :
    Interprets w S T := by
  constructor
  · apply h.map
    intro e f b
    obtain ⟨d,_⟩ := f b
    exact ⟨d⟩
  intro s r
  apply valid w S
  apply h.map
  intro e f b
  obtain ⟨d,t⟩ := f b
  exact (listing _ _ d _).mp (t s r)

end
end ChoiceProofs.Logic.Forcing
