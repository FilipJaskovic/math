import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.CardinalParameters

/-! The closure argument uses the first uncountable ordinal for countable
conditions. Only the separate large-alphabet construction needs the longer
chain through RowLength. -/
namespace DiagramStage.Construction
noncomputable section

abbrev GroundOmega := ULift.{1} Nat
abbrev GroundOmegaOne := AboveSize GroundOmega
abbrev GroundOmegaTwo := AboveSize GroundOmegaOne
abbrev GroundOmegaThree := AboveSize GroundOmegaTwo

theorem omegaPairing : Pairing GroundOmega where
  numbers := ⟨ULift.up, fun _ _ e => congrArg ULift.down e⟩
  pairs := by
    obtain ⟨f,h⟩ := natSquare
    refine ⟨fun t => ⟨f (t.1.down,t.2.down)⟩,?_⟩
    rintro ⟨⟨a⟩,⟨b⟩⟩ ⟨⟨c⟩,⟨d⟩⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (h (congrArg ULift.down e))
    rfl

theorem omegaSmall : Size Nat GroundOmega :=
  ⟨ULift.down,by rintro ⟨x⟩ ⟨y⟩ rfl; rfl⟩

theorem omegaOneSmall : Tiny GroundOmegaOne :=
  AboveSize.tiny ⟨Nat,omegaSmall⟩

theorem omegaOneLarge : DiagramForcing.Ample GroundOmegaOne GroundOmegaOne :=
  fun s f t => AboveSize.tooLarge GroundOmega
    (omegaPairing.numbers.under ((s omegaOneSmall).under ⟨f,t⟩))

/-- A regular length for closing small collections, with a size bound and
a bounding theorem for precisely the domains admitted in conditions. -/
structure Rounds (M : Type 1) where
  A : Type 1
  lt : A → A → Prop
  wf : WellFounded lt
  start : A
  size : Size M A
  bound : ∀ {X : Type 1}, ShortDomain M X → ∀ f : X → A, ∃ a, ∀ i, lt (f i) a

def rounds (M : Type 1) [Capacity M] : Rounds M := by
  classical
  by_cases n : Tiny M
  · have h : ¬Size GroundOmega M := by
      intro u
      exact noPower Nat ((omegaSmall.under u).under Size.prop.seq)
    exact ⟨GroundOmegaOne, AboveSize.prior, AboveSize.wfPrior,
      AboveSize.start GroundOmega, AboveSize.fits h,
      fun s => AboveSize.boundedBy omegaPairing (omegaPairing.numbers.under (s.count n))⟩
  exact ⟨RowLength, RowLength.prior, RowLength.wfPrior, RowLength.start,
    Size.rows n, fun s => RowLength.bounded s.small⟩

end
end DiagramStage.Construction

#print axioms DiagramStage.Construction.rounds
