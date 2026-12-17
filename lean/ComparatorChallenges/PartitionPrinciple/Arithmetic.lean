import Std

/-! Cardinal arithmetic in the ambient type theory for the three conditional
targets. Size M A means that A injects into M. The cut AboveSize B ends
just before the first initial segment that does not inject into B. -/
namespace DiagramStage.Construction
noncomputable section
universe u v
variable {A : Type u}

def Size (M : Type u) (A : Type v) := ∃ f : A → M, Function.Injective f

namespace Zermelo

def step (s : A → Prop) (a : A) : Prop :=
  s a ∨ ∃ h : ∃ x, ¬s x, Classical.choose h = a

inductive Stage : (A → Prop) → Prop
  | empty : Stage (fun _ => False)
  | next {s} : Stage s → Stage (step s)
  | union (f : (A → Prop) → Prop) : (∀ t, f t → Stage t) →
      Stage (fun a => ∃ t, f t ∧ t a)

def earlier (a b : A) := ∃ t, Stage t ∧ t a ∧ ¬t b

end Zermelo

abbrev Prior (r : A → A → Prop) (a : A) := {x // r x a}

structure AboveSize (B : Type v) where
  key : B → Prop
  bound : Size B (Prior Zermelo.earlier key)

abbrev GroundOmega := ULift.{1} Nat
abbrev GroundOmegaOne := AboveSize GroundOmega
abbrev GroundOmegaTwo := AboveSize GroundOmegaOne

class GroundCH : Prop where
  reals : Size GroundOmegaOne (GroundOmega → Prop)

def GroundCH.next := Size GroundOmegaTwo (GroundOmegaOne → Prop)

end
end DiagramStage.Construction
