import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.ShortAssignment

/-! A pattern at a fixed cut uses only a small set of bits. Passing to
eventual equality can only decrease the number of codes. -/

namespace DiagramForcing
open LiftedProbe (Order)
open DiagramSelection LocalClasses
open DiagramStage.Construction CountableGround.Closure
noncomputable section
variable {M I κ A X : Type 1}

structure CutSize (M κ : Type 1) [Cuts κ] : Prop where
  length : Size M κ
  initial : ∀ b : κ, Size M ({i // i ≤ b} → Bool)

namespace CutSize
open Query (Short)
open Assemble (WellOrdered)
open PatternQuery

variable {G : Type 1} [Group G] [Action G I] [Cuts κ] [Capacity M]
  {T : Template G I} {f : I → I}

theorem patterns (h : CutSize M κ) : Size M (Pattern κ) :=
  h.length.pair (fun i => ((h.initial i).seq.quotient _).seq)

theorem givesShort (e : CutSize M κ) {b : κ} {g : G} {v : Pattern κ} :
    Short M (gives T f b g v) := by
  refine .any (e.initial b).seq.seq (fun _ => .both ?_ .fact)
  exact .everyNat (fun _ => .everyNat (fun _ =>
    .all (e.length.sub _) (fun _ => .atom)))

theorem selectorShort (e : CutSize M κ) (w : Size M G)
    {co : WellOrdered κ} {po : WellOrdered (Pattern κ)} {go : WellOrdered G}
    {g : G} : Short M (selector T f co po go g) := by
  refine .any e.length (fun _ => .both (.first e.length (fun _ => ?_))
    (.any e.patterns (fun _ => .both (.first e.patterns (fun _ => ?_))
      (.first w (fun _ => e.givesShort)))))
  · exact .all w (fun _ => .all w (fun _ => .all e.patterns (fun _ =>
      (e.givesShort.both e.givesShort).neg.either .fact)))
  exact .any w (fun _ => e.givesShort)
end CutSize
end
end DiagramForcing
#print axioms DiagramForcing.CutSize.selectorShort
