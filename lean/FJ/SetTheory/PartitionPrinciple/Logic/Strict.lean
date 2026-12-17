import FJ.SetTheory.PartitionPrinciple.Logic.Forcing.Interpretation
import FJ.SetTheory.PartitionPrinciple.Logic.Nonimplication
import FJ.SetTheory.PartitionPrinciple.Models.SumsWithoutChoice

/-! The other strict implication. A set of nonempty sets is the domain
of an internal function picking one member of each. -/
namespace ChoiceProofs.Logic
open Formula
variable {E : Relation}

def choice : Sentence :=
  .all ((Formula.all ((mem v0 v1).imp (.ex (mem v0 v1)))).imp
    (.ex (.ex ((functionGraph v1 v2 v0).and
      (.all (.all ((entry v3 v1 v0).imp (mem v0 v1))))))))

theorem choice_truth : trueIn E choice ↔ AC E := by
  simp only [holds, holds_imp, holds_all, first, extended, v0, v1, v2, v3, trueIn,
    choice, holds_functionGraph, holds_entry, AC]

def withSums (s : Sentence) := Axiom s ∨ s = uniqueSums
def withoutChoice (s : Sentence) := withSums s ∨ s = choice.neg

theorem strictTruth (z : ZF E) (f : FB E) (c : ¬AC E) : models E withoutChoice := by
  rintro s ((u|rfl)|rfl)
  · exact zf_truth.mpr z s u
  · exact fb_truth.mpr f
  exact fun h => c (choice_truth.mp h)

theorem strictModel : ∃ E : Relation, WellFounded E ∧ models E withoutChoice := by
  obtain ⟨E,w,z,_,_,f,c⟩ := ChoiceProofs.strict
  exact ⟨E,w,strictTruth z f c⟩

open DiagramStage.Construction CountableGround Event DiagramForcing
open DiagramSelection ProductName
attribute [local instance] ArraySize.wide

theorem plainInterpretation :
    Forcing.Interprets (plainFrame.coverBits (κ:=ArraySize.K)) plainFrame.names withoutChoice := by
  apply Forcing.establish
  apply plainEvent.map
  intro e h b
  obtain ⟨d,_,z,_,_,f,c⟩ := strictListing (h b)
  exact ⟨d,strictTruth z f c⟩

theorem plainBelow {s : Sentence} (d : Proves withoutChoice s) (c : plainFrame.C) :
    ∃ q : plainFrame.P, c ≤ mark q ∧ Forcing.Says plainFrame.run plainFrame.names s q :=
  plainInterpretation.below d c

theorem noChoiceProof : ¬Proves withSums choice := by
  obtain ⟨_,_,h⟩ := strictModel
  exact fun d => h _ (.inr rfl) (sentenceSound (fun s t => h s (.inl t)) d)

theorem noChoiceImplication : ¬Proves Axiom (uniqueSums.imp choice) := by
  obtain ⟨_,_,h⟩ := strictModel
  intro d
  have a := sentenceSound (fun s t => h s (.inl (.inl t))) d
  exact h _ (.inr rfl) ((holds_imp ..).mp a (h _ (.inl (.inr rfl))))

theorem sumsConsistent : Consistent withoutChoice :=
  plainInterpretation.sound ⟨emptyBits _ _,Classical.choice (Plain.initial plainFrame)⟩

end ChoiceProofs.Logic

#print axioms ChoiceProofs.Logic.plainBelow
#print axioms ChoiceProofs.Logic.noChoiceProof
#print axioms ChoiceProofs.Logic.noChoiceImplication
#print axioms ChoiceProofs.Logic.sumsConsistent
