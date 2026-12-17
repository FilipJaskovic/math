import FJ.SetTheory.PartitionPrinciple.Logic.ProofRules
import FJ.SetTheory.PartitionPrinciple.Logic.ProofAxioms
import FJ.SetTheory.PartitionPrinciple.Models.Separation

/-! Nonderivability in the pure first-order language. The model is
constructed in Lean's classical metatheory. Only soundness is used. -/
namespace ChoiceProofs.Logic

def withPP (s : Sentence) := Axiom s ∨ s = partitionPrinciple
def separated (s : Sentence) := withPP s ∨ s = uniqueSums.neg

theorem satisfies : ∃ E : Relation, WellFounded E ∧ models E separated := by
  obtain ⟨E,w,z,p,f⟩ := ChoiceProofs.separation
  refine ⟨E,w,?_⟩
  rintro s ((u|rfl)|rfl)
  · exact zf_truth.mpr z s u
  · exact pp_truth.mpr p
  exact fun h => f (fb_truth.mp h)

theorem noEntailment :
    ¬(∀ E : Relation, models E withPP → trueIn E uniqueSums) := by
  obtain ⟨E,_,h⟩ := satisfies
  exact fun e => h _ (.inr rfl) (e E fun s t => h s (.inl t))

theorem noProof : ¬Proves withPP uniqueSums := by
  exact fun d => noEntailment (fun _ k => sentenceSound k d)

theorem noImplication : ¬Proves Axiom (partitionPrinciple.imp uniqueSums) := by
  obtain ⟨E,_,h⟩ := satisfies
  have z : models E Axiom := fun s t => h s (.inl (.inl t))
  intro d
  have u := (holds_imp ..).mp (sentenceSound z d)
  exact h _ (.inr rfl) (u (h _ (.inl (.inr rfl))))

theorem consistency : Consistent separated := by
  obtain ⟨_,_,h⟩ := satisfies
  exact consistent_of_model h

end ChoiceProofs.Logic

#check ChoiceProofs.Logic.noProof
#print axioms ChoiceProofs.Logic.noProof
#check ChoiceProofs.Logic.noImplication
#print axioms ChoiceProofs.Logic.noImplication
#check ChoiceProofs.Logic.consistency
#print axioms ChoiceProofs.Logic.consistency

