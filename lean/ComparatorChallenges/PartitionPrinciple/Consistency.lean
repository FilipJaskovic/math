import ComparatorChallenges.PartitionPrinciple.Sentences
import ComparatorChallenges.PartitionPrinciple.Arithmetic

/-!
The target theories, derivation relation and formulas are specified in
the challenge library. No model or consistency premise is required for
the direct consistency targets. The two final targets specify W = ω₂.
-/
namespace ChoiceProofs.Logic

theorem noProof : ¬Proves withPP uniqueSums := by
  sorry

theorem noImplication : ¬Proves Axiom (partitionPrinciple.imp uniqueSums) := by
  sorry

theorem noProductsFromPP : ¬Proves withPP products := by
  sorry

theorem noChoiceProof : ¬Proves withSums choice := by
  sorry

theorem noChoiceImplication : ¬Proves Axiom (uniqueSums.imp choice) := by
  sorry

theorem noChoiceFromProducts : ¬Proves withProducts choice := by
  sorry

theorem strictModel : ∃ E : Relation, WellFounded E ∧ models E withoutChoice := by
  sorry

theorem sumsConsistent : Consistent withoutChoice := by
  sorry

namespace Paper

theorem realizesMain :
    ∃ E : Relation, WellFounded E ∧ ACWO E ∧ models E mainTheory := by
  sorry

theorem mainConsistent : Consistent mainTheory := by
  sorry

theorem equiconsistent : Consistent Axiom ↔ Consistent mainTheory := by
  sorry

open DiagramStage.Construction (GroundCH)

theorem realizesTheory [GroundCH] (g : GroundCH.next) :
    ∃ E : Relation, WellFounded E ∧ ACWO E ∧ models E theory := by
  sorry

theorem consistent [GroundCH] (g : GroundCH.next) : Consistent theory := by
  sorry

end Paper
end ChoiceProofs.Logic
