import FJ.SetTheory.PartitionPrinciple.Cardinals.SingleSums
import FJ.SetTheory.PartitionPrinciple.Diagrams.Supply
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryNames
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.BinaryVertices
import FJ.SetTheory.PartitionPrinciple.Forcing.Ground.PaperSystem
import FJ.SetTheory.PartitionPrinciple.Forcing.Queries.NoNewCatalogue
import FJ.SetTheory.PartitionPrinciple.Logic.Paper.Consistency
import FJ.SetTheory.PartitionPrinciple.Logic.Paper.MainTheorems
import FJ.SetTheory.PartitionPrinciple.Models.Consequences.PaperPreservation
import FJ.SetTheory.PartitionPrinciple.Models.Interpretation.ModelSeparation
import FJ.SetTheory.PartitionPrinciple.Models.SymmetricNames.ModelInputs

/-!
# The Partition Principle does not imply uniqueness of cardinal sums

`ChoiceProofs.separationWithWitness` constructs the countermodel.
`ChoiceProofs.mainTheorems` constructs one model of Theorems A and B.
`ChoiceProofs.Logic.Paper.mainConsistent` checks the joint first-order theory.
`ChoiceProofs.theoremsAB` and `ChoiceProofs.Logic.Paper.consistent` also give
W = ω₂ under the two ground cardinal arithmetic bounds of §16.
`ChoiceProofs.powerPartition` constructs the partition of P(ω₁) under ground CH.
`ChoiceProofs.paperPreservation` uses the original ground threshold of §4.
`ChoiceProofs.paperGroundPowers` gives Proposition 16.2 under ground CH.
`ChoiceProofs.cardinalSums` proves the complete classification in §15.
`ChoiceProofs.strict` constructs the one-sort model of ZF + FB + ¬AC.
`ChoiceProofs.Logic.noImplication` and `ChoiceProofs.Logic.noChoiceImplication`
give both nonderivability results in ZF. The module `Logic.Products` addresses
the constant-summand formulation.

The imports also cover the supporting results outside the dependency
chain of `noImplication`.
-/
