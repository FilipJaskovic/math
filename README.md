# Mathematics

This repository contains preprints and Lean formalizations on mathematical problems of particular interest to me or on problems I have selected to evaluate the mathematical capabilities of frontier AI models. The work was carried out primarily by these models.

My involvement was largely limited to selecting the problems and steering the models when necessary. By steering, I mean things like suggesting approaches, pointing out when a model is on the wrong track, or asking it to explore specific ideas further, etc.

[**Preprint catalogue**](CONTENTS.md) · [Lean library](lean/) · [Revision history](history.md)

## Selected work

**[The Partition Principle does not imply uniqueness of cardinal sums](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/partition-principle-and-cardinal-sums.pdf)**

In a model of ZF satisfying the Partition Principle, there is a surjection
$p:\mathcal P(\omega_1)\twoheadrightarrow H$ whose fibres are all equipotent
to $H$. Yet $\mathcal P(\omega_1)$ does not inject into $H\times H$.

The paper also determines exactly which sums can occur for a fixed index
set and prescribed summand cardinalities.

[Source and citation](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/) · [Lean proofs](lean/FJ/SetTheory/PartitionPrinciple/) · [Verification](lean/README.md)
