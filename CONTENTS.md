# Preprint catalogue

<!-- Group papers by subject, newest first. Keep the dated folder and PDF
     filename stable across revisions and record changes in history.md. -->

## Set theory

### [The Partition Principle does not imply uniqueness of cardinal sums](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/partition-principle-and-cardinal-sums.pdf)

Filip Jaškovič · 12 December 2026

[PDF](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/partition-principle-and-cardinal-sums.pdf) · [LaTeX](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/build/main.tex) · [BibTeX citation](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/README.md#citation) · [Lean](lean/FJ/SetTheory/PartitionPrinciple/)

Relative to the consistency of ZF, uniqueness of cardinal sums lies strictly
between the axiom of choice and the Partition Principle. The counterexample
already occurs for a partition whose fibres are all equipotent to the index set.

The [Lean formalization](lean/FJ/SetTheory/PartitionPrinciple/) constructs
a model of Theorems A and B with $B=\mathcal P(\omega_1)$. In this model,
Theorem 15.4 gives the interval of possible sums for a fixed index set
and prescribed summand cardinalities. A second model satisfies
uniqueness without choice. [Appendix A](preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/build/sections/a-formal-countermodel.tex)
distinguishes the first-order consistency proofs in Lean from the
proof translation in §17.

[Theorem catalogue](lean/formalization.yaml) · [Comparator challenges](lean/ComparatorChallenges/PartitionPrinciple/)
