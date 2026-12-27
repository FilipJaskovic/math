# [The Partition Principle does not imply uniqueness of cardinal sums](partition-principle-and-cardinal-sums.pdf)

Filip Jaškovič · 12 December 2026

[PDF](partition-principle-and-cardinal-sums.pdf) · [LaTeX source](build/main.tex) · [Lean (main results verified)](../../lean/FJ/SetTheory/PartitionPrinciple/)

Let $p:X\twoheadrightarrow I$ be a surjection. If each fibre has the same
cardinality as a fixed set $A$, must $X$ have the same cardinality as
$I\times A$? We construct a model of ZF in which the answer is negative
even though every surjection admits an injection in the reverse direction.

This question is a special case of uniqueness of cardinal sums, which asserts
that two families with equipotent corresponding terms have equipotent disjoint
unions.

Relative to the consistency of ZF, uniqueness of cardinal sums lies strictly
between the axiom of choice and the Partition Principle.

## Formalization

The Lean formalization constructs a model satisfying the conclusions of
[Theorems A and B](../../lean/FJ/SetTheory/PartitionPrinciple/Models/Consequences/Unconditional.lean)
without additional assumptions on ground cardinal arithmetic. In the
counterexample, $X=B=\mathcal P(\omega_1)$ and $I=A=H$ for a set
$H\subseteq B$.

Write $w(Z)$ for the largest cardinality of a wellorderable subset of $Z$
in the model. Under the two hypotheses of Corollary 16.3, a
[variant of the construction](../../lean/FJ/SetTheory/PartitionPrinciple/Models/Consequences/Paper.lean)
also yields $w(H)=w(B)=\omega_2$.

A [second construction](../../lean/FJ/SetTheory/PartitionPrinciple/Models/SumsWithoutChoice.lean)
gives a model of ZF in which uniqueness of cardinal sums holds but the axiom
of choice fails.

[Appendix A](build/sections/a-formal-countermodel.tex) describes the
formalization and its scope. Lean
[proves the consistency](../../lean/FJ/SetTheory/PartitionPrinciple/Logic/Paper/MainTheorems.lean)
of the corresponding first-order theory directly in its metatheory.
The relative consistency argument in
[§17](build/sections/17-relative-consistency.tex), including the passage to
Gödel's constructible universe, is given on paper.

[Theorem catalogue](../../lean/formalization.yaml) · [Comparator statements](../../lean/ComparatorChallenges/PartitionPrinciple/) · [Build and check Lean](../../lean/)

## Citation

```bibtex
@misc{Jaskovic2026CardinalSums,
  author = {Jaškovič, Filip},
  title  = {The {Partition Principle} does not imply uniqueness of cardinal sums},
  year   = {2026},
  month  = dec,
  note   = {Preprint},
  url    = {https://github.com/FilipJaskovic/math/blob/main/preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/partition-principle-and-cardinal-sums.pdf}
}
```

## Build the paper

With TeX Live installed, run these commands from this directory.

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

[main.tex](build/main.tex) loads the [sections](build/sections/) and the
[BibTeX bibliography](build/references.bib). The command writes `build/main.pdf`.
