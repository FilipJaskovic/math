# [Three extendible cardinals and the HOD conjecture](three-extendible-cardinals-and-the-hod-conjecture.pdf)

Filip Jaškovič · 29 December 2026

[PDF](three-extendible-cardinals-and-the-hod-conjecture.pdf) · [LaTeX](build/main.tex) · [Audit](AUDIT.md) · [BibTeX](citations.bib)

The Berkeley Inner Model Theory Group [refutes Woodin’s HOD conjecture](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf#page=18) assuming a proper class of extendible cardinals. This paper uses their canonical inner model and gives a different proof of the last step.

Two extendible cardinals suffice to obtain a transitive set model of ZFC with a supercompact cardinal in which the HOD hypothesis fails. Three suffice for such a model with an extendible cardinal.

## A countable witness

Suppose the ambient universe $V$ has a proper class of supercompact cardinals and let $N$ be the Berkeley model. Fix a regular uncountable cardinal $\rho$ in $V$ and an ordinal $\kappa<\rho$. We can choose a countably infinite set $x\subseteq\rho$ in $N$ before choosing the forcing. Suppose $G$ is $V$-generic for a set forcing that is ordinal definable and weakly homogeneous in $N$. For every $W=V_\theta^{N[G]}$ satisfying ZFC with $\theta>\rho$, we have $x\in W$ and

$$
|x\cap a|<\omega\text{ for every }a\in\mathrm{HOD}^W
\text{ with }|a|^{\mathrm{HOD}^W}<\kappa.
$$

The set $x$ is the range of a strictly increasing $\omega$-sequence cofinal in an ordinal that has countable cofinality in $V$ and is regular in $\mathrm{HOD}^W$. When Woodin’s forcing preserves $\kappa$ as a supercompact cardinal in $W$, the existence of $x$ contradicts the covering property that the HOD hypothesis would give there.

## Build the paper

With TeX Live installed, run the following from this directory.

```sh
(
    set -e
    cd build
    export TZ=UTC SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1
    latexmk -pdf -halt-on-error main.tex
)
```

The bibliography is included in [main.tex](build/main.tex). The command writes `build/main.pdf`.

## Citation

```bibtex
@unpublished{JaskovicHODCovering2026,
  author = {Jaškovič, Filip},
  title = {Three extendible cardinals and the {HOD} conjecture},
  year = {2026},
  note = {Preprint, 29 December},
  url = {https://github.com/FilipJaskovic/math/blob/main/preprints/Three-extendible-cardinals-and-the-HOD-conjecture-December-29-2026/three-extendible-cardinals-and-the-hod-conjecture.pdf}
}
```
