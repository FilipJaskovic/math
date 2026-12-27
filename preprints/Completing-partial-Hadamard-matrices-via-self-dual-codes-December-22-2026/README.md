# [Completing partial Hadamard matrices via self-dual codes](completing-partial-hadamard-matrices-via-self-dual-codes.pdf)

Filip Jaškovič · 26 December 2026

[PDF](completing-partial-hadamard-matrices-via-self-dual-codes.pdf) · [LaTeX](build/main.tex) · [Lean (partial)](../../lean/FJ/Combinatorics/PartialHadamards/) · [Checks](checks/) · [Audit](AUDIT.md) · [BibTeX](citations.bib)

Five mutually orthogonal rows of length 28 admit a completion in three
changes of a self-dual code. Every first move of largest gain costs one or
two extra moves. Repeating the greedy choice always leaves a maximal
incomplete matrix.

| Starting code and rule | Row counts |
| --- | --- |
| Width 28, a shortest completion | $5\to7\to14\to28$ |
| Width 28, greedy with arbitrary ties | $5\to8\to\cdots\to t$ with $t\in\lbrace13,14,16,20\rbrace$ |
| Width 20, greedy from the two-row code | $2\to8\to20$ |

A move has prime intersection index and retains **every** accumulated
row. It can have zero gain. A greedy path takes a move of largest positive
gain until none is available. Rows are counted up to sign, with columns
labelled. At width 28 the nearest retained completion is unique. Of the
456 shortest paths to it, 153 have positive gain at every step.

## The deficit of a code

Put $n=4m$ with $m\ge2$. Let $E$ be a self-dual code modulo $m$ containing
the all-ones vector, of type II when $m$ is even. Count the all-ones line
and the balanced signs $x$ with $(\mathbf1+x)/2$ in $E$. Define $d(E)$
by requiring $m^2-2m d(E)$ to be the least squared length of an integral
lift with sum congruent to $m$ modulo $2m$.

The [lattice construction](build/sections/lattices.tex) identifies the
counted lines with the unit lines of a unimodular lattice of least
characteristic norm $n-8d(E)$. For the number $r(E)$ of missing rows,
the [sharp rank bound](../A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/)
gives the second inequality in

$$8d(E)\le r(E)\le23d(E).$$

Both endpoints occur for every positive integer deficit. For odd $m$,
lower equality forces maximality among signs. In the upper-endpoint
families every row set extends to the same complete matrix.

[Section 2](build/sections/moves.tex) also optimizes over codes containing
the incidence vectors of prescribed rows. For an unrestricted maximum
$R(n)$ and minimum deficit $d_{\ast}(m)$ it gives

$$8d_{\ast}(m)\le n-R(n)\le23d_{\ast}(m).$$

The general existence of Hadamard matrices in every order divisible
by four remains open.

## Gains and paths

For local width $h=20,28$ write $p=h/4$, $q=h-1$. At width $n=haq^s$,
with $a=1,3,5,7,9$ and $s\ge1$, the construction uses $N=n/q$ positions.
Any subset $D$ gives a code of deficit $d=|D|$. The sharp gain formulas
below use a **separating** subset, meaning that each perpendicular sign
comes from one position. At level one we can use half the positions.
At higher levels [Section 11](build/sections/slices.tex) gives subsets
of size up to $11N/19$ or $17N/27$, respectively.

For a retained change to $F$ let $I=[E_D:E_D\cap F]$. The maximum gain
under $v_p(I)\le j$ is attained at $I=p^j$. The entries of the tuples
start at index zero.

| Width | Missing | Budget | Maximum gain |
| --- | ---: | --- | --- |
| $h=20$ | $18d$ | $j=2k+e\le2d$, $0\le e<2$ | $18k+(0,6)_e$ |
| $h=28$ | $23d$ | $j=3k+e\le3d$, $0\le e<3$ | $23k+(0,3,9)_e$ |

For $h=28$, maximizing the cumulative gain through step $j$ over
shortest complete paths replaces $(0,3,9)$ by $(0,2,9)$.
[Section 9](build/sections/flags.tex) counts the paths by the times of
their gains. For the listed multipliers the [greedy path counts](build/sections/initial.tex)
at width 20 and the positive path lengths at width 28 hold for **every**
nonempty $D$, including all positions together.

[Sections 12](build/sections/large.tex) and
[13](build/sections/tensors.tex) give bounds without separation. At
order 756 the least index needed to add a sign using several positions
is 21 or 63 for the [two constructions](build/sections/mixedcost.tex)
with all positions available.

## General orders

* [Sections 14](build/sections/small.tex) and [15](build/sections/counts.tex)
  give completion tests and every possible number of completions through
  ten missing rows. The maxima at ten, eleven and twelve missing rows
  are 1,440, 60,480 and 10,321,920.
* At every sufficiently large order divisible by four,
  [Section 16](build/sections/families.tex) constructs $(1/2-o(1))n$
  orthogonal rows. Each subset containing the first is exactly the row
  set of a code from which every retained gain costs index greater than
  $(\log n)^2/3$.
* For a partial Hadamard matrix normalized to have an all-ones first row,
  [§16.4](build/sections/indices.tex) gives the largest possible index
  needed to acquire its rows. At the same large orders, one starting code
  comes within a factor $\exp(O(k))$ of this maximum for every prescription
  of $k$ rows after the first.
  Every code with $R(n)$ rows and every minimum-deficit code is at
  index at least $m^{n/4-o(n)}$ from this start, or $m^{n/2-o(n)}$
  for squarefree $m$.
* [Section 17](build/sections/maximum.tex) determines all row counts at
  the largest deficit $\lfloor(m-1)/2\rfloor$ for every $m\ge2$.

## Verification

The [Lean 4.33.0 project](../../lean/FJ/Combinatorics/PartialHadamards/)
proves the unrestricted correspondence between shortest paths and flags
for self-dual codes containing the all-ones vector. For odd $m$ it also
verifies the criteria for row retention and positive moves. The
fixed-code bounds use the incidence test for both parities. The upper
bound assumes the theta estimate from the lattice paper. The
[project guide](../../lean/FJ/Combinatorics/PartialHadamards/README.md)
lists the hypotheses and the results outside the formalization.

[Appendix G](build/sections/verification.tex) maps the 41 programs to
the proofs. Leave assertions enabled and keep the two `.dat` files
and the adjacent `build/` directory. Several programs read the printed
certificates. The full replay includes exhaustive searches at width 28.
The longest, [spaces.py](checks/spaces.py), enumerates the large planes
and three-dimensional spaces.

Run the following from the paper directory with Python 3.10 or later.
All programs use the standard library. The output should match the
[recorded transcript](CHECKS.txt) exactly.

```sh
(
    set -e
    export LC_ALL=C
    for f in checks/*.py; do
        printf '%s\n' "$f"
        python3 -I -B "$f"
    done > replay.txt
    diff -u CHECKS.txt replay.txt
)
```

## Build

From the paper directory with TeX Live, BibTeX and latexmk installed, run

```sh
(
    set -e
    cd build
    export TZ=UTC SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1
    latexmk -pdf -halt-on-error main.tex
)
```

The result is `build/main.pdf`. All [sections](build/sections/) and
[references](build/references.bib) are included.

## Citation

```bibtex
@unpublished{JaskovicLongShadowsHadamardCompletion2026,
  author = {Jaškovič, Filip},
  title = {Completing partial {Hadamard} matrices via self-dual codes},
  year = {2026},
  note = {Preprint, 26 December},
  url = {https://github.com/FilipJaskovic/math/blob/main/preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/completing-partial-hadamard-matrices-via-self-dual-codes.pdf}
}
```
