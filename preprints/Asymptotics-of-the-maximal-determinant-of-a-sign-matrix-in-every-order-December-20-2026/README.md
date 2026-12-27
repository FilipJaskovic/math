# [Asymptotics of the maximal determinant of a sign matrix in every order](maximal-sign-determinants.pdf)

Filip Jaškovič · 26 December 2026

[PDF](maximal-sign-determinants.pdf) · [LaTeX](build/main.tex) · [Checks](checks/) · [Audit](AUDIT.md) · [Lean (partial)](../../lean/FJ/Combinatorics/MaximalDeterminants/)

Let $D_v$ be the largest absolute determinant of a $v\times v$ matrix
with entries in $\lbrace-1,1\rbrace$. For $j=v\bmod 4$, **Theorem A** gives

$$
\frac{D_v^2}{(v-j)^v}=C_j+O\bigl(v^{-1/4+o(1)}\bigr),
$$

where $(C_0,C_1,C_2,C_3)=(1,2,4,4\cdot11^6/7^7)$.

Thus the ratio of $D_v$ to the classical upper bound tends to one through
all orders in each residue class. The limits in classes two and three
answer [Problem 7, §5.2 of the survey by Egan, Kotsireas, London and Ó Catháin](https://arxiv.org/pdf/2610.27175v3#page=11).
The proof gives an explicit term tending to zero in the exponent.
The endpoint $O(v^{-1/4})$ and the Hadamard conjecture remain open.

## Values near the upper bounds

- **Theorem B.** At every sufficiently large order attaining the Barba
  bound, the nine largest distinct absolute determinants are obtained
  by changing at most two entries of extremal matrices. The theorem
  also gives arithmetic restrictions at orders where the bound is missed.
- **Theorem C.** For every fixed $0<\beta<1/4$ and every sufficiently
  large multiple $v$ of four, there are exponentially many inequivalent
  sign matrices $S$ for which the minimum of $1-(\det X)^2/v^v$ over
  sign matrices $X$ differing from $S$ in at most $c_{\ast}v^{3/2}/\log v$
  entries has order $v^{-\beta}$. Here $c_{\ast}>0$ is absolute. This holds
  even at Hadamard orders.
- **Theorem D.** For $4\mid v$ and $v\ge1024$, every sign matrix with
  absolute determinant at least $(1-4/v)v^{v/2}$ either differs from a
  Hadamard matrix in at most two entries or comes, up to equivalence,
  from a pair of weighing matrices with complementary supports.
  At Hadamard orders the interval contains four or five distinct values.

The [introduction](build/sections/introduction.tex) gives the full
statements. Section 1.2 explains where the exponent $1/4$ enters the
construction. The proofs of Theorems B, C and D are in
[§15](build/sections/stability.tex), [§16](build/sections/rigidity.tex)
and [§17](build/sections/hadamard-gap.tex).

## Verification

Run the 17 finite checks with Python 3.10 or later. They use only the
standard library. Keep the LaTeX sources alongside the scripts, since two
checks read the printed matrix data directly.

```sh
python3 -B checks/run.py
```

The [audit record](AUDIT.md) describes the checks and review history.
The [Lean project](../../lean/FJ/Combinatorics/MaximalDeterminants/)
proves Theorem D and selected finite results used in A, B and C.
The all-order lower bounds and the full Barba stability argument remain
paper proofs.

## Citation

```bibtex
@misc{Jaskovic2026MaximalSignDeterminants,
  author = {Jaškovič, Filip},
  title  = {Asymptotics of the maximal determinant of a sign matrix in every order},
  year   = {2026},
  month  = dec,
  note   = {Preprint, 26 December 2026},
  url    = {https://github.com/FilipJaskovic/math/blob/main/preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/maximal-sign-determinants.pdf}
}
```

## Build the paper

From this directory, with TeX Live, BibTeX and latexmk installed, run

```sh
cd build
latexmk -pdf -halt-on-error main.tex
```

The output is `build/main.pdf`. All [sections](build/sections/) and the
[bibliography](build/references.bib) are included. See the [build record](AUDIT.md#build-and-pdf)
for the environment used to reproduce the distributed file.
