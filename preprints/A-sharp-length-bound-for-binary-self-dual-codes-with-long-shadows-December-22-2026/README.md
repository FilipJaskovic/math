# [A sharp length bound for binary self-dual codes with long shadows](a-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows.pdf)

Filip Jaškovič · 26 December 2026

[PDF](a-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows.pdf) · [LaTeX](build/main.tex) · [Lean (Theorems A and B verified)](../../lean/FJ/CodingTheory/BinaryShadows/) · [Checks](checks/) · [Audit](AUDIT.md) · [BibTeX](citations.bib)

Let $C$ be a binary self-dual code of length $n$ whose shadow has minimum
weight at least $(n-8k)/2$, with $k$ a nonnegative integer. Removing the
repetition pairs leaves at most **$22k$ coordinates**. Equality holds
precisely for $k$ copies of the shorter binary Golay code $G$.

At the next length $22k-2$ there is one reduced code for $k=1$ and two
for every $k\ge2$, up to coordinate permutation. The two families are
obtained by replacing one copy of $G$ by a length-20 code, or two copies
by a length-42 code. Their minimum distances are four and six.

For any reduced binary self-orthogonal code put $q=n-2\dim C$. The
covering radius satisfies

$$
22R(C^\perp)+3q\le7n.
$$

At equality $C$ is a sum of copies of $G$ and repetition codes of length
four. The farthest coset is unique. The [classification near equality](build/sections/04-gap.tex)
covers every coset minimum $w$ with $7n-22w-3q\le8$ for codes of full support.

## Proof and extensions

[Shortening](build/sections/01-shortening.tex) on a coset leader bounds
the largest weight in the shortened code. [Independent flats](build/sections/02-flats.tex)
give the self-dual estimate. A [character sum](build/sections/03-characters.tex)
gives the self-orthogonal estimate and recovers the equality blocks.
Each simplex block of length fifteen [recovers seven positions](build/sections/04-equality.tex)
of the leader by counting its 35 triples.

* At [minimum distance at least eight](build/sections/05-covering.tex)
  the dual radius satisfies $46R(C^\perp)+5q<14n$ in positive length.
* For [unimodular lattices](build/sections/06-lattices.tex) with at least
  $n-13$ mutually orthogonal roots, the same $22k$ bound holds for
  the reduced rank when the characteristic minimum is at least $n-8k$.
* [Appendix E](build/sections/e-gram.tex) determines the minimum support
  of an integer character sum at every prescribed rank, minimum and
  binary Gram rank. [Appendix F](build/sections/f-isolation.tex)
  gives the first larger support and the first larger anticode length.

## Length, dimension and maximum weight

[Theorem D](build/sections/08-anticodes.tex) determines exactly which
positive triples $(N,r,B)$ occur for full-support linear codes over
$\mathbb F_q$. Here $q$ is the field size. If $A_t$ is the sum of
$\lfloor B/q^i\rfloor$ for $0\le i<t$, the conditions are

$$
B\le N\le A_r,\qquad
r\le N-(q-1)\sum_{t=1}^{r-1}\max(0,N-A_t).
$$

For example, at length 24 and maximum weight 19 over $\mathbb F_4$
the possible dimensions are exactly three through six. The proof
classifies the codes of largest dimension and gives another proof of
the binary $22k$ bound. [Appendix G](build/sections/g-qary.tex)
treats systems of affine equations. [Appendix H](build/sections/h-two.tex)
classifies them when their centered sum has minimum $-2$.

## Verification

[Lean 4.33.0](../../lean/FJ/CodingTheory/BinaryShadows/README.md) proves
Theorems A and B including both equality cases, the uniqueness of the
farthest coset and the full-frame lattice bound without extra hypotheses.
Theorem C on near equality and Theorem D on the attainable parameters
over finite fields are proved in the paper and lie outside the formalization.
To replay the Lean proofs from this directory, run

```sh
../../lean/check.sh --replay FJ.CodingTheory.BinaryShadows
```

The ten Python programs check the two exceptional graphs, all $2^{21}$
cosets of the length-42 code, the signed support constructions and
the dimension and support formulas over small fields.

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
@unpublished{Jaskovic2026BinaryLongShadows,
  author = {Jaškovič, Filip},
  title = {A sharp length bound for binary self-dual codes with long shadows},
  year = {2026},
  note = {Preprint, 26 December},
  url = {https://github.com/FilipJaskovic/math/blob/main/preprints/A-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows-December-22-2026/a-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows.pdf}
}
```
