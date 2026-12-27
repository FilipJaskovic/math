# Verification record for the maximal determinant preprint

[Manuscript](maximal-sign-determinants.pdf) · 26 December 2026 · 88 pages

The paper contains four main theorems and 45 numbered results in all.
Separate AI reviewers checked the two product estimates in §11, the
compression in §13, the strict boundary in §15 and the conditioning in
§16. The final review focused on changes made during drafting. Earlier
reviews of a 55-page draft covered only part of the present paper.
There has been no external peer review.

## Proof checks

| Part | Points checked |
| --- | --- |
| [§2](build/sections/upper.tex) | Admissibility and equality under compression, the seven-block reduction and all transitions in the maximum over real weights. At order 63 six equal real blocks win the relaxation, whereas seven blocks of size nine win the integral problem. |
| [§3](build/sections/seeds.tex) | The common parity and margin congruences, the affine-plane sum with an unchanged number of summands, both deletion orientations in Lemma 3.5 and the cost of zeroing the corner. |
| [§4](build/sections/lengths.tex), [§5](build/sections/ordinary.tex) | Width recurrence, positive main term for the sum of three products, prime powers, the two-term convolution, and the two moments in the last cell. The common cell length is essential to the margin counts. |
| [§6](build/sections/background.tex), [§7](build/sections/lift.tex), [§8](build/sections/truncation.tex) | Constant and complementary spaces, support of the transforms, the two versions of the local comparison, unequal periods and all powers of the width in the iteration. |
| [§9](build/sections/cyclic.tex), [§10](build/sections/short.tex) | Cyclic orientation, independent low bits on both axes, the pairing for coincident indices, sparse corrections and the factor of order two for class two. |
| [§11](build/sections/multipliers.tex), [§12](build/sections/enlargement.tex), [§13](build/sections/border.tex), [§14](build/sections/parameters.tex) | Two disjoint moment products after removing the distinguished prime, the independent final prime, accumulation of the width losses, rounding and the compressed Gram error. The depth grows with the order. The proof leaves slack in the displayed exponent and gives no constant at $1/4$. |
| [§15](build/sections/stability.tex) | Both Gram errors, concentration on exceptional lines, the finite system for dispersed errors, exclusion of six or more parts, the two square offsets and the sign of the first correction at the boundary. All nine values require the stated attainment and size hypotheses. |
| [§16](build/sections/rigidity.tex) | Simultaneous estimates over both deletion directions, the real budgets, integer changes, exceptional diagonal entries, prediction by sampling, reversal and separation up to equivalence. |
| [§17](build/sections/hadamard-gap.tex) | The two relaxed cutoffs at $n=1024$, the triangle inequality for the transported Gram error, the constant and mixed product cases, the order of the five candidate values and the exact condition for the fourth. |
| [Appendices A](build/sections/sums.tex) [and B](build/sections/zero-free.tex) | Derivative and spacing bounds, uniformity in the moment degree, the simultaneous saving on several powers, real characters with fixed prime support, and the contour shift for the weighted prime sum. |

The review led to corrections in the empty-support comparison with
$\Psi_1$ in Lemma 2.3, the width count in Lemma 8.1 and the frequency
range in Lemma 11.1. The proof of Theorem C treats short rows using
off-diagonal terms, independently of the diagonal target. The paper
contains the number-theoretic estimates it uses. No zero-density theorem,
sieve estimate or hypothesis on primes in short intervals is required.

## Attribution

- [Egan, Kotsireas, London and Ó Catháin, version 3, §5.2](https://arxiv.org/pdf/2610.27175v3#page=11)
  ask for limits through all orders in classes two and three.
  [Kawakami, Theorems 1–2 and Lemmas 4–5](https://doi.org/10.5281/zenodo.24686788)
  gives earlier class-three families and the affine-plane and additive
  constructions. The class-three question in versions 1 and 2 asked for
  an infinite sequence.
- [Brent, slide 8](https://maths-people.anu.edu.au/~brent/pd/maths_21st_century.pdf#page=8)
  conjectured a uniform positive lower bound for $D_v/v^{v/2}$. Theorem A
  gives four positive limits. The remaining finitely many ratios are positive
  since the sign vectors span each real coordinate space.
- [Brent, Osborn and Smith, p. 352](https://maths-people.anu.edu.au/~brent/pd/rpb262.pdf#page=3)
  attribute the conjecture $D_v/v^{v/2}\ge1/2$ for every $v$ to Rokicki
  et al. The smallest of the four limits is $\sqrt{C_3}e^{-3/2}=0.6545204\ldots$.
  Theorem A therefore proves the bound for all sufficiently large orders.
  The proof gives no explicit cutoff.
- [Momihara, Suda and Xiang, Theorem 1.6](https://www.sciencedirect.com/science/article/pii/S0024379522003123)
  gives, in particular, the ratio $(v-2)/(v-1)$ to the class-two bound
  at $v=4u^4+2$ for odd positive $u$. [Li, Momihara and Xiang, Remark 1.6 and Theorem 1.7](https://www.sciencedirect.com/science/article/abs/pii/S0024379526003320)
  recall this family. Their Results 1.8 and 1.9 have additional hypotheses.
- The order-28 pattern is attributed to Orrick, Solomon, Dowdeswell and
  Smith via [Browne et al., published Proposition 31](https://doi.org/10.37236/10367).
  Section 3 distinguishes [Brouwer's construction](https://ir.cwi.nl/pub/6553/6553D.pdf)
  from [Whiteman's use of the design, pp. 24–25](https://combinatorialpress.com/article/ars/Volume%20030/volume-30-paper-3.pdf#page=2).
  At $q=7$ the interior in §3 agrees with Kawakami's equation (4).
- The four matrices in §9 agree with $(-U,F^{\mathsf T},P,C)$ in
  [Verma, Table 3.1](https://arxiv.org/pdf/2612.27940v1#page=5)
  under simultaneous conjugation by a signed permutation matrix.
  All 1,024 entries were compared. The additional commutator in §9
  was checked by direct multiplication.
- [Ehlich, Satz 3.3 and p. 446](https://doi.org/10.1007/BF01109911)
  concerns integral block sizes. [Uyar, Theorems B.4 and B.6](https://doi.org/10.5281/zenodo.25122096)
  use the integral Gram optimum in class three. Theorem B of the present
  paper concerns class one. In class zero, [Mark, Theorem 2.2](https://aixiv.online/pdf/2611.03103#page=3)
  identifies the single-change case by its Gram error.
- The [bibliography](build/references.bib) records the source versions.
  All 19 DOI records were checked against bibliographic metadata. For
  Barba and Paley the source check used the surveys and the proofs in
  the paper. The literature comparison makes no claim to exhaustive priority.

## Finite checks

Run `python3 -I -B checks/run.py` from this directory with Python 3.10 or
later. All 17 suites passed under Python 3.14.4. The tests use the standard
library and do not require a LaTeX installation. They check finite instances
and arithmetic identities. The limiting arguments are in the manuscript.

| Suite | Coverage |
| --- | --- |
| [Seeds](checks/check_seeds.py) | Real-weight transitions, all integer partitions of 63, fixed bordered inputs, regular factors, Barba Grams at 481 and 1,985, and deleted lines also at 32,513. |
| [Certificates](checks/check_certificates.py) | Decodes the printed masks. Checks each of the three or nine Hadamard summands after lifting, their entrywise sum, the nullspace and the full bordered row Gram through order 1,795. |
| [Additive sums](checks/check_additive.py) | Signed permutations of Hadamard matrices and exact changes or zero corners at orders 5, 25 and 113. |
| [Barba gap](checks/check_barba.py) | Rational enclosures for the finite inequalities, square offsets 8 and 16, the boundary correction and the nine determinant values. |
| [Hadamard gap](checks/check_band.py) | Thresholds, integral Gram errors, the signed three-index inequality, mixed products, two changes and complementary weighing matrices. |
| [Packets](checks/check_packets.py) | Polynomial identities, Walsh factors and 1,612,728 local comparison squares. |
| [Binary supports](checks/check_binary.py) | Complete transforms over the field of order 16, support closure over the field of order 1,024 and a singular exceptional block. |
| [Odd planes](checks/check_planes.py) | Transforms at 11 primes and orders 9, 25 and 49, and both Grams at order 800. |
| [Mixing](checks/check_mixing.py) | Both tensor orders, free and retained positions, fourth moments, trace, and both Grams at order 2,304. |
| [Repeated lifts](checks/check_reuse.py) | All 46,233 permutations through size eight, conditional matrices, unequal periods and restoration. |
| [Restrictions](checks/check_restrictions.py) | Mean-zero projections, error counts, padded permutations, asymmetric restrictions and character tests. |
| [Cyclic encoder](checks/check_cyclic.py) | Reads all four printed order-16 matrices. Checks all $16^6$ tensor positions and the skew Gram coefficients at four implicit orders through 1,342,177,280. |
| [Short sum](checks/check_short.py) | Both directions of the cyclic reads, line products at order 294,145, the extra index, pairings, disjoint stars and exceptional strips. |
| [Border](checks/check_border.py) | Both Gram errors and a determinant enclosure for a zeroed $9\times9$ corner at order 1,985, plus 72 finite models of the enlargement. |
| [Prime selection](checks/check_primes.py) | Local factors, the convolution through 4,096 and 164,250 product splits. |
| [Exponents](checks/check_exponents.py) | Rational inequalities for the logarithmic sums, widths, moment groups, growing depths, rounding and the final determinant error. Includes both seed choices for $3\le J\le64$. |
| [Distance](checks/check_distance.py) | Both orientations, 24,844 erasure patterns, 15,625 integer perturbations, 2,048 reversal bounds and all 65,536 pairs in a finite switched family. |

## Lean coverage

The [project guide](../../lean/FJ/Combinatorics/MaximalDeterminants/)
maps the formal results to the paper. They include the four finite upper
bounds, the dyadic affine-plane families and Theorem D. For Theorem B the
code gives finite estimates on the two Gram errors and the loss expansion.
For Theorem C the finite result takes a grid, explicit size inequalities
and counting hypotheses as inputs. The formal estimates for integer
changes and deletions in both directions use rational budgets and
diagonal targets. The all-order constructions, the remaining classification
in Theorem B and the asymptotic deductions in Theorem C have no end-to-end
formal proof here.

## Build and PDF

The clean build used TeX Live 2026, pdfTeX 1.40.29, BibTeX and latexmk 4.88.

```sh
cd build
TZ=UTC SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 \
  latexmk -pdf -halt-on-error main.tex
```

The clean build reproduced the [PDF](maximal-sign-determinants.pdf)
byte for byte. The final TeX and BibTeX logs have no warnings, unresolved
references or bad boxes. `qpdf --check` passed. All 36 fonts are embedded.

All pages were rendered for inspection. Each of the 45 theorem, lemma and
proposition statements fits on a single page. Checks covered 158 source
labels, 74 numbered equations, 76 bookmarks, 21 contents entries, 32 cited
works, 506 internal links and 34 external links. The 64 rows of the four
order-16 matrices and the nine lines of hexadecimal data agree with the
source.

PDF SHA-256
`9058c2c5480b31a6c01935260ba6b6dc75843007fee8d64fbc074df003ea4b6a`.
