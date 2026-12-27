# Audit of *Completing partial Hadamard matrices via self-dual codes*

26 December 2026 · Theorems A–L

## Scope of review

An independent AI review covered the first seven theorems, the lattice
correspondence and the near-completion results. A further review checked
the hypotheses and conclusions of Theorems A–L and the links between
sections. Separate reviews covered product constructions, affine planes,
path counts, fixed multipliers, valuation estimates, nonlocal signs,
large orders and maximum deficit. Independent computations checked the
small completion spectra, the nearest endpoints and the exceptional
cases at orders 380 and 756. There has been no human peer review.

The [lattice paper](../A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/)
supplies the upper bound $r(E)\le23d(E)$ and its equality statement.
Here the characteristic minimum is four times the shadow minimum.
Applying the bound to a target turns a deficit decrease of $f$ into a
gain of at least $23f$ when the starting code satisfies $r(E)=23d(E)$.
The gain profiles, shortest paths, examples of equality and greedy
counts have separate proofs. The width-20 family has $18d$ rows missing.

## Proof checks

1. **Incidence and distance (§§1–2).** Work with incidence vectors,
   including the constant row, and impose the norm condition modulo
   $2m$ for even $m$. Both the quaternion construction and isotropic
   extension preserve this condition. The prescribed optimum uses a
   minimizer of missing rows for the lower bound and a minimizer of
   deficit for the upper bound. The lower equality test and maximality
   in Theorem A require odd $m$. At even $m$ the same conclusion can
   fail. Shortest unrestricted sequences correspond to composition
   flags even over composite moduli.
2. **Lattices (§3).** Halving after subtracting a constant representative
   identifies the intervals above the common kernel and preserves the
   indices at two. Normalization uses a common unit. The span of roots
   in the intersection accounts separately for the order-two classes
   in the gain and loss identity. The comparison of characteristic
   norms needs an odd exponent. [Three explicit words](checks/primes.py)
   certify the simultaneous gain and deficit maxima for $p=3,5,7$.
3. **Local data (§4 and Appendices A–C).** The width-28 frame has five
   unit lines, minimum lift 35, characteristic minimum 20 and reduced
   rank 23. The rank estimate of Lemma 4.1 suffices for the threshold
   $7^{3f}$ under separation. At width 28 the retained rank-one
   maximum of three follows from the same estimate and the triple
   in Appendix A. The rank-two maximum of nine and the count of eight
   maximizing first moves use enumeration. An arbitrary target may
   lose old rows in Theorem C, but the all-ones line remains. Its inequality at general levels
   requires the root-free width-28 reduction.
4. **Other starts (§§5–6).** The paired construction works with
   nonfree intermediate modules. The short paths are to specified
   endpoints. The argument for losses on an unrestricted shortest
   sequence reduces to a matching between two point sets. The conic
   classification is asserted for prime fields. At order nine all 252
   direction sets work, including 180 further choices. A point in the
   width-20 example was corrected to lie off the first row in the
   first point's column. Both row-count sequences are [checked](checks/affine.py).
5. **Products (§§7–9).** Outer matrices and column normalization stay
   fixed. The lattice quotient gives the index even when $p\mid b$.
   A separating set suffices for Theorems B, D and E. The lower bound
   on length includes zero gains. A positive move is forced by one
   new line and is local under the stated hypotheses. Among shortest
   paths the best first gain at width 28 is two, although a general
   first move can gain three. The flag formula permits two different
   local steps to occur at the same time. At the first level with
   $a=p$ the positive move proof uses the printed array and the
   local norm of the acquired line after multiplication by $p$.
   This last argument requires an actual move of index $p$.
6. **Separation and costs (§§10–12).** Rank growth uses the difference
   of two cores. The partition into two separating sets uses two
   simultaneous bases at level one and the two cuts at later levels.
   A different last step gives factorization. The cost $pD_w$ then
   follows by clearing the primitive vector of coefficients. For all
   positions available the first nonlocal cost depends on the core.
   With the Paley core at order 756 each of 629,188,560 lines of cost
   21 gives a different code gaining just that line.
7. **Valuations (§13 and Appendix F).** The two filtrations use opposite
   orders of the positions. The final review caught an overbroad
   assertion in §13.2. A label in the span at one position need not
   be perpendicular to the lines there. In the masks of Appendix C
   take $x,y,z$ given by **27b62**, **4751e**, **47ae2**. Then
   $x\cdot y=0$, $z-2y\in C_{20}$ and $x\cdot z=12$.
   The proof now specifies actual occurrences at the position,
   as required in both applications. The rank bound applies to the factored
   lines, even in a larger set of additions. The small-valuation,
   bounded-index and denominator tests are alternatives. On the sets
   in Theorem F only powers of 19, or powers of three other than three,
   can occur as denominators. This gives the respective budgets six
   and twelve in that theorem. The fixed-multiplier result assumes an
   initial pair and sufficiently many levels. The bit argument counts
   descendants of distinct original indices separately.
8. **Greedy terminals (Appendices D–E).** At order 756 a stopped
   364-row matrix admits 9,828 more lines, at most twelve mutually
   orthogonal. At order 380 a retained index-19 step gains two rows
   while the deficit increases from 11 to 13. Thus a lack of positive
   moves need not mean maximality, and a positive gain need not lower
   the deficit.
9. **Near completion (§§14–15).** At nine missing rows the determinant
   quotient applies when the product row is available. The five
   possible values of $q$ are $1,2,3,4,6$. At ten, column
   switching leaves the product fixed and either half can obstruct
   completion. The gcds are over the integral kernel. An upper list
   of finite groups bounds the numbers of completions. Actual
   matrices establish attainment separately. The restricted table
   assumes odd $m\ge3$.
10. **All large orders and maximum deficit (§§16–17).** The exact
    prescription argument distinguishes partial orders of signs in
    the incidence quotient from full order. The estimate on false
    positives is uniform over the chosen subsets. Truncation at the
    middle elementary divisor gives a bound for arbitrary codes,
    including nonfree ones. Complementary spaces modulo each prime
    lift to free maximizers. The simultaneous estimate uses alternating
    matrices, including zero diagonals at two. The first-gain count
    uses one orientation per line. The pointwise bound on missing
    rows applies to every minimizer of the deficit. At maximum deficit
    the exceptional moduli four and six use direct certificates.
    With a full Walsh endpoint and $m$ a power of two the last gain
    must be even. The constructions and asymptotic bounds leave the
    Hadamard conjecture open.

## Computational checks

[Appendix G](build/sections/verification.tex) assigns the 41 programs
to their claims. Some finite calculations are part of the proof.
Checks at selected larger levels illustrate the uniform arguments.

| Calculation | Independent check or exact output |
| --- | --- |
| [Indices for prescribed rows](checks/indices.py) | The three split modules have 1,080 totally singular subgroups, 132 self-dual targets and 59 subgroups tested against all alternating graphs. Direct reductions of the Sylvester matrices through order 256 give exponents 3, 11, 35, 89, 224 and 517. |
| [The first level at the repeated prime](checks/initial.py) | The centered search leaves ten nonzero candidates at five and none at seven. All ten fail the ternary test. The 77 multiplicity patterns without a label seven fail a local norm test. The cases with a seven force incompatible binary weights. |
| [Frame and printed tables](checks/certificates.py) | The 644 entries of the frame block reproduce the systematic generator. The check covers 33 steps, 58 short lifts, both design tables and two positive Gram determinants. |
| [Nearest completion at width 28](checks/spaces.py) | Among 133,051 lines, five planes have weight nine. Two spaces of dimension three reach weight 23, only one with no nonorthogonal pair. |
| [Greedy paths](checks/projection.py) | Starting from the printed block gives 59 paths to 57 terminal sets. The last of eight best first moves requires a separate exclusion using 2,470 least masks and 76,870 pairs. |
| [Losses](checks/recount.py) | A second enumeration of all 20,058,300 normalized balanced lines gives 45,979 pairs of classes without loss and 9,339,730 with loss. The four pool maxima are 9, 8, 9 and 7. |
| [Width 20](checks/direct.py) | Direct changes of basis give 324 greedy endpoints reached once and 36 reached three times. Integral covolumes check two changes at width 100. |
| [Flags](checks/flags.py) | All 2,160 shortest local paths at width 20 split by first gain into 432, 648, 648 and 432. All 29,016 flags on two positions agree with the timing formula. |
| [Completion counts](checks/systems.py) | The coefficient calculation reduces 18,667 vertices to 34 attainable patterns. There are 478 candidate systems. Independent witnesses realize all 27 positive counts, including 48 in the odd table. |
| [Lifted paths](checks/lift.py) | At order 756 the pivot counts modulo 27 are 378, 0, 0. At order 5,292 the [98-position example](checks/five_rows.py) checks all 13,999,986 pairs after 294 moves. |

## Attribution

The [bibliography](build/references.bib) identifies 32 sources.
The following distinctions matter for the scope of the results.

* For a completed matrix, Munemasa and Tamura, Lemmas 3 and 6(i)
  of the preprint, apply to the row code for odd $m$. Lemmas 5 and
  7(i) apply to the normalized incidence code for either parity.
  Elkies's Theorem 1(ii)–(iii) gives the characteristic count in §14. Verheiden's Theorem 4.5, pp. 22–23, already gives
  general completion through seven missing rows. Volume IV of Eve gives
  the maximality exclusions, eight-row criterion and one-row release
  problem identified in §14.
* The neighbor distance and cyclic lattice construction are credited
  to the cited works of Günther, Nebe and Chenevier. Mark's research
  log records sign acquisition and an eight-line start at width 20.
  The two-line start used here is different.
* Section 5 cites Blokhuis, Korchmáros and Mazzocca for the prime-field
  conic argument and Goryainov and coauthors for the norm-circle
  eigenfunctions. The recurrence and the classical orders are credited
  separately in §8. The completed orders in Theorem G are classical
  for $a=1$ and for the paired construction. For $a>1$ the orders
  follow from the design substitution in §8.
* Section 16 uses the partial Hadamard existence bounds of Young and
  Kline. The subgroup estimate is a case of Birkhoff's count. The
  proof for small row sets adapts the Fourier argument of Ferber, Jain
  and Zhao. Blackthorn's Theorem 4.4(3) bounds the number of labelled
  partial matrices and gives the uniform $O(k)$ logarithmic loss.
  The two leading exponents for reaching an optimum already follow
  from the elementary counting bound.

## Reproduction

The [Lean project](../../lean/FJ/Combinatorics/PartialHadamards/) is a
partial formalization. Lean 4.33.0 checked all 144 project modules
and audited 12,012 declarations across 301 modules with dependencies.
Fresh replay passed. The upper bound uses the stated theta hypothesis.
The unrestricted flag correspondence holds for self-dual codes containing
the all-ones vector. In the path modules, sign membership agrees with the
paper's incidence test for odd $m$. At even $m$ the fixed-code bounds
use the separate half-row definition. The concrete plane exclusions,
later enumerations and several of the structural extensions remain
outside Lean.

Python 3.10.19 and 3.14.4 reproduced the same 255-line
[transcript](CHECKS.txt) with SHA-256
`9cba2c0355ada4aa96b37220c844a6c436e11586775b8c7544b415f7b495e02d`.
Two clean TeX Live 2026 builds gave a byte-identical 110-page PDF
with no final warnings, missing references or bad boxes. All pages
were rendered. The release check verified 183 label destinations,
863 link annotations, 33 distinct external URLs, 155 bookmarks and
32 embedded fonts with Unicode maps. The 26 contents entries and
their page links match the printed headings.
