# Audit of *A sharp length bound for binary self-dual codes with long shadows*

26 December 2026

## Review scope

Separate AI reviewers checked the two proofs of the self-dual bound,
the graph and equality arguments, the extension to self-orthogonal codes,
the classification through gap eight, the cap argument and the two
lattice gluings. A separate review covered the fixed-Gram-rank problem
and the exclusion of a gap of one in Appendix E. The checks of Appendix F
included independent tests of its examples. Further reviewers checked
the dimension interval, its equality cases, the affine support bounds
and the classification at excess two. There has been no human peer review.

## Argument

1. **Reduction and shortening (§1).** Each repetition pair reduces length
   by two and both minima by one. The defect $q$ is unchanged. For a
   minimum word of any coset of $C^\perp$, injectivity off its support
   follows from minimality. The kernel of the graph map is the radical
   of the shortening. Dot products give parity, the leader gives the
   weight inequality, and together they exclude a missing coordinate.
   Only the shadow gives the stronger congruence modulo four.
2. **Flats (§2).** Multiplicities enter the expectation. The size of an
   independent flat counts distinct points. The rank in the equality
   case is four times the flat size and hence in the uniqueness range
   of [Nelson and Norin, Theorem 1](https://doi.org/10.37236/8992).
   The separate proof projects by a maximum flat and uses pairs of
   lifts. The span of the three chosen lifts in the last step excludes
   both omitted directions. Below twice the flat size, longer circuits
   must be allowed.
3. **Characters (§3).** Fixing the signs before forming differences
   makes the operators commute. The pivot belongs to its difference
   span. Maximality gives closure of the occupied quotient classes with
   zero adjoined. Restriction leaves rank $r-d$ and removes at least
   $2^d-1$ support points. The full splitting formula includes the
   offsets and the sign of the constant term. Modulo two the Gram
   matrix projects, including when a coefficient cancels. An odd
   Gram rank forces a size-one step. The proof of equality checks
   that a nonlinear lift at that step would give an alternating form.
4. **Lifting (§4).** The isometry used to count triples is constructed
   before the graph is identified. The even part has three hyperbolic
   planes. The counts of singular vectors at successive stages are
   $36,10,3$, including zero. The 35 triples contribute 105 incidences
   or at least 121 per block. In seven coordinates the polarization
   test gives zero or four rows of weight three. The exterior-square
   action of a nonidentity source element differs from the identity by
   rank at least two, while a target transposition gives rank one.
   The 20,160 source elements and one target swap cover all 40,320
   isometries. Extending by two bits identifies the shorter Golay graph.
5. **Near equality (§5 and Appendices A–C).** The odd-length extension
   decreases $q$ by one. Inactive coordinates and repeated columns
   require separate arguments. The syndrome count allows two or three
   farthest cosets on $J_p$. With distinct columns, the full support
   condition and absence of pairs force the shortened array to avoid
   its Gram image. The signed restrictions count absolute mass through
   cancellations. At cost at most sixteen they force the defect to
   vanish. The incidence argument eliminates the other shortenings
   before the two exceptional graphs are reconstructed. The distance
   and the shadow congruence are verified in both directions.
6. **Minimum distance (§6).** The cap assumption is used on the original
   columns. Chosen representatives differ from their projected values
   by earlier pivots. For two occupied blocks the largest probability
   before choosing lifts is $25/112$. With no dependence below even
   size $a$, the first $\min(r,a-2)$ drops have size one. At the last
   of these steps a projected triangle has negative sign product,
   so the terms cannot cancel. The stronger additive assertion for a
   code uses a nonzero word of the shortened dual.
7. **Root frames (§7 and Appendix D).** The normalization is
   $s(L)=2s(C)$ and $\det L=2^q$. Each pair yields two unit lines.
   A frame extends across six missing directions. The example in rank
   fifteen shows the limit for extension. The rank inequality through
   thirteen missing directions uses a different argument. Both
   discriminant gluings are along graphs with primitive sections.
   The harmonic identity uses the shadow translate by half a
   characteristic vector. The trace recovers the scalar count. In the
   rank-seven perpendicular case the characteristic congruence excludes
   numerical equality. No claim is made that thirteen is optimal.
8. **Attainable parameters (§8).** A basis modulo the residual span
   bounds the rank drop by $qB-(q-1)N$, counting repeated columns.
   The floor sums bound each successive residual length from below.
   Taking the smallest possible lengths gives nonnegative multiplicities
   for the simplex construction, even when the last nonzero residual
   weight falls short of its floor bound. A common flag realizes the supports attached to a list. A
   list need only meet all given upper bounds. It need not realize a
   prescribed profile exactly. At maximum dimension each step is
   sharp for every maximum word. Pairwise independence separates
   the lifts. Two-coordinate changes rule out multiple assignments
   in binary except in the branch $B=r$, where odd circuits occur.
9. **Fixed Gram rank (Appendix E).** The proof maximizes the difference
   span within the connected component of a specified triangle. This
   local choice was made explicit after review. Switching a pivot in
   the four-circuit case treats both the full and the six-point
   three-space. At five and six, after the initial prescriptions every
   projected triangle is isolated. The final bias argument uses a
   satisfied basis and treats the dual-containing case separately.
   The construction accounts for both parity exceptions, empty
   residual rank and the two corrections in the middle range.
   The supporting equalities determine their systems up to basis
   change and character twist. General minimizers need not be unique.
10. **First larger support (Appendix F).** The projection counts the
    excess twice downstairs and once in the fibers. For a unique short
    part the induction also excludes a coloring at the first positive
    gap. In the signed case the shear on a nonlinear lift changes
    its labels. The accompanying character twist changes the signs,
    leaving one negative coefficient at the displaced point. One common
    label can then cancel. Positive coefficients retain both copies. The case $e=2$, $r=2t+1$
    with distinct columns requires its own bound.
11. **Affine systems (Appendix G).** The two possible orders of
    restriction give the same centered tables on the common slice.
    The residual minimum may be strictly larger than the global
    minimum. The proof uses $E'\le E-e$ and appends zero parts.
    A ternary example checks this distinction. The equality proof
    separates ranks below $2E$ from the higher ranks. The gap argument
    distinguishes the number of active directions from length with
    multiplicity, in particular over the fields of three and four
    elements and for projective codes of excess two.
12. **Excess two (Appendix H).** Orthogonal centered functions recover
    the law from all its marginals. A missing point ensures that
    the minimum is exactly $-2$. Passing to the affine span removes
    constant evaluations. The exceptional lists give one family over
    the field of four elements, four ternary configurations and three
    binary configurations. The orbit count removes the duplicate
    description of two intersecting binary lines. An independent
    enumeration gave 13, 12, 11 and 5 orbits for the respective
    pairs $(q,r)=(2,4),(3,3),(4,3),(5,2)$.

## Formal and finite verification

The [Lean guide](../../lean/FJ/CodingTheory/BinaryShadows/README.md)
lists the exact scope. Theorems A and B including both equality cases
and the full-frame lattice inequality are unconditional. Lean 4.33.0
built 32 modules with warnings as errors. Fresh kernel replay passed.
The axiom traversal for 2,200 declarations found only `propext`,
`Classical.choice` and `Quot.sound`. In particular the Gram lemma in
Lean proves $8r+2g\le |A|+17E$ and characterizes equality. The stronger
parity and support formulas are proved only in the paper.

* [characters.py](checks/characters.py) checks all 177,232 normalized
  unit sign systems through rank four, 180 seeded integer arrays and
  the first three sums of rank-four simplex blocks.
* [golay.py](checks/golay.py) enumerates the isometries, all 2,048
  words, shadow words and cosets, and all 276 coordinate pairs of the
  doubly even extension. The coset counts by distance are
  $1,22,231,770,770,231,22,1$.
* [self_orthogonal.py](checks/self_orthogonal.py) checks all labeled
  self-orthogonal codes through length nine, including the zero code.
* [gaps.py](checks/gaps.py) constructs both exceptional codes. It
  enumerates all $2^{21}$ syndromes of the length-42 code and finds
  53,760 minimum shadow words. It also checks 4,095 nonzero forms in
  the excluded rank-five configuration, all 22 Golay shortenings
  and triplings, and the family $J_p$ for $2\le p\le13$.
* [refinements.py](checks/refinements.py) counts 1,451,520 orthogonal
  matrices in dimension seven, reconstructs the five-cycle example,
  and checks the probability bounds and the cap inequality through rank five.
* [frames.py](checks/frames.py) checks the rank and discriminant
  restrictions and all 256, 4,096 and 16,384 classes modulo twice the
  three auxiliary lattices.
* [gram.py](checks/gram.py) checks the rational estimates and 1,588
  explicit minimizers through rank eleven. It tests both supporting
  equalities on 242,040 signed arrays. A separate review also checked
  the construction parameters symbolically for 82,647 feasible triples.
* [isolation.py](checks/isolation.py) rules out 230,230 candidates at
  the first excluded size in rank five. It checks all 40 surviving
  fixed-basis examples at the next size and the exceptional sign lifts
  and intersections in Appendix F.
* [anticodes.py](checks/anticodes.py) tests 41,534 lists of simplex
  dimensions through length 100 over nine fields. It compares all
  subcode support maxima for 155,506 systematic generator multisets
  over the fields of two, three and five elements. It also checks
  every odd lift in two binary configurations.
* [qary.py](checks/qary.py) tests 815,892 spanning rank-two tables
  and checks the laws at excess two in these ranges. It checks all
  spanning projective sets in rank three over the fields of three
  and four elements, the exceptional laws and the counts for pairs
  of affine spaces through rank twelve.

The programs use exact arithmetic. None supplies a hypothesis of the
proof. The [transcript](CHECKS.txt) agrees on Python 3.10.19 and 3.14.4.
Two clean TeX Live 2026 builds gave identical 64-page PDFs with no final
LaTeX or BibTeX warnings or bad boxes. All pages were rendered for
inspection. The release check verified 100 label destinations, 310
link annotations and 22 distinct external URLs.

## Attribution

The comparisons use [Elkies, Theorem 1A and (10)](https://arxiv.org/abs/math/9906086),
[Bachoc and Gaborit, Theorem 5.2 and Corollary 5.3](https://www.math.u-bordeaux.fr/~cbachocb/articles/shadow.pdf)
and [Chen, Theorem 10.1](https://hexagonmath.org/pdf/2612.00122v1).
The length-42 and length-44 comparisons retain the minimum-distance
and extremality hypotheses. The projection and elimination arguments
credit [Crowston, Gutin, Jones, Kim and Ruzsa](https://arxiv.org/abs/1002.0286v2)
and Nelson and Norin. [Ozeki](https://doi.org/10.1109/18.979332)
studied complete coset weight distributions in length 22.
[Pache](https://doi.org/10.1142/S0218196705002797) gives context for
harmonic theta series of unimodular lattices.

The length inequality in §8 follows from [Cohen, Encheva and
Schaathun, Proposition 17](https://www.researchgate.net/publication/283343398_On_separating_codes).
The comparisons include the weighted Hamada bound in
[Ward, Theorem 4.1](https://doi.org/10.1142/9789812772022_0003),
the support partition of [Zhang, Chen, Lin and Liu, Lemmas 3.1–3.3](https://arxiv.org/abs/2511.02519v1)
and the residual estimates in [Deng, Lemmas 4.4 and 4.5](https://arxiv.org/abs/2608.04495v2).
The upper endpoint for dimension uses a bound on the rank lost in
each residual. The paper records overlaps with the decompositions
of [Landjev and Storme](https://doi.org/10.1007/s10623-007-9093-2)
and [De Beule, Metsch and Storme](https://doi.org/10.3934/amc.2008.2.261).
The binary code case of excess two was classified by
[Pongrácz](https://doi.org/10.1137/19M1288498). The binary law
argument also describes the connection to [Kiermaier and Kurz](https://doi.org/10.1109/TIT.2023.3239582).
The literature checks do not establish priority.
