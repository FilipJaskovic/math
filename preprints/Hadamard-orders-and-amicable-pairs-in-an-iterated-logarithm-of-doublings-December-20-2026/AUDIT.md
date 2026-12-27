# Audit of Hadamard orders and amicable pairs

26 December 2026 · [Paper](hadamard-orders-and-amicable-pairs.pdf) · [Reproduction commands](README.md#build-and-verify) · [Lean theorem guide](../../lean/FJ/Combinatorics/HadamardOrders/README.md)

Separate Codex reviews covered the packet algebra, the analytic estimates,
the counting argument and the two constructions with several lengths.
They also checked the theorem statements against their inputs and the
Lean statements against the mathematics. The reviews were AI-assisted.
This record does not claim human peer review.

Theorems A and B concern **orders with a prescribed odd part**. They
allow the auxiliary lengths to vary. Theorems C and D concern **exact
packet lengths**. The first pair of theorems requires only the
almost-everywhere part of Theorem C for large inputs. The lower bounds
in Theorem D concern the specified derivation rules.

## Packets and counting, Sections 2–6

* [Rules](build/sections/packets.tex). Transposition before Walsh
  expansion makes column support sufficient for both evaluations.
  The product has one intermediate colour at each exponent. Reflection
  in an insertion fixes the middle interval as a set. In the paired
  step the missing exponent is $2a$. At fixed new colour, changing the
  pair bit also flips the old colour. This preserves pairing for the
  next step. A cycle of length $2a+1$ separates all time differences
  in the reverse Gram identity.
* [Distributions](build/sections/laws.tex) and [moments](build/sections/sieve.tex).
  The factorization count uses labelled primes with multiplicity.
  The hybrid sieve includes conductor one. The masked moment charges
  every possible squarefree divisor before summation. The cutoff is
  below half the number of draws, and $\log P=o(\sqrt r)$ at both scales.
* [Recursion](build/sections/recursion.tex) and [centering](build/sections/centering.tex).
  The Gauss bound allows imprimitive characters. The grouped upper
  and lower sieves have support exponent at most $804\kappa<\Delta$.
  The two branches cancel at conductor three after separate conditioning.
  Atom losses sum over distinct recursion depths. Large powers of two
  require the primitive local component. Small powers use the residues
  $1,3,5$. The final mixture is centred in the logarithmic variable.
* [Binary digits](build/sections/digits.tex). Both precision schedules
  leave the required powers of two available, including branches already
  at the desired precision. The last sieve treats primes dividing $A$
  and $1+A$ separately. Further exclusions at primes dividing $m$ cost
  less than the surviving mass, giving control of $(b,m)$ and $\tau(b)$.
* [Minor arcs](build/sections/circle.tex) and [characters](build/sections/characters.tex).
  A strict half-open interval estimate handles the boundary of the
  major arcs. Case I gives a pointwise bound, case II a square sum.
  Fixing successive gcds separates the restrictions on the draws.
  In case II one retains the loss $D_{\ast}=d_2$ with
  $D_{\ast}\cdot\mathrm{lcm}(f_2,f_3)\le q$. When $D_{\ast}$ and $(q,n)$ are
  large, their common part has only large prime factors. Counting its
  multiples gives the denominator saving.
* [Major arcs](build/sections/principal.tex) and [recovery](build/sections/recovery.tex).
  The numerator sum precedes absolute values. The checks covered the
  logarithmic Jacobian, uniform oscillatory estimate, Gaussian mass,
  positive real densities and Euler factors at two and at primes dividing
  $b$. The union bound has room since $\delta/2-10^{-28}>10^{-12}$.
  Even inputs cost a convergent geometric sum. The remainder in $8h+a$
  takes the values one through eight. [Recovery.lean](../../lean/FJ/Combinatorics/HadamardOrders/Recovery.lean)
  checks the costs $3u+4$ and $2u+5$ given the four input derivations
  and the bounds on powers of two.
* [Counting](build/sections/counting.tex). Flattening products into a
  multiplicative semigroup allows coincidences. Each arity has a bounded
  number of fixed functions. The extreme terms suffice for staircase
  sums, including those used at intermediate steps. The finite start
  uses $4A_{\rm old}/s$ for an equal split. At the second threshold,
  a large input of height $a=j-q$ with $1\le q\le r$ uses stage
  $t=r-q$. Then $a-t=j-r$ and $j_t-t=a-r$. The other height is at
  most $h-a$. The checks include the boundary $w-u=2$, the factor
  $w2^w$ for excess powers and the simulation cost $2w-1$.

## Ordinary and symmetric orders, Sections 7–10

* [Single packet](build/sections/symmetric.tex). The two expansions
  use both support conditions. The constant term exchanges the expansions,
  whose masks have zero pairwise products without transposition. The
  two Grams contribute $32hqI$ and the constant term adds $16qI$.
  This yields order $8w(2h+1)$ for $w=2q$.
* [Five lengths](build/sections/bands.tex). The directions are fixed
  and the constant terms are $O(n)$ as permitted in
  [Tao and Teräväinen, Theorem 1.6](https://arxiv.org/pdf/2107.02158v4#page=5).
  One extra doubling removes the possible obstruction at three. The test
  line at five leaves at most three forbidden values. The determinants
  of the directions give uniform local estimates. Each length has $O(n)$
  preimages, so the total exclusion is $O(n^{2-\rho})$.
* [Windows](build/sections/windows.tex). The checks covered both
  overlap triangles, the two residual cycles and the two balances.
  Simultaneous reversal makes the first start $y-T$ modulo $4f$.
  The cuts are homogeneous. Rounding restores source totals before
  unit transfers correct target totals. Replication separates both
  cycles of a group. The offsets prevent repeated columns.
* [Refinement and decomposition](build/sections/designs.tex). The
  review found that different original squares can have the same
  target assignment. The proof now cuts at the original group boundaries
  on **both axes**, adds the row and column cuts and refines identified
  stretches simultaneously. Incidences seven and ten occur in every
  type. Coefficients are compared on an open cone before imposing
  primality. For [Keevash, Theorems 3.2 and 3.3](https://arxiv.org/pdf/1807.05770v2#page=7)
  the class ratios are fixed before increasing the graph size, and
  the number of copies is fixed before $m$ grows.
* [Diagonal labels](build/sections/diagonal.tex). Conjugation reverses
  the signed shift. The compensating shift restores the same band
  support, while the signs can differ. The two expansions give $w_0=32k$
  and $w=256k$. The loop placements use unique nonzero differences of
  shifts. Removing them leaves ordered counts $(h^2-hp)w_iw_j$ and
  removes bounded degree. Halving internal edge counts on both sides
  preserves the multiplier. A Walsh matrix handles odd part one.

## Amicable pairs, Sections 11–15

* [Scalar construction](build/sections/amicable.tex) and [tournament transfer](build/sections/transfer.tex).
  The two halves of a dyadic interval have scalar energy together.
  A singleton uses one word and the empty family gives order one.
  The two frames at order 32 can differ, and block orientations can
  vary. A bit multiplies the inner dimension by 32 and the squared
  norm by 16, giving $2^b h\cdot16^b=32^b h$. The checks include
  $b=0$, $h=0$ and the sign of the right frame.
* [Triangular support](build/sections/triangular.tex). The order of
  internal bits must work at all times. Putting the first tensor colour
  before both lists of internal bits corrects the indexing in the
  finite insertion test at lengths 7 and 11. The induction includes
  reflected blocks, pairing and the centre. Two one-sided changes of
  basis divide the support and the two-sided change preserves it.
  The internal order after $b-1$ steps is $2\cdot16^{b-1}$. The final
  exponent is $4b+6$. The general transfer costs $5b+4$. The minimum
  applies to derivations under Section 2.4, excluding the additional
  counting operations of Section 6.1.
* [Orientation](build/sections/opposite.tex) and [characters](build/sections/quartic.tex).
  The sign ratio is constant throughout each permutation at fixed
  vertices and labels. The permutations in opposite blocks can differ.
  Transposition exchanges the selected labels using both Gram identities.
  The ratio permutation fixes zero and infinity. Each wrap contributes
  one inverse character. The antilinear adjoint uses the transpose of
  the complex matrix. The two complementary projections preserve the
  absolute values of the real components. The sign $(-1)^s$ on the
  lower transpose reverses the relative sign.
* [Seven lengths](build/sections/seven.tex). The two lists of $1+c_y$
  are disjoint modulo 8191 in each residue case. The checks include
  the progressions at two, the three small odd primes and the direction
  determinants. Alternating the segment lengths handles odd $R_y$.
  Unit transfers give integral arc solutions. Integral null vectors
  need only span the real kernel. The lattice basis in the open cone
  avoids divisibility loss. The projection of the box onto the two prime
  parameters leaves independent intervals for all remaining choices.
* [Assembly](build/sections/names.tex). The four pools allow four names
  to be reserved even at 231 incidences. Each name uses one common
  order throughout a placement. This omits exactly the matching of equal
  vertices. A single role change transfers $ce_x$ incidences. A mixed
  change gives a four-cycle with coefficient $c$, while the singleton
  test uses a unit difference. Density of dyadics is applied only after
  solving the equalities. There are $B$ loops at each name in the
  distinguished union. Deleting its placements leaves $h^2-hp_0$
  ordered edges per pair of names and removes bounded degree.
  For each of the four values of $q$, we make all graph choices
  before taking $m$ large.

## Local lower bounds

[Appendix A](build/sections/minimum.tex) concerns the four masks of
Lemma 11.5. Even intersections of row supports allow the parity argument
to be repeated and force $16\mid d$. At $d=16$ the search uses
$Z=2(P_0-P_1)$ without assuming $X$ integral. The [exhaustive check](checks/least.py)
reduces 38 normalized skew matrices to one up to sign and signed
permutation and enumerates 5,292 choices of $Z$ up to sign in 31 classes.
Every compatibility graph admits a colouring with at most 13 colours.
A solution would require a clique of size 16. Independent enumerations
recovered the same candidates and checked the 9,957,328 unordered
pairs across the 31 graphs. This computer-assisted step is outside Lean.

[Appendix B](build/sections/growth-minimum.tex) proves the outer order
bound on paper. The Gram of the first part is $r$ times a projection
of even rank $r/2$. A maximal principal minor at an odd prime dividing
$r-1$ to odd order gives $8\mid r$. Both possible cubic complements
at order eight contradict the sign or frame conditions. The order-16
construction attains the bound for this splitting. Neither appendix
asserts a lower bound for arbitrary Hadamard constructions.

## Verification

* The [Lean audit](../../lean/tools/Audit.lean) checks 4,521 local logical
  declarations in 114 proof modules and [Main.lean](../../lean/FJ/Combinatorics/HadamardOrders/Main.lean).
  The only reachable axioms are `propext`, `Classical.choice` and
  `Quot.sound`. A clean Lean 4.33.0 build with warnings as errors and
  `leanchecker --fresh` passed. The [order theorems](../../lean/FJ/Combinatorics/HadamardOrders/PrimePorts.lean)
  take the specified primes, packet derivations and partitions.
  The [guide](../../lean/FJ/Combinatorics/HadamardOrders/README.md)
  details the formal and paper-proved hypotheses.
* The [full suite](checks/check.py) passed. The [two-frame](checks/transfer.py)
  and [triangular](checks/triangular.py) checks compared 9,216 and
  5,120 entries with Lean. At order 512 they tested all 256 ordered
  products via their factors and all eight triangular graphs at every
  position. Independent checks included direct full-row products and
  a mixed-orientation pair of order 4,608.
* [Packets](checks/packets.py), [symmetric matrices](checks/symmetric.py)
  and [arithmetic](checks/arithmetic.py) cover coefficient Grams, cyclic
  evaluations, the 192 mask products, all Laurent lags and row pairs up
  to symmetric order 1,728, and finite examples of the sieve, local
  factors, digit and counting arguments.
* [Windows](checks/bands.py) tested 190 configurations and 176,400 arc
  forms. The [Paley check](checks/paley.py) included all 33,550,336
  distinct row pairs at order 8,192. The [quartic check](checks/quartic.py)
  compared every row pair, mask and relative sign at orders 3,072 and
  6,144. The [period check](checks/quartic_routes.py) verified 506
  alternating partitions and 28 example primes by trial division.
  The [graph model](checks/names.py) checked 22,528 atoms and 22 loop
  placements. These are finite checks of the constructions.
* A clean LaTeX and BibTeX build gave no warnings, unresolved references
  or overfull or underfull boxes. The rendered pages were inspected,
  including the four tables of matrix data.

## Attribution

The [introduction](build/sections/introduction.tex) distinguishes
[Seberry's question](https://documents.uow.edu.au/~jennie/WEBPDF/066_1978.pdf)
and [Problem 2 of the survey](https://arxiv.org/pdf/2612.12658v1#page=10)
from the quantitative bounds. [Verma, Theorem 1.1](https://arxiv.org/pdf/2612.27940v1#page=2)
already proves the amicable conclusion with the full binary threshold.
Section 11 credits Verma's scalar construction and Wallis's product.
The [bibliography](build/references.bib) records the contributions of
Craigen and others on logarithmic bounds, [Kolpakov's rules](https://hexagonmath.org/pdf/2612.00445v3)
and [Kline's use of Dirichlet GRH](https://hexagonmath.org/pdf/2612.00583v1).
[Alpöge](https://alpo.ge/remark.pdf) proved Dirichlet GRH in Lean with Claude.
[Sutherland's verification record](https://math.mit.edu/~drew/grh/) includes
the statements for all Dirichlet characters and for primitive characters.
[Miyamoto's constructions](https://doi.org/10.1016/0097-3165(91)90008-5)
are credited in the acknowledgements. The symmetric transfer in Section 7 also appears in
[Ŋeul ∿ Siora VI, Theorem A](https://zenodo.org/records/25424272/files/Ngeul_Siora_VI_Symmetric_Hadamard.pdf#page=2).
Equation (6) on p. 6 adds three to the log-width of an exact packet of
length $h$ to give a symmetric exponent at $v=2h+1$. This gives the bound
$O(3^{\ell(v)})$ recorded there with Kolpakov’s packets and
$O(2^{\ell(v)})$ with [Kline’s exact-length estimate, §4](https://hexagonmath.org/pdf/2612.00583v1#page=5).

[Young, Theorems 1.1 and 2.1 and Lemma 4.1](https://hexagonmath.org/pdf/2612.06253v1)
give coefficient three for ordinary and symmetric orders and exact packets,
including the paired shift. [Puniru, working paper A, Parts I and IV](https://github.com/Puniru01/aim-026-hadamard/blob/v1.0/papers/prescribed-odd-part/paper.tex)
gives iterated-logarithm bounds for packets and amicable pairs, using a
full sign polynomial for the latter. The comparisons refer to the cited
versions. No priority claim is inferred from the literature search.
