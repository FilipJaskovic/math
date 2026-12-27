# Formal verification of the matrix constructions

Filip Jaškovič · 26 December 2026

[Paper](../../../../preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/hadamard-orders-and-amicable-pairs.pdf) · [Verification in the paper](../../../../preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/build/sections/verification.tex) · [Audit](../../../../preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/AUDIT.md)

The [entry point](Main.lean) imports the 114 proof modules through
[Theorems.lean](Theorems.lean). The only external dependencies of the proofs
are `Init` and `Std` from the pinned [Lean 4.33.0 toolchain](../../../lean-toolchain).
Run the following from the repository root.

```sh
./lean/check.sh --replay FJ.Combinatorics.HadamardOrders
```

The [checker](../../../check.sh) builds in an isolated directory with warnings
as errors, runs the [declaration audit](../../../tools/Audit.lean) and replays
the entry point and its imports with `leanchecker --fresh`.

## What the formalization proves

The construction in Theorems A and B separates into a choice of lengths
and a matrix construction. Lean checks the matrix construction, including
the finite fields, the local matrices and their assembly. The paper proves
that the prime, packet and graph hypotheses can be met simultaneously.
In [PrimePorts.lean](PrimePorts.lean) the common input log-width is $B\ge1$
and $2^k$ is the number of copies.

* `Skew.Band.prime_orders` assumes $m>0$, $n=2^jm$ and a partition
  of the complete ordered square on $2^k n$ sites. Each piece must
  have one of the two `PrimePort` masks, with $n=L+r$, $r\le L$,
  a prime $2L-1\equiv3\bmod 4$ and a derivation of length $r$
  at cost $B$. The conclusion gives symmetric and ordinary Hadamard
  matrices of order $2^t m$ for every $t\ge B+2k+j+8$.
* `Skew.Fitting.prime_pairs` assumes odd $v>1$ and a partition on $2^k$
  copies of each vertex, covering precisely pairs over distinct vertices.
  Each piece has one of the two `PrimePiece` layouts, with
  $v=(2d+1)L+r$, $r\le L$, a prime $L-1\equiv5\bmod 8$ and a
  derivation of length $r$ at cost $B$. It gives an amicable pair of
  order $2^t v$ for every $t\ge4B+10k+35$.

Neither implication assumes matrices, characters or incidence counts.
The predicates `showsMask` and `layoutIs` require identifications with the
stated local graphs. The bounds on $B,j,k$ as functions of the target
come from the paper.

## Single packets and binary constructions

[Skew.lean](Skew.lean) defines `Amicable N` by integer entries on
`Fin N × Fin N`. Both matrices have signs everywhere. The equations are
$H+H^\top=2I$, $D=D^\top$, $HH^\top=DD^\top=NI$ and $HD^\top=DH^\top$.
Every dot product is a sum over `List.finRange N`. The analogous predicate
`Hadamard N` is in [Ordinary.lean](Ordinary.lean).

| Theorem in namespace `Skew` | Content |
| --- | --- |
| [all_larger](Doubling.lean) | For odd $v$ and $t\ge 2(v-1)$, an amicable pair exists at order $2^t v$. |
| [binary_bound](Binary.lean), [odd_binary](Theorems.lean) | For $v=2h+1$ it suffices that $t\ge 8s_2(h)-4(h\bmod 2)$. This includes $h=0$. |
| [tournament_transfer](Transfer.lean) | A $2^B$ by $2^B$ array of signed tournaments of order $v=2h+1$ with row Gram $2^B h I$ gives a pair at exponent $5B+4$. Here $B=0$ is allowed. |
| [Packet.Full.symmetric](Symmetric.lean), [Derives.symmetric](Symmetric.lean) | A packet with both support conditions at log-width $B$ gives a symmetric matrix at order $2^{B+3}(2h+1)$. This applies to every derivation. |
| [packet_bound](Theorems.lean) | For $B,h\ge1$, an exact packet gives an ordinary matrix of order $2^B h$ and an amicable pair of order $2^t(2h+1)$ for every $t\ge5B+4$. |
| [Derives.triangular](TriStep.lean) | Each derivation admits a realization of the same cost whose four colour blocks have triangular support at every time. |
| [Packet.triangular_amicable](TriTransfer.lean), [Derives.amicable](TriTransfer.lean) | A triangular packet gives a pair at exponent $4B+6$. For a derivation it suffices to take $t\ge\min(5B+4,4B+6)$. |

The binary threshold, including $h=0$, all larger exponents and the
amicable conclusion, is also [Harshit Verma, Theorem 1.1](https://arxiv.org/abs/2612.27940v1).
The files here give a separate verification of that bound.

In [Packet.lean](Packet.lean), `Packet b h` counts the bits **after** the
colour. Its log-width is $B=b+1$. The hypothesis in `packet_bound` uses just the
column support condition. At each time and in each column, precisely one
row of each colour carries a sign, with zeros elsewhere. The Laurent
identity $V^*V=2hI$ is tested against every integer-valued function $\varphi$
on the exponents. A term with times $r,s$ contributes its product of
entries times $\varphi(s-r)$. Point indicators detect individual
coefficients, and linearity gives the converse. The theorem assumes
positive length to exclude an empty ordinary matrix.

## Packet rules and arithmetic recovery

[Rules.lean](Rules.lean) defines `Derives p u a` for full log-width $u$
and exact length $a$. The flag `true` requires pairing. The flag `false`
places no additional pairing requirement on the realization. The rules are the seed, widening, product,
insertion, making two paired copies, forgetting the pairing and the step
$a\mapsto4a+1$. The last step preserves pairing and adds one to $u$.
The theorem `Derives.sound` realizes each derivation by an actual packet.
[Derives.matrices](Theorems.lean) gives all three matrix conclusions
directly from that derivation, with the stronger exponent for pairs.
These are the paired rules defining $\mathcal S^{(1)}_w$ in Section 2.4.
The enlarged rules of Section 6.1 serve only for counting.

[Recovery.lean](Recovery.lean) assumes derivations for lengths
$2b,2^iW,2^jU,2^lV$ at a common cost $u$. Put $R=k+1$, $c=2^d$ and
suppose $i\le k$.

* `Derives.three` uses $m=b(1+2^RW)+2^RU+2^RcV$ with
  $j\le k+2$, $l\le k+2+d$. It gives length $4m$ at cost $3u+4$.
* `Derives.two` uses $m=b(1+2^RW)+2^RcU(1+2V)$ with
  $j+l+1\le k+2+d$. It gives length $4m$ at cost $2u+5$.
* `Derives.exact_length` takes any derivation of length $4m$ and
  gives length $8m+a$ for $1\le a\le8$ at nine extra units of cost.

These are implications with explicit arithmetic hypotheses. No analytic
assertion is used as an axiom.

## Proof map for packets and local matrices

* [Matrix](Matrix.lean), [Algebra](Algebra.lean), [Cycle](Cycle.lean)
  and [Support](Support.lean) give the integer matrix and shift identities.
  [Seed](Seed.lean) and [Bit](Bit.lean) use row masks with column zero
  in the low bit. The latter records the eight expanded matrices of order
  32. The kernel checks their entries, supports and products directly.
  [The finite check](../../../../preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/checks/transfer.py) compares these data with the
  defining formulas and printed tables. [Split](Split.lean) proves the
  identities for the two complementary parts of the seed.
* [Construction](Construction.lean) inserts individual shifts.
  [Skew](Skew.lean) relabels a tensor index set by its exhaustive enumeration.
  [Doubling](Doubling.lean) recovers the skew part of a given pair and
  constructs a new pair of twice the order.
* [Golay](Golay.lean) builds complementary words on dyadic intervals.
  [Words](Words.lean) and [Complement](Complement.lean) track the two
  matrix squares through two insertions before requiring scalar energy.
  [Binary](Binary.lean) assembles intervals by the bits of $h$.
* [Gram](Gram.lean) reverses a square Gram identity by a trace argument.
  [Selector](Selector.lean), [Tournament](Tournament.lean) and
  [Transfer](Transfer.lean) remove one block bit at a time, multiplying
  the inner dimension by 32 and the squared row norm by 16. The two
  frames on the row and column sides have the same vertex map. They
  may have different matrix entries. No common orientation is needed.
* [Slots](Slots.lean) and [Walsh](Walsh.lean) evaluate the transposed
  coefficients at consecutive shifts and expand the two colours.
  [Packet](Packet.lean) uses shifts $1,\ldots,h$ modulo $2h+1$.
  [Ordinary](Ordinary.lean) uses shifts $0,\ldots,h-1$ modulo $h$.
* [Correlation](Correlation.lean) reverses the Laurent Gram identity
  on a cycle long enough to distinguish all differences of times.
  [Spread](Spread.lean) leaves a hole at time $2a$.
  [Border](Border.lean) proves the Gram identity after filling that hole.
  [Matching](Matching.lean) checks the signed two-by-two permutations,
  including exact division by two. [Paired](Paired.lean) proves
  `paired_step` by changing the colour and checking both orientations.
* [Product](Product.lean) composes packets using the intermediate colour.
  [Widen](Widen.lean) defines `Packet.Full` by adding the row support
  condition, constructs paired copies and allows unequal input widths.
  [Intervals](Intervals.lean) and [Insert](Insert.lean) prove the
  reflection, support and Gram identities for length $2a+b$.
* [Triangular](Triangular.lean) describes a triangular permutation by a
  binary tree of translations. [TriProduct](TriProduct.lean) treats the
  seed, products and widening. [TriInsert](TriInsert.lean) puts the
  block bit and first tensor colour before the old internal bits.
  [LastBit](LastBit.lean) moves the last bit to the pairing position
  and back. [TriStep](TriStep.lean) proves that the paired operation
  preserves triangular support and realizes every derivation.
* [Masks](Masks.lean) and [MaskGram](MaskGram.lean) tensor the frames and
  contract the common column. [ColourMask](ColourMask.lean) treats the
  two colours. [Turn](Turn.lean) scales both changes of basis by
  $\sqrt 8$ and spells out the three resulting integer matrix equations.
  [Outer](Outer.lean) encodes the two outer changes of basis and their
  auxiliary matrices by octal digits, adding two to each entry and putting
  column zero in the low digit. [The finite check](../../../../preprints/Hadamard-orders-and-amicable-pairs-in-an-iterated-logarithm-of-doublings-December-20-2026/checks/triangular.py)
  compares their entries with the printed table and the defining formulas.
  [GrowthFrames](GrowthFrames.lean) joins two frames and transforms them.
  [GrowthGram](GrowthGram.lean) gives the product identities, and
  [GrowthSupport](GrowthSupport.lean) proves unique selection of the last
  bit and restores the three equations for the next step.
  [GrowthStart](GrowthStart.lean) gives the initial selector of order
  two. [Growth](Growth.lean) adds one bit at a time to obtain order and
  multiplier $2\cdot16^n$ for $n$ internal bits.
  [TriTransfer](TriTransfer.lean) applies the two selectors to the
  transpose of each coefficient, whose support is triangular by inversion.
* [Colour](Colour.lean) checks the eight signed masks by their bit
  formulas. [SymmetricBlocks](SymmetricBlocks.lean) proves both block
  Grams and uses both support conditions in the two Walsh expansions.
  [SymmetricSquare](SymmetricSquare.lean) contracts the Grams and proves
  the mixed terms vanish. [Symmetric](Symmetric.lean) puts the expansions
  on the positive shifts of the odd cycle and their transposes on the
  negative shifts. Its predicate `SymmetricHadamard` includes the sign,
  symmetry and row Gram equations on `Fin N`.
* [LocalFrames](LocalFrames.lean) checks the frame contraction and the
  signs for a partition by local weighing matrices. Symmetry follows
  when the inputs are symmetric and both frames agree.
* [BandWindows](BandWindows.lean) checks the two possible square
  memberships and both remaining bands at every row and column within
  the four-square configuration. Its theorem `window_balance` checks
  both coordinate identities and the total size as integer identities.
* [BandNorm](BandNorm.lean) supplies two-sided norms.
  [BandMasks](BandMasks.lean) verifies the four order-eight tables.
  [BandBasis](BandBasis.lean) proves that Walsh padding followed by
  conjugation selects a single signed entry at scale eight.
  [BandLabel](BandLabel.lean) proves the symmetric diagonal construction
  from full symmetric inputs and two matrices with the same mask,
  two-sided weights and the two intertwining identities.

## From primes to the conference matrices

The statements [Band.prime_orders and Fitting.prime_pairs](PrimePorts.lean)
take the geometric partitions described below and require a derivation
at log-width $B$ and a prime of the specified residue class for each piece.
Here `Prime p` means that $p>1$ and every divisor is $1$ or $p$.
The input contains no matrices or character functions.

* [RootBound](RootBound.lean) proves the root bound for a monic
  polynomial by successively dividing out its roots. [Orders](Orders.lean)
  and [Cyclic](Cyclic.lean) show that the nonzero elements of a finite
  commutative domain form a cyclic group.
* [PrimeField](PrimeField.lean), [QuadraticField](QuadraticField.lean)
  and [NormForm](NormForm.lean) build the field of order $p$ on
  `Fin p` and the quadratic extension by a nonsquare.
  [Frobenius](Frobenius.lean) factors $X^p-X$ into linear factors.
  Translating the roots proves $(z+a)^p=z^p+a$ for a base scalar $a$.
  On the trace-zero line, $z^2$ belongs to the base field, so
  $z^p=-z$ for $z$ outside the base field. This proves conjugation
  and the identity $\gamma^{p+1}=N(\gamma)$.
* [Lines](Lines.lean) proves that the powers from $0$ through $p$ of
  a primitive $\gamma$ represent every projective line exactly once.
  [RatioMap](RatioMap.lean) scales one coordinate relative to two
  prescribed lines. The induced permutation fixes both of them.
  [Characters](Characters.lean) constructs the multiplicative signs
  and the phases modulo four using the order of $N(\gamma)$.
* [Singer.binary_lines](BinaryLines.lean) constructs `Band.Projective`
  on $2L$ points for $p=2L-1\equiv3\bmod 4$.
  [Singer.quartic_lines](QuarticLines.lean) constructs
  `Quartic.CharacterData` for $p=L-1\equiv5\bmod 8$. In both
  statements primality and the indicated numerical conditions suffice.

## From a signed shift to a symmetric matrix

* [Paley](Paley.lean) takes the quadratic entries of the determinant
  matrix. Its hypotheses are skewness, the off-diagonal signs and,
  for each pair of distinct rows, a permutation negating the column
  products. Multiplication of the projective ratio by a nonsquare
  gives this permutation. [Conjugation](Conjugation.lean) specifies
  the two entry transformation laws under the shift and conjugation.
  On the representatives $\gamma^{2j+e}$ the latter sends $e=1$ to
  the reversed order with positive signs. For $e=0$ it fixes the
  origin and negates the other indices modulo $L$ with a minus sign.
  Lean derives the signed reversal and the full symmetric input.
* [Padding](Padding.lean), [Switch](Switch.lean) and
  [Reversal](Reversal.lean) prove the changes of basis and the
  intertwining relation. [DenseClock](DenseClock.lean) proves
  the band support and the Gram under the signed rotation.
  [Compatible](Compatible.lean) supplies all inputs of the
  symmetric diagonal label from the reversing matrix and a packet.
* [Twin](Twin.lean) pairs two ports by swapping the column groups,
  reversing the second port and placing the resulting matrix and
  its transpose between the sides. The predicate `Ports n b E`
  requires a packet derivation at log-width $b+1$, projective data
  at $2L$ points, $n=L+r$ and an identification of $E$ with one of
  the two masks. [Whole](Whole.lean) extends the matrices by zeros
  and assembles the partition. [Incidence](Incidence.lean) recovers
  the number of incident pieces by counting squares in a row.
* [Band.orders_at](Exponents.lean) takes a partition of the complete
  ordered square on $2^k n$ sites, where $n=2^j m$, $m>0$. At full
  input log-width $B=b+1$, it gives symmetric and ordinary matrices
  of order $2^t m$ for all $t\ge B+2k+j+8$.

## The seven lengths and the opposite signs

The proof modules split the reduction into two implications. A local
piece depends on a packet derivation and the field data. The final
assembly needs local pieces and a partition of the graph of sites.
The formalization does not assert existence of this partition.

* [Seven](Seven.lean) checks all four integer tables and the exact
  identities for the two window supplies and total length. It also
  excludes a nontrivial factorization of 8191. [Uneven](Uneven.lean)
  checks the alternating lengths in the four-square argument.
* [Cube](Cube.lean) constructs the three slot matrices by adding two
  bits at once. The two signs in each new skew sum are opposite.
  [QuarticGram](QuarticGram.lean) proves the two Gram identities and
  the change of basis using integer matrices with cleared denominators.
* [RealSigns](RealSigns.lean) uses real and imaginary coordinates.
  For a complex entry $(1+\mathrm i)\mathrm i^a$, the extra phase at
  real bits $u,v$ is $v-u$ for the linear map and $-u-v$ for the
  antilinear map. The kernel checks the products of all four phases,
  their conjugates by the site matrix and the signs. [Steps](Steps.lean)
  tests both wrap choices on each side of the rotation.
* [Conference](Conference.lean) assumes the phase symmetry and, for
  two distinct rows, a permutation of the columns fixing the two
  exceptional columns and adding two modulo four to every remaining
  phase difference. The projective ratio bijection in Section 13.3
  supplies this permutation by multiplying the ratio by a scalar with
  character $-1$. [Clock](Clock.lean) assumes the specified change
  in phase at a simultaneous one-step rotation. The shift and its
  transpose then commute with the local matrices.
* [Evaluation](Evaluation.lean) substitutes an arbitrary integer
  orthogonal shift into a packet. [Piece](Piece.lean) proves the
  resulting norm for both types of piece. [DiagonalSigns](DiagonalSigns.lean),
  [ClockPowers](ClockPowers.lean), [BandSigns](BandSigns.lean) and
  [PieceSigns](PieceSigns.lean) check the internal block structure
  and reversal of the relative sign.
* [Quartic.from_rules](Tiles.lean) gives both pieces for a derivation
  of length $r$ at log-width $n+1$ and the inputs above with $r\le L$.
  The conclusion `Tile` includes both two-sided Gram identities,
  support on every specified block, and one relative sign per
  triangular permutation. The graph uses the relation `covers`.
  The theorem `cycle_band` identifies its crossed part with the
  cyclic interval of width $r$. [BlockProduct](BlockProduct.lean)
  and [Numbering](Numbering.lean) handle block entries and bijections.
* [ReverseColour](ReverseColour.lean), [SwapSide](SwapSide.lean)
  and [Mirrors](Mirrors.lean) construct the selector interchanging
  labels on transposition. [Halves](Halves.lean) encodes the two
  half-sums without division. [Opposite.amicable](Opposite.lean) uses
  $2^{2p+1}$ labels and $b$ internal bits. Its output order is
  $16\cdot2^{10(p+1)}2^{4b+1}v=32(2w)^5 16^b v$, $w=2^{2p+1}$.
* [Extension](Extension.lean) and [Placements](Placements.lean)
  extend pieces by zeros along injections. [FrameChoice](FrameChoice.lean)
  takes a listing of the incident pieces by $k$-bit words at each site.
  [FrameSigns](FrameSigns.lean) and [Sewing](Sewing.lean) prove the
  frame and sign identities after reordering the coordinates.
  [Fitting.from_partition](Partition.lean) assumes $v=2h+1$,
  an edge partition on $2^k$ copies of each vertex omitting equal
  vertices, the indicated incidence listings, and a `Tile` of
  weight $32(v-1)$ for each piece. Its conclusion uses $p=k+2$ and
  $b=n+1$ in the preceding formula.
* [SparseIncidence](SparseIncidence.lean) derives the incident
  lists from the edge partition when $v>1$. The sum of squares in
  a row is $32(v-1)$ per incident piece and $32\cdot 2^k(v-1)$
  in total. [NamedPieces](NamedPieces.lean) numbers the slots by
  pairs of bits and builds both sorts of piece from `Roster`.
  The latter requires character and packet data and a bijection
  to the specified graph. [Fitting.pairs_at](Exponents.lean)
  reduces the hypotheses to odd $v>1$ and a partition by such
  pieces on $2^k$ copies per vertex. It constructs an amicable
  pair for all $t\ge4B+10k+35$ at full log-width $B=n+1$.

## Verification boundary

The audit treats every local logical declaration as a root, including private
auxiliaries. It excludes Lean's generated recursive runtime copies and
rejects user-defined unsafe and partial declarations. The 4,521 roots
in the 114 proof modules and their entry point reach only `propext`,
`Classical.choice` and `Quot.sound`. The audit program uses Lean's
environment API and lies outside the proof dependencies.

The analytic estimates and arithmetic existence statements, the
asymptotic packet bounds, the counting theorem, the simultaneous choice
of primes, the general window routing, the atom refinement and the graph
decompositions are proved on paper. For the direct symmetric transfer
Lean proves the matrix statement on the odd cycle at power-of-two widths.
The general Laurent polynomial identity and its extension to other widths
are proved on paper. The computations for local minimality in Appendix A
are separate from kernel replay.
