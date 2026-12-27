# Partial Hadamard matrices and self-dual codes

[Paper](../../../../preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/) · [Entry point](Main.lean) · [Catalogue](../../../formalization.yaml)

This is a partial formalization in the namespace
`FJ.Combinatorics.PartialHadamards`. A code is represented by its
integral preimage. Rows are counted up to sign. Write $n=4m$, $t$ for
the counted lines, $r=n-t$ and $d$ for the deficit of the code.

## Statements without analytic hypotheses

* [Code](Code.lean) and [CodeRows](CodeRows.lean) prove the modular
  duality and extension arguments. A normalized partial matrix extends
  to a self-dual code for odd $m$.
  [CodeOptimaBasic](CodeOptimaBasic.lean) identifies the minimum missing
  count with $n-R(n)$ and proves `optimum_lower` for odd $m\ge3$.
* [ProductBound](ProductBound.lean) proves $8d\le r$, the product
  criterion for equality, maximality there and the exclusion of
  $r=8d+1$ for odd $m\ge3$. [ProductWalsh](ProductWalsh.lean) realizes
  lower equality. [ProductExamples](ProductExamples.lean) proves that
  the attainable counts at $m=2d+1$ for $d\ge2$ are exactly $1,2,4$.
* [Signs](Signs.lean) and [Recognize](Recognize.lean) relate the code to
  the lattice in scaled integer coordinates, including its units,
  characteristic minimum, indices and the row-loss estimate.
* [Paths](Paths.lean) includes the prime-index moves, cyclic lifts and
  shortest paths. In [PathsFlags](PathsFlags.lean),
  `ModCode.geodesic_flag_bijection` identifies unrestricted shortest
  routes with flags for all self-dual codes containing the all-ones
  vector. `ModCode.ordered_geodesic` allows every order of the prime
  factors. For balanced signs $x$, the path modules test $x\in E$
  directly. This agrees with the paper's test $(\mathbf 1+x)/2\in E$
  for odd $m$, when $2$ is invertible. Thus the criteria for retaining
  rows and for positive moves apply to the paper's rows for odd $m$.
  The even-modulus fixed-code bounds below use the incidence test.
* At width 28 the [Paley frame](PaleyFrame.lean) has five counted lines
  and deficit one. The complete code has
  [index](PaleyIndex.lean) $7^3$. [Paley](Paley.lean) proves this lower
  bound for every complete target, even allowing lost rows. The
  rank-one gain bound is in the frame module.
* [TwentyCode](TwentyCode.lean), [TwentyMinimum](TwentyMinimum.lean)
  and [TwentyLetters](TwentyLetters.lean) verify the initial width-20
  code, the minimum, deficit and the encoding of the signs.

## Where the rank theorem is used

[Main](Main.lean) applies the [lattice rank theorem](../../Lattices/LongShadows/Rank.lean)
with its explicit `IntLattice.ThetaBound` hypothesis. For odd $m\ge3$
the results are `ModCode.IsCode.row_bounds` and `ModCode.IsCode.row_eq`.
They give $8d\le r\le23d$ and the lattice characterization of upper
equality. With the same hypothesis [CodeOptima](CodeOptima.lean) proves

$$8d_{\ast}(m)\le4m-R(4m)\le23d_{\ast}(m)$$

and the completion criterion for prescribed rows.
[CodeSeven](CodeSeven.lean) proves completion through seven missing
rows for odd $m\ge3$. The proof in Lean uses the rank theorem.

[Even](Even.lean) and `ModCode.IsAdmissible.row_bounds` cover the
fixed-code bound for every positive modulus using half-rows and the
Type II condition when $m$ is even. The extension and optimization
over even moduli are proved in the paper only.

## Construction lemmas and limits

Other modules include [finite fields](FiniteField.lean), the
[affine counting argument](AffineCount.lean) for compatible classes,
[outer products](Outer.lean), [design recursions](DesignArray.lean),
[localization](Separation.lean), [recovery](RecoveryCost.lean) and
[rank calculations](Base.lean). These results retain their stated
incidence, design and independence hypotheses. They do not prove
every family or the full global profile.

[Local.rank_two](Local.lean) takes the two finite tests packaged in
`PlaneChecks` as hypotheses. The concrete plane checks, the endpoint
and path enumerations, and the large rank certificates are verified
separately by the [Python programs](../../../../preprints/Completing-partial-Hadamard-matrices-via-self-dual-codes-December-22-2026/checks/).
Further counting and near-completion results in the paper remain
outside the formalization.

## Verification

From the repository root, run

```sh
./lean/check.sh --replay FJ.Combinatorics.PartialHadamards
```

The isolated Lean 4.33.0 build covers all 144 project modules. The audit
checks 12,012 declarations across 301 modules including dependencies.
Fresh replay passed. The reachable axioms are `propext`,
`Classical.choice` and `Quot.sound`. Explicit hypotheses remain visible
in the theorem types.
