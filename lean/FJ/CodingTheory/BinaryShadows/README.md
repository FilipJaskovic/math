# Binary codes with long shadows

[Paper](../../../../preprints/A-sharp-length-bound-for-binary-self-dual-codes-with-long-shadows-December-22-2026/) · [Entry point](Main.lean) · [Catalogue](../../../formalization.yaml)

Theorems A and B, including both equality classifications, are proved
without additional hypotheses. The namespace is `FJ.BinaryShadows`.
Words of length $n$ are Boolean functions on `Fin n`. Equivalence means
a bijection of coordinates carrying one code onto the other.

## Main statements

For a self-orthogonal code $C$ put $q=n-2\dim C$. Removing all
repetition pairs leaves $n_0$ positions. [Orthogonal](Orthogonal.lean)
proves `SelfOrthogonal.shadow_bound` and `SelfOrthogonal.shadow_eq`
for any minimum shadow word $x$,

$$4n_0+3q+22\cdot\mathrm{wt}(x)\le11n.$$

Equality characterizes sums of the length-22 graph `Golay22` after
reduction. The threshold statement `SelfOrthogonal.sharp_length_iff`
takes an arbitrary $k$. The original self-dual length bound is
`sharp_length` in [Main](Main.lean), with equality in
[Equality](Equality.lean).

[OrthogonalCovering](OrthogonalCovering.lean) proves
`SelfOrthogonal.coveringRadius_bound` and
`SelfOrthogonal.coveringRadius_eq_iff`. For reduced $C$ the latter has
conclusion

```lean
22 * coveringRadius (perp C) + 3 * defect C = 7 * n ↔
  ∃ k b, Equivalent C (GolayRepSum k b)
```

The second parameter counts length-four repetition blocks.
`SelfOrthogonal.covering_unique_farthest` puts any two attaining
leaders in the same dual coset. In the self-dual case
`SelfDual.farthest_iff_shadow` in [Main](Main.lean) identifies that
coset as the shadow under the equality hypothesis.

## Proof map

* [Linear](Linear.lean), [Duality](Duality.lean) and
  [OrthogonalShortening](OrthogonalShortening.lean) supply the binary
  linear algebra, restriction maps and shortening argument.
  [Projection](Projection.lean) gives an independent proof of the
  numerical anticode bound by counting fibres.
* [CharacterReduction](CharacterReduction.lean) proves the signed
  partition estimate and the balanced lower bound.
  [Characters](Characters.lean) proves balanced equality for $r\ge2E$.
  [Gram](Gram.lean) proves $8r+2g\le |A|+17E$ for integer
  coefficients and characterizes equality. [Anticode](Anticode.lean)
  applies this result to linear codes.
* [Golay](Golay.lean) gives an explicit Hamming quotient, its quadratic
  isometry, the graph and its triples. [Uniqueness](Uniqueness.lean)
  proves equivalence of the graphs by coordinate permutations.
  [Equality](Equality.lean) and [OrthogonalSplit](OrthogonalSplit.lean)
  split the images using the pointwise leader inequalities.
* [RootExtension](RootExtension.lean) proves the full-frame determinant
  bound and the isometry criterion for integral lattices in scaled
  integer coordinates. The logarithm of the determinant is the binary
  dimension of the group of dual cosets.

Theorem C (classification near equality) and Theorem D (attainable
parameters over finite fields) are outside this formalization. The paper
also identifies the graph by deleting two marked coordinates of a
length-24 code. That identification, the signed circuit classification,
the parity term and other Gram slopes, the exact minimum at prescribed
Gram rank, the support and incidence gaps, the distance estimates and
the extension of a partial root frame are proved on paper. The
independent-flat theorem cited in the alternative proof is not an input.

## Verification

From the repository root, run

```sh
./lean/check.sh --replay FJ.CodingTheory.BinaryShadows
```

The isolated Lean 4.33.0 build covers all 32 modules. The audit of 2,200
declarations and their dependencies found only `propext`,
`Classical.choice` and `Quot.sound`. Fresh kernel replay passed.
