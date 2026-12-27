# Integral lattices with long shadows

[Paper](../../../../preprints/A-sharp-rank-bound-for-integral-lattices-with-long-shadows-December-22-2026/) · [Entry point](Main.lean) · [Catalogue](../../../formalization.yaml)

The finite order bound, its forward equality classification and the
transfer to unimodular lattices have no analytic hypotheses. The rank
theorem takes the theta-series estimate of Proposition 6.1 as an
explicit argument. The namespace for the main statements is
`FJ.Lattices.LongShadows.IntLattice`.

## What is assumed

[RankAPI](RankAPI.lean) defines `ThetaBound : Prop`. For every integral
unimodular lattice of rank $n$ and every characteristic vector $w$
shortest in its class modulo $2L$, it asserts

$$w^2\equiv n\pmod8,\qquad 3w^2\le n+2\sigma(w).$$

Here $\sigma$ is the order of the signed sum on the shortest lifts.
No analytic estimate is declared as a Lean axiom. The proof by Poisson
summation and modular transformations is in the paper.

## Theorems

* [Projection](Projection.lean) proves `theoremC_add`, `theoremC` and
  `theoremB_ineq` without `ThetaBound`. In particular
  $15\sigma(w)\le11w^2$ for a shortest class without unit parts.
  The two-part estimate includes the joint shortest-lift condition.
* [Rank](Rank.lean) proves `split_of_sharp` without `ThetaBound`.
  It obtains a splitting into rank-23 blocks and a perpendicular
  complement on which the class vanishes. The converse in `theoremB`
  uses the analytic input only at the model vector to obtain
  $\sigma=11$.
* Given `θ : ThetaBound`, `rank_bound θ` and `rank_eq θ` give
  $n-s(L)\le\mathrm{rk}(L_{\rm red})\le23(n-s(L))/8$ and the
  characterization of upper equality by isometry to an orthogonal
  power of `O23`. The hypothesis applies only to unimodular lattices.
  The conclusions range over all positive definite integral lattices.
* [Main](Main.lean) combines the bound and the witnesses in
  `maximum_reduced_rank θ k`. The maximum is $23k$ at characteristic
  minimum at least $n-8k$, including $k=0$.

## Proof map

The lattice is specified by a positive integral Gram form on integer
coordinates. Dual vectors use rational coordinates. See
[Algebra](Algebra.lean) and [Lattice](Lattice.lean) for the finite
constructions and the definition of the order.

[Descent](Descent.lean), [Layer](Layer.lean) and [Faces](Faces.lean)
supply the interpolation and the leading lists.
[Phase](Phase.lean) and its imports use finite character sums and an
average over three choices per free coordinate. [Project](Project.lean)
and [Units](Units.lean) handle projection, the two sign branches and
unit removal. [Projection](Projection.lean) closes the induction.

[Axis](Axis.lean), [Cycles](Cycles.lean), [Packing](Packing.lean),
[Blocks](Blocks.lean), [Frames](Frames.lean) and [Split](Split.lean)
recover the equality blocks. [ModelLattice](ModelLattice.lean) proves
unimodularity, minimum three, generation by threes and characteristic
minimum fifteen for the model. [Model](Model.lean) identifies it from
the frame data.

[Transfer](Transfer.lean) gives an explicit distant unimodular
overlattice of a positive orthogonal power, with characteristic minimum
at least the repeated minimum. The exact transfer, the refinements
of the shell estimates, the weight-two exclusion, the linear gap and
the primitive sublattice estimates are outside this project. The code application is covered
in part by [PartialHadamards](../../Combinatorics/PartialHadamards/).

## Verification

From the repository root, run

```sh
./lean/check.sh --replay FJ.Lattices.LongShadows
```

The isolated Lean 4.33.0 build covers all 155 project modules. The audit
checks 7,392 declarations in 159 modules including dependencies.
Fresh replay passed and the only reachable axioms were `propext`,
`Classical.choice` and `Quot.sound`. The analytic input remains a
hypothesis in the theorem types.
