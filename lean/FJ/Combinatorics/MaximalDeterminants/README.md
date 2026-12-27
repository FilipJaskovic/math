# Maximal determinants of sign matrices

[Paper](../../../../preprints/Asymptotics-of-the-maximal-determinant-of-a-sign-matrix-in-every-order-December-20-2026/maximal-sign-determinants.pdf) · [Entry point](Main.lean) · [Catalogue](../../../formalization.yaml)

The project proves the finite classification in **Theorem D**, the four
upper bounds and several constructions and stability estimates. Its scope
is partial for Theorems A, B and C.

All declarations below are in `FJ.MaxDet`. A matrix has rational entries
and two finite lists of indices. The [maximum](Maximum.lean) `D2 v` is
the largest **squared** determinant over sign matrices of order $v$.
[Normalized Gram determinants](Deficit.lean) represent $(\det H)^2/v^v$.
[Rational logarithmic bounds](RationalLog.lean) use `LogLE x b`. For
every positive rational $\varepsilon$ there must exist positive rational
numbers $p_i$ with $\prod_i p_i=x$ and $\sum_i(p_i-1)\le b+\varepsilon$.

## What is proved

| Paper | Lean results |
| --- | --- |
| Proposition 2.1 | [`D2_upper`](Maximum.lean) bounds the maximum for every $v\ge4$. [`upper_order`, `ehlich_eq` and `ehlich_dvd`](AllOrders.lean) give the sign-matrix bound and the necessary equality and divisibility conditions in class three. [`equal_attains`](Attainment.lean) gives the equal-block converse. |
| Lemmas 3.1–3.3 | [`additive_iff` and `additive_integer`](Span.lean) give the congruence criterion and the integer summand bound. [`skew_determinant`](SkewSeed.lean), [`AffinePlane.determinant`](AffineBorder.lean) and [`AffinePlane.retain_sum`](SplitLift.lean) give the bordered determinant and the affine-plane identities. |
| Proposition 3.4 | [`Fixed.family_two` and `Fixed.family_three`](Dyadic.lean) construct matrices attaining the indicated scaled constants at orders $4q^2+2$ and $28q^2+3$ for powers of two $q\ge1$ and $q\ge8$, respectively. |
| §3.3 and Lemma 3.5 | [`Design.design_gram`](BarbaDesign.lean) gives the Barba design from a skew core. [`Design.deletion_iff`](DeletionCriterion.lean) proves the simultaneous negative-product criterion after two doublings. |
| Theorem B | [`exact_regular`](Extremal.lean) gives both normalized Grams and the square condition. [`Barba.Shape.both_costs`](BarbaStability.lean) and [`Barba.Shape.expansion`](BarbaExpansion.lean) bound both errors and the remainder in the quadratic approximation to the loss. |
| Theorem C | [`Recovery.Grid.Valid.theoremC`](BarrierFamily.lean) produces a separated family under the [grid](Grid.lean), [scale](GridBarrier.lean) and counting hypotheses in its statement. [`Recovery.Robust`](Robust.lean) includes the deficit bounds and the simultaneous estimates for integer changes and deletions in both directions, for rational budgets and targets. |
| Theorem D | [`Band.Shape.theoremD` and `Band.Leading.values`](LeadingBand.lean) classify matrices under the sharp and relaxed cutoffs. [`Band.attained`](BandAttained.lean) gives the four values present at every Hadamard order in range. [`Band.fourth_value` and `Band.infinite_fourth`](BandExistence.lean) characterize the extra value and give an infinite family. |

The paper supplies the all-order constructions and analytic estimates in
Theorem A, the exceptional and dispersed error analysis and nine-value
conclusion of Theorem B, and the construction of the grids and asymptotic
choice of parameters in Theorem C. No such input is needed for Theorem D.

## Verification

Run the following command from the repository root with the pinned Lean
4.33.0 toolchain.

```sh
./lean/check.sh --replay FJ.Combinatorics.MaximalDeterminants
```

The isolated build covered 238 modules. The dependency audit of 5,953
declarations found only `propext`, `Quot.sound` and `Classical.choice`.
Fresh kernel replay passed. There are no external Lake dependencies.
