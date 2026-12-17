# Comparator challenges for the Partition Principle

These files state the targets independently of the [proof library](../../FJ/SetTheory/PartitionPrinciple/).
They import only Lean's standard library and one another. Each configuration
compares its statements with declarations in `FJ.SetTheory.PartitionPrinciple.Main`.
The two libraries deliberately use the same declaration names in separate Lean
environments. The `sorry` terms are intentional placeholders for the proofs
supplied by the solution library. The solution imports none of the challenge
files.

| Challenge | Targets | What to inspect |
| --- | ---: | --- |
| [Separation](Separation.lean) · [config](Separation.json) | 4 | Two well-founded relations on the naturals, the separating partition and both nonimplications for the product formula |
| [Classification](Classification.lean) · [config](Classification.json) | 2 | Theorems A and B in a single model, then the refinement with common width $\omega_2$ |
| [Consistency](Consistency.lean) · [config](Consistency.json) | 13 | First-order models, direct consistency proofs, equiconsistency of ZF and the extended theory in Lean's metatheory, and six nonderivability statements |

## Reading the statements

- [Language](Language.lean) gives the semantics of membership and equality.
  Ordered pairs, functions and choice functions are coded inside the model.
  Both ZF schemas range over all formulas and finite lists of parameters.
- [Material](Material.lean) and [Cardinals](Cardinals.lean) describe the
  set operations and comparisons in the classification. In `MainConclusions`,
  $K$ is the model's first uncountable ordinal, $Y$ is the set called $H$
  in the paper, and $B=\mathcal P(K)$ is the model's full power set of $K$.
  Lean uses $W$ for the common width $w(H)=w(B)$. The paper uses $W$ for
  the symmetric model.
  `Classification.assignments` covers every internal indexed family.
  The notation `A ≈ₛ B` means mutual injection. [`Same.bij`](../../FJ/SetTheory/PartitionPrinciple/Cardinals/Maps.lean)
  constructs a bijection inside the model by Cantor–Bernstein.
- [Calculus](Calculus.lean) specifies finite natural deductions.
  [Theory](Theory.lean) gives the ZF axioms and the choice principles.
  [Sentences](Sentences.lean) states Theorems A and B, the chains, the interval
  of possible sums and the power laws in the membership language. The same
  $B,H$ witness these conclusions.

## Scope of the checks

The semantic target also states the three-degree classification, a bound on
parent images of partial maps, a criterion for power-set transfer and a choice
of normal forms for the summands. The first-order sentence specifies the
endpoints up to bijection. [`sat_assertions`](../../FJ/SetTheory/PartitionPrinciple/Logic/Paper/Statements.lean)
derives it from the semantic result.

Lean proves [`mainConsistent`](../../FJ/SetTheory/PartitionPrinciple/Logic/Paper/MainTheorems.lean)
directly. The forward direction of `equiconsistent` therefore does not
require the consistency assumption for ZF. The reverse direction follows
because the extended theory contains ZF. The proof translation and the
passage to the constructible universe in §17 are not formalized in Lean.

Of the 19 Comparator targets, only `theoremsAB`, `realizesTheory` and
`consistent` assume the two ground equations $2^{\aleph_0}=\aleph_1$ and
$2^{\aleph_1}=\aleph_2$ in [Arithmetic](Arithmetic.lean). These targets
add $W=\omega_2$. The library does not derive the ground equations.
The main results require neither.

Comparator checks the 19 target types and the declarations they depend on.
Other results in the [catalogue](../../formalization.yaml), including
`paperPreservation` and `paperGroundPowers`, receive the library's [kernel
and axiom checks](../../README.md#replay-the-proofs) without separate
Comparator statements. Reading the definitions against the paper remains
a separate step.

## Running the checks

Run [the check script](../../check.sh) only in a trusted checkout. It builds
the solution before invoking Comparator, outside Comparator's sandbox.

From the repository root, build [Comparator v4.33.0](https://github.com/leanprover/comparator/tree/3927ad383f208ae977c340a91c48ac9b497d2097)
and its pinned [lean4export](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659)
with the project's Lean version.

```sh
cmpdir=$(mktemp -d)
git clone --depth 1 --branch v4.33.0 https://github.com/leanprover/comparator.git "$cmpdir"
(cd "$cmpdir" && lake build comparator lean4export)
export PATH="$cmpdir/.lake/build/bin:$cmpdir/.lake/packages/lean4export/.lake/build/bin:$PATH"
```

On Linux, use [Landrun and the upstream isolation instructions](https://github.com/leanprover/comparator/blob/3927ad383f208ae977c340a91c48ac9b497d2097/README.md).
On macOS, the following optional setting uses Comparator's development
wrapper. **It disables process isolation.** Only use it with code you trust.

```sh
export COMPARATOR_LANDRUN="$cmpdir/scripts/fake-landrun.sh"
```

Run all three configurations on a clean copy of this project with

```sh
./lean/check.sh --comparator FJ.SetTheory.PartitionPrinciple
```

To run just one comparison in the current checkout, use e.g.

```sh
(cd lean && lake env comparator ComparatorChallenges/PartitionPrinciple/Consistency.json)
```

The configurations permit only `propext`, `Classical.choice` and
`Quot.sound`. Each runs Comparator's Lean kernel check. The
[separate Nanoda check](../../README.md#check-with-nanoda) includes the
whole proof library, including declarations outside the dependencies
of the 19 targets.
