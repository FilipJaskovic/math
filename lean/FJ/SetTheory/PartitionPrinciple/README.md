# The Partition Principle does not imply uniqueness of cardinal sums

Filip Jaškovič · 12 December 2026

[Preprint](../../../../preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/partition-principle-and-cardinal-sums.pdf) · [Appendix A](../../../../preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/build/sections/a-formal-countermodel.tex) · [Entry point](Main.lean) · [Verification instructions](../../../README.md) · [Comparator challenges](../../../ComparatorChallenges/PartitionPrinciple/)

## Theorems A and B

[`ChoiceProofs.mainTheorems`](Models/Consequences/Unconditional.lean)
constructs a countable, externally well-founded model of ZF in which the
Partition Principle (PP) holds and uniqueness of cardinal sums (FB) fails.
The construction makes no assumptions on ground cardinal arithmetic.

In this model, put $B=\mathcal P(\omega_1)$. For some $H\subseteq B$ there
is a surjection $B\to H$ whose fibres are all equipotent to $H$. Yet $B$
embeds into no wellordered multiple of $H$. Every family of nonempty
wellorderable sets has a choice function.

The same $B,H$ give the [classification](Cardinals/Classification.lean).
The three coordinates $w(X),w_H(X),w_B(X)$ determine comparison by injection.
Up to bijection, two sets occur as sums of families with equipotent
corresponding terms exactly when their first two coordinates agree.
For prescribed summand cardinalities, `Classification.assignments` gives
both endpoints, every intermediate size and the uniqueness criterion of
Theorem 15.4. [`MainConclusions`](Models/Consequences/Conclusions.lean)
collects the statements with one choice of witnesses.

### First-order statements

The following declarations are in
[`ChoiceProofs.Logic.Paper`](Logic/Paper/MainTheorems.lean).

| Declaration | Conclusion |
| --- | --- |
| `realizesMain` | A well-founded relation on the naturals models `mainTheory` and satisfies choice along wellorders. |
| `mainBelow` | For each derivable sentence and each starting condition, a strengthening witnesses the sentence in the formal forcing interpretation. |
| `mainConsistent` | No sentence and its negation both have finite deductions from `mainTheory`. |
| `equiconsistent` | In Lean's metatheory, consistency of the ZF axiom predicate is equivalent to consistency of `mainTheory`. |

The [theory](Logic/Paper/Model.lean) includes ZF with both schemas, PP,
failure of FB and of the product formula, choice and comparison for
wellorderable summands, and the [joint sentence](Logic/Paper/Statements.lean).
All quantifiers in that sentence range over the model. Its $\omega_1$ is
the model's first uncountable ordinal. An external enumeration of the model
cannot serve as an internal injection.

The [deduction rules](Logic/ProofRules.lean) and
[forcing interpretation](Logic/Forcing/Interpretation.lean) are formalized.
Lean proves `mainConsistent` directly using its type universes. The forward
direction of `equiconsistent` therefore does not use the assumption that
ZF is consistent. The reverse direction uses the inclusion of the ZF axioms.
[Section 17](../../../../preprints/The-Partition-Principle-does-not-imply-uniqueness-of-cardinal-sums-December-12-2026/build/sections/17-relative-consistency.tex)
also gives a reduction over a weak base by translating proofs into the
ground theory and interpreting that theory in Gödel's constructible universe.
The formalization does not internalize those two steps.

OpenAI's separate [`PartitionConsistency.main_consistency`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/SetTheory/PartitionConsistency/Main.lean#L165-L185)
also proves its target consistency directly in Lean before introducing
the premise. Its [target theory](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/244.md)
concerns PP without choice. This project has no dependency on that code.

## Both separations

| Declaration | Model or nonderivability result |
| --- | --- |
| [`ChoiceProofs.separationWithWitness`](Models/Separation.lean) | ZF + PP + ¬FB, with a partition and the obstruction for every wellordered multiplier |
| [`ChoiceProofs.strict`](Models/SumsWithoutChoice.lean) | ZF + PP + FB + ¬AC |
| [`ChoiceProofs.productFailure` and `productsWithoutChoice`](Models/ProductFormula.lean) | Under PP, the disjoint union of an $I$-indexed family of sets equipotent to $A$ need not be equipotent to $I\times A$. The product formula can hold without AC. |
| [`Logic.noProof` and `noImplication`](Logic/Nonimplication.lean) | $\mathsf{ZF}+\mathsf{PP}\nvdash\mathsf{FB}$ and $\mathsf{ZF}\nvdash(\mathsf{PP}\to\mathsf{FB})$ |
| [`Logic.strictModel`, `sumsConsistent`, `noChoiceProof` and `noChoiceImplication`](Logic/Strict.lean) | A model and consistency of ZF + FB + ¬AC, and both forms of nonderivability of AC from FB |
| [`Logic.noProductsFromPP` and `noChoiceFromProducts`](Logic/Products.lean) | The corresponding nonderivability results for the product formula |

Here `Logic` abbreviates `ChoiceProofs.Logic`. The
[separation statement](Models/SeparationStatement.lean) uses only `Init`.
All functions and bijections are represented by sets of Kuratowski pairs.
The second model uses the [one-sort argument](OneSort/Result.lean) of §2.

## Parameters and preservation

The main construction keeps the binary row length at $\omega_1$ and uses
[diagrams of size](Forcing/Ground/ClosedSuccessor.lean) $(2^{\mathfrak c})^+$
in the ground, where $\mathfrak c=2^{\aleph_0}$. This gives the name count
needed for the power set without prescribing its wellordered width.

The formalization also treats the paper's original parameters.

- **§4.** [`ChoiceProofs.paperPreservation`](Models/Consequences/PaperPreservation.lean)
  uses $\mu=\mathfrak c^+$ with no CH assumption. Any two ground carriers
  can be specified in advance. In the selected interpretation, the result
  applies simultaneously to all retained ground carriers of size at least
  $\mu$. Their [initial ordinals](Models/Consequences/InitialCardinals.lean)
  remain cardinals. The [range bound](Forcing/Ground/CardinalBound.lean)
  allows arbitrary smaller domains, including singular ones.
  [Ordinal sequences](Models/Consequences/OrdinalCodes.lean) are coded by
  the binary array on one support. Countable ones have ground codes.
- **§§14–15 and Proposition 16.1.** [`ChoiceProofs.cardinalSums`](Models/Consequences/CardinalSums.lean)
  gives the results for the label sets. See [choice from wellorderable
  sets](Cardinals/RowChoice.lean), the [pair criterion](Cardinals/Paired.lean),
  [long chains](Cardinals/Chains.lean), [prescribed sums](Cardinals/Prescriptions.lean)
  and [countable powers](Models/Consequences/SequencePowers.lean).
- **Proposition 16.2.** [`ChoiceProofs.paperGroundPowers`](Models/Consequences/PaperPreservation.lean)
  assumes ground CH. It computes $H^\lambda$, $B^\lambda$ and
  $\mathcal P(\lambda)$ for every retained ground cardinal
  $\lambda\ge\omega_1$ using the preserved ground cardinal $(2^\lambda)^V$.
  A given ground length can be required to occur in the interpretation.
- **The sharper width.** With $2^{\aleph_0}=\aleph_1$ and
  $2^{\aleph_1}=\aleph_2$ in the ground, [`ChoiceProofs.theoremsAB`](Models/Consequences/Paper.lean)
  also gives $w(H)=w(B)=\omega_2$. The two hypotheses are
  [`GroundCH` and `GroundCH.next`](Forcing/Ground/Continuum.lean).
  The [first-order declarations](Logic/Paper/Consistency.lean)
  `realizesTheory` and `consistent` use both for this refinement.

## Verification

Run the clean build, source coverage check, axiom audit and fresh kernel
replay from the repository root.

```sh
./lean/check.sh --replay FJ.SetTheory.PartitionPrinciple
```

The [Comparator targets](../../../ComparatorChallenges/PartitionPrinciple/)
state the claims separately from the proofs. The
[Nanoda check](../../../README.md#check-with-nanoda) rechecks the entire
solution library with a second kernel.
