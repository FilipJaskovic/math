# Lean formalizations

The [formalization catalogue](formalization.yaml) links each paper to its Lean
project, entry point, and theorem declarations. The README in each project
directory lists the formalized statements and their hypotheses.

Coverage refers to the main results of each paper.

- **Main results verified** means Lean proves those results without additional hypotheses.
- **Conditional** means the Lean proof assumes a result proved in the paper. For the lattice rank bound this is the theta-series estimate of Proposition 6.1.
- **Partial** means Lean proves selected parts of the argument or individual theorems.

| Project | Paper | Entry point |
| --- | --- | --- |
| [BinaryShadows](FJ/CodingTheory/BinaryShadows/) (Theorems A and B verified) | A sharp length bound for binary self-dual codes with long shadows | `FJ.CodingTheory.BinaryShadows.Main` |
| [HadamardOrders](FJ/Combinatorics/HadamardOrders/) (partial) | Hadamard orders and amicable pairs in an iterated logarithm of doublings | `FJ.Combinatorics.HadamardOrders.Main` |
| [MaximalDeterminants](FJ/Combinatorics/MaximalDeterminants/) (partial) | Asymptotics of the maximal determinant of a sign matrix in every order | `FJ.Combinatorics.MaximalDeterminants.Main` |
| [LongShadows](FJ/Lattices/LongShadows/) (conditional) | A sharp rank bound for integral lattices with long shadows | `FJ.Lattices.LongShadows.Main` |
| [PartialHadamards](FJ/Combinatorics/PartialHadamards/) (partial) | Completing partial Hadamard matrices via self-dual codes | `FJ.Combinatorics.PartialHadamards.Main` |
| [PartitionPrinciple](FJ/SetTheory/PartitionPrinciple/) (main results verified) | The Partition Principle does not imply uniqueness of cardinal sums | `FJ.SetTheory.PartitionPrinciple.Main` |

## Build

Install [Elan](https://github.com/leanprover/elan). The [toolchain file](lean-toolchain)
pins the Lean version. Run the commands below from the repository root.

To build the whole library, run

```sh
(cd lean && lake build)
```

To build a single project, run one of

```sh
(cd lean && lake build FJ.CodingTheory.BinaryShadows.Main)
(cd lean && lake build FJ.Combinatorics.HadamardOrders.Main)
(cd lean && lake build FJ.Combinatorics.MaximalDeterminants.Main)
(cd lean && lake build FJ.Lattices.LongShadows.Main)
(cd lean && lake build FJ.Combinatorics.PartialHadamards.Main)
(cd lean && lake build FJ.SetTheory.PartitionPrinciple.Main)
```

## Replay the proofs

The [check script](check.sh) builds each selected entry point in a temporary
directory with warnings treated as errors. It checks that every solution source
in scope was compiled. The [axiom audit](tools/Audit.lean) then follows the
dependencies of every logical declaration in the imported `FJ` modules, including
private proofs. It permits only `propext`, `Classical.choice` and `Quot.sound`.
It rejects unsafe and partial declarations except for the compiler's partial
`_unsafe_rec` helpers paired with a safe definition of the same type in the
same module.

```sh
./lean/check.sh --replay FJ.CodingTheory.BinaryShadows
./lean/check.sh --replay FJ.Combinatorics.HadamardOrders
./lean/check.sh --replay FJ.Combinatorics.MaximalDeterminants
./lean/check.sh --replay FJ.Lattices.LongShadows
./lean/check.sh --replay FJ.Combinatorics.PartialHadamards
./lean/check.sh --replay FJ.SetTheory.PartitionPrinciple
```

The `--replay` flag runs `leanchecker --fresh` on the entry point and all
its imports in an empty Lean kernel environment. Omit the project name to
check the whole library. Without flags the script runs the clean build,
source coverage and axiom audit.

## Check the statements with Comparator

Only the Partition Principle project currently has Comparator challenges.
Pass its project name when using `--comparator`. The
[challenge files](ComparatorChallenges/PartitionPrinciple/) specify the
models and first-order theories in a separate library. They
state the theorems in full and use `sorry` as a placeholder for each proof.
The solution library imports none of the challenge files.
Follow the [tool setup](ComparatorChallenges/PartitionPrinciple/README.md#running-the-checks),
then run

```sh
./lean/check.sh --comparator FJ.SetTheory.PartitionPrinciple
```

## Check with Nanoda

Build [lean4export v4.33.0](https://github.com/leanprover/lean4export/tree/15f6055e299ad5b89345e533cc2192f4cc00f659)
with `lake build` and add its `.lake/build/bin` to `PATH`. The Comparator
setup above already provides the same exporter. With Rust and Cargo installed,
build [Nanoda at commit 7aa17cf](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25)
and run the independent kernel check.

```sh
nanodadir=$(mktemp -d)
git clone https://github.com/ammkrn/nanoda_lib.git "$nanodadir"
(cd "$nanodadir" && git checkout --detach 7aa17cf6d5aca6a298db935f5a317076db2d1e25 &&
  cargo build --release --locked)
export PATH="$nanodadir/target/release:$PATH"
./lean/check.sh --nanoda FJ.SetTheory.PartitionPrinciple
```

The script passes a name to `lean4export` only if no earlier entry already
includes it as a dependency. Nanoda still requires every distinct declaration
in the axiom audit. A missing declaration or an unapproved axiom fails the check.

To run all three checks on one clean build, use

```sh
./lean/check.sh --replay --nanoda --comparator FJ.SetTheory.PartitionPrinciple
```

## Add a formalization

1. Create `FJ/<Subject>/<Problem>/` under `lean/`. Use qualified imports such as
   `import FJ.SetTheory.PartitionPrinciple.Models.Separation`.
2. Add a `Main.lean` that imports every module in the project, directly or
   transitively. Describe the scope of the proof in the project's README.
3. Register the paper and its declarations in [formalization.yaml](formalization.yaml).
   Link the project from the [manuscript catalogue](../CONTENTS.md).
4. Run `./lean/check.sh --replay FJ.<Subject>.<Problem>` with the new project name.
5. To support Comparator, add standalone statements and at least one JSON
   configuration under `lean/ComparatorChallenges/<Problem>/`. Include
   `--comparator` before the project name when checking those statements.
