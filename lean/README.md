# Lean formalizations

The [formalization catalogue](formalization.yaml) links each paper to its Lean
project, entry point, and theorem declarations. Each project lives in
`FJ/<Subject>/<Problem>/`. Its README describes which claims the code proves.

## Build

Install [Elan](https://github.com/leanprover/elan). The [toolchain file](lean-toolchain)
pins the Lean version. Run the commands below from the repository root.

To build the whole library, run

```sh
(cd lean && lake build)
```

To build only the [Partition Principle proof](FJ/SetTheory/PartitionPrinciple/), run

```sh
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
./lean/check.sh --replay FJ.SetTheory.PartitionPrinciple
```

The `--replay` flag runs `leanchecker --fresh` on the entry point and all
its imports in an empty Lean kernel environment. Omit the project name to
check the whole library. Without flags the script runs the clean build,
source coverage and axiom audit.

## Check the statements with Comparator

The [Partition Principle challenges](ComparatorChallenges/PartitionPrinciple/)
specify the models and first-order theories in a separate library. They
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
   Link the project from the [preprint catalogue](../CONTENTS.md).
4. Add standalone statements and at least one JSON configuration under
   `lean/ComparatorChallenges/<Problem>/`. The repository-wide Comparator
   check looks up each project by problem name.
5. Run `./lean/check.sh --replay --comparator FJ.<Subject>.<Problem>` with
   the new project name.
