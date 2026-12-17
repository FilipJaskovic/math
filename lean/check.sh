#!/bin/sh
set -eu
cd "$(dirname "$0")"
src=$PWD

usage() {
    echo "usage: $0 [--replay] [--nanoda] [--comparator] [FJ.Subject.Problem]" >&2
    exit 2
}

replay=false
nanoda=false
comparator=false
while [ "$#" -gt 0 ]; do
    case "$1" in
        --replay) replay=true ;;
        --nanoda) nanoda=true ;;
        --comparator) comparator=true ;;
        -*) usage ;;
        *) break ;;
    esac
    shift
done
case $# in
    0) scope=FJ; set -- FJ/*/*/Main.lean ;;
    1) scope=$(printf '%s' "$1" | tr . /); set -- "$scope/Main.lean" ;;
    *) usage ;;
esac
for file do
    case "$file" in
        FJ/*/*/Main.lean) test -f "$file" || usage ;;
        *) usage ;;
    esac
done

require() {
    command -v "$1" >/dev/null || { echo "Put $1 on PATH" >&2; exit 1; }
}

if "$nanoda"; then require lean4export; require nanoda_bin; fi
if "$comparator"; then
    require comparator
    require "${COMPARATOR_LEAN4EXPORT-lean4export}"
    if ! landrun=$(command -v "${COMPARATOR_LANDRUN-landrun}") || [ ! -f "$landrun" ] || [ ! -x "$landrun" ]; then
        echo "Install landrun or set COMPARATOR_LANDRUN to an executable." >&2
        echo "See lean/ComparatorChallenges/PartitionPrinciple/README.md for setup." >&2
        exit 1
    fi
fi

# An isolated build makes a missing import visible even after a full library build.
work=$(mktemp -d "${TMPDIR:-/tmp}/fj-check.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
cp -R FJ lakefile.lean lake-manifest.json lean-toolchain "$work/"
cd "$work"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake --no-cache build "$@"

find "$scope" -name '*.lean' -type f > sources
while IFS= read -r source; do
    if [ ! -f ".lake/build/lib/lean/${source%.lean}.olean" ]; then
        echo "No selected Main.lean imports $source" >&2
        exit 1
    fi
done < sources
echo "Covered $(wc -l < sources | tr -d ' ') solution modules under $scope"

for file do
    entry=$(printf '%s' "${file%.lean}" | tr / .)
    if "$nanoda"; then
        lake env lean --run "$src/tools/Audit.lean" "$entry" --nanoda
        # Split the entry points on newlines only. The exporter follows dependencies.
        (
            set -f
            IFS='
'
            lake env lean4export "$entry" -- $(cat roots)
        ) > suite.ndjson
        nanoda_bin nanoda.json
    else
        lake env lean --run "$src/tools/Audit.lean" "$entry"
    fi
    if "$replay"; then
        lake env leanchecker --fresh --verbose "$entry"
    fi
done

# The solution has already been built and checked without the challenges.
if "$comparator"; then
    cp -R "$src/ComparatorChallenges" .
    for file do
        challenges=ComparatorChallenges/$(basename "$(dirname "$file")")
        for config in "$challenges"/*.json; do
            test -f "$config" || { echo "No configurations in $challenges" >&2; exit 1; }
            echo "Checking $config"
            lake env comparator "$config"
        done
    done
fi
