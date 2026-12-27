"""Verify the shortest path and the eight paths starting with three new lines.

Each entry in paths.dat is a 28-bit mask, least significant bit first.
The slash separates successive additions on the same path.
"""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

base = run_path(str(Path(__file__).with_name("gains.py")))
dot, basis, bits = (base[k] for k in ("dot", "basis", "bits"))
H = base["H"]
A = H[:5]
B = basis(A + base["R"])
assert len(B) == 14
witness = (
    2,
    2,
    -3,
    1,
    -1,
    0,
    1,
    0,
    1,
    0,
    1,
    2,
    -1,
    -1,
    0,
    -1,
    0,
    -1,
    0,
    0,
    0,
    0,
    1,
    1,
    0,
    1,
    1,
    1,
)


def echelon(rows):
    a = [[x % 7 for x in v] for v in rows]
    pivots = []
    for j in range(len(a[0])):
        r = len(pivots)
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        t = pow(a[r][j], -1, 7)
        a[r] = [x * t % 7 for x in a[r]]
        for k, v in enumerate(a):
            if k != r and v[j]:
                a[k] = [(x - v[j] * y) % 7 for x, y in zip(v, a[r])]
        pivots.append(j)
    assert not any(any(v) for v in a[len(pivots) :])
    return a[: len(pivots)], pivots


def extension(signs):
    """Add the signs to the subspace of B orthogonal to them."""
    a, pivots = echelon([[dot(x, b) for b in B] for x in signs])
    rows = list(signs)
    for i, b in enumerate(B):
        if i not in pivots:
            rows.append(
                [
                    (u - sum(x[i] * B[j][k] for j, x in zip(pivots, a))) % 7
                    for k, u in enumerate(b)
                ]
            )
    code = basis(rows)
    assert len(code) == 14 and all(dot(x, y) % 7 == 0 for x in code for y in code)
    assert len(basis(code + B)) == 14 + len(pivots)
    return code


def counted(code):
    """Enumerate all signs on an information set, up to simultaneous negation."""
    a, pivots = echelon(code)
    assert len(pivots) == 14 and pivots[0] == 0
    rest = [i for i in range(28) if i not in pivots]
    cols = [tuple(row[i] for row in a) for i in rest]
    masks = set()
    for tail in product((-1, 1), repeat=13):
        word = (1,) + tail
        s = list(word)
        for col in cols:
            t = dot(word, col) % 7
            if t not in (1, 6):
                break
            s.append(1 if t == 1 else -1)
        else:
            if sum(s) in (0, 28):
                masks.add(sum((x < 0) << i for x, i in zip(s, pivots + rest)))
    return masks


def follow(batches, shortest=False):
    previous = B
    signs = list(A)
    counts = []
    for j, add in enumerate(batches, 1):
        assert add and all(0 <= mask < 2**28 and mask % 2 == 0 for mask in add)
        signs.extend(tuple(1 - 2 * (m >> i & 1) for i in range(28)) for m in add)
        assert all(not dot(x, y) for x, y in combinations(signs, 2))
        code = extension(signs)
        assert len(basis(B + code)) == 14 + j
        assert len(basis(previous + code)) == 15
        actual = counted(code)
        assert actual == {bits(x) for x in signs}
        if shortest and j <= 2:
            assert all(dot(x, witness) % 7 == 0 for x in code)
        counts.append(len(actual))
        previous = code
    assert len(signs) == 28
    return counts


def direct_path():
    assert sum(witness) == 7 and dot(witness, witness) == 35
    assert all(dot(x, witness) % 7 == 0 for x in B)
    assert counted(B) == {bits(x) for x in A}
    j1 = {13, 21}
    j2 = {11, 13, 14, 15, 17, 21, 25, 26, 27}
    batches = [
        [bits(H[i]) for i in sorted(rows)]
        for rows in (j1, j2 - j1, set(range(5, 28)) - j2)
    ]
    assert follow(batches, True) == [7, 14, 28]
    print(
        "Three moves, counts 5 7 14 28, common odd witness of norm 35 through move two"
    )


def paths():
    for line in Path(__file__).with_name("paths.dat").read_text().splitlines():
        yield [[int(m, 16) for m in batch.split()] for batch in line.split("/")]


def check_all():
    triples = {frozenset(v) for v in base["points"]().values() if len(v) == 3}
    assert len(triples) == 8
    for i, batches in enumerate(paths(), 1):
        triples.remove(frozenset(batches[0]))
        assert len(batches) == (4 if i < 8 else 5)
        print("Path", i, "counts", 5, *follow(batches))
    assert not triples


if __name__ == "__main__":
    direct_path()
    check_all()
