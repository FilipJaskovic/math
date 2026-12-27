"""Test the 7+8+8 lattice by minimizing each coordinate independently.

Use integer bits 0,1,2 for the point g and bits 3,4 for the two eights.
Distances and costs in the dynamic program are scaled by four.
"""

from collections import Counter
from functools import reduce
from itertools import product
from operator import xor

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

COLUMNS = tuple(range(1, 24))
W = tuple(int(z < 8) + 2 * (z in (8, 16)) for z in COLUMNS)
PARAMETERS = range(32)


def dot(x, y):
    return (x & y).bit_count() % 2


def syndrome(points):
    return reduce(xor, points, 0)


def span(rows):
    result = {0}
    for x in rows:
        result |= {x ^ y for y in result}
    return result


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def mask(H):
    return tuple(z for z in COLUMNS if dot(z, H))


def canonical(H):
    a, b, c, t, u = (H >> j & 1 for j in range(5))
    return (
        (b * c ^ a ^ b ^ c)
        | ((a * c ^ b ^ c) << 1)
        | ((a * b ^ c) << 2)
        | (u << 3)
        | (t << 4)
    )


def local_minima(H):
    """Return minimum of 4 C and its multiplicity at all 32 syndromes."""
    best = {0: (0, 1)}
    for z, w in zip(COLUMNS, W):
        updated = {}
        for bit in (0, 1):
            # The arithmetic progression for 2y has step four.
            # Its closest values to w are at distance at most two.
            values = [dot(H, z) + 2 * bit + 4 * j for j in range(-2, 3)]
            costs = [v * (v - 2 * w) for v in values]
            low = min(costs)
            assert (values[0] - w) ** 2 > 4 and (values[-1] - w) ** 2 > 4
            for s, (c, m) in best.items():
                key = s ^ (bit * z)
                new, ways = c + low, m * costs.count(low)
                if key not in updated or new < updated[key][0]:
                    updated[key] = new, ways
                elif new == updated[key][0]:
                    updated[key] = new, ways + updated[key][1]
        best = updated
    assert len(best) == 32
    return best


def ordinary_shell(H):
    """Count all vectors of squared length at most three at this mask."""
    counts = Counter({(0, 0): 1})
    for z in COLUMNS:
        updated = Counter()
        for x in range(-2, 2):
            square = (dot(z, H) + 2 * x) ** 2
            for (s, cost), m in counts.items():
                if cost + square <= 12:
                    updated[s ^ (z * (x & 1)), cost + square] += m
        counts = updated
    return Counter({c: n for (s, c), n in counts.items() if s == canonical(H)})


def generators():
    """Check the five lifts, their sums and the signed integer triples."""

    def vdot(x, y):
        return sum(a * b for a, b in zip(x, y))

    rows = []
    for i, mark in enumerate((1, 3, 7, 16, 8)):
        x = tuple(dot(1 << i, z) - 2 * (z == mark) for z in COLUMNS)
        assert vdot(x, x) == 12
        assert vdot(x, W) == (2 if i < 3 else -2)
        assert not syndrome(z for z, c in zip(COLUMNS, x) if c % 2)
        for j, y in enumerate(rows):
            assert vdot(x, y) == (-4 if (i, j) == (4, 3) else 4)
        rows.append(x)
    for H in PARAMETERS:
        y = [sum(x[j] for i, x in enumerate(rows) if H >> i & 1) for j in range(23)]
        assert tuple(z for z, c in zip(COLUMNS, y) if c % 2) == mask(H)
        assert syndrome(z for z, c in zip(COLUMNS, y) if c // 2 % 2) == canonical(H)
    triples = {tuple(sorted((i, j, i ^ j))) for i in range(1, 8) for j in range(1, i)}
    triples.update((g, t, t + g) for g in range(1, 8) for t in (8, 16))
    assert len(triples) == 21 and set().union(*triples) == set(COLUMNS)
    assert all(not syndrome(r) for r in triples)
    assert rank(sum(1 << z for z in r) for r in triples) == 18


def frame_test():
    assert rank(COLUMNS) == 5 and sum(w * w for w in W) == 15
    assert syndrome(z for z, w in zip(COLUMNS, W) if w % 2) == 0
    for H, K in product(PARAMETERS, repeat=2):
        common = set(mask(H)).intersection(mask(K))
        assert canonical(H ^ K) == canonical(H) ^ canonical(K) ^ syndrome(common)
        assert (
            len(common) + 2 * (dot(H, canonical(K)) + dot(K, canonical(H)))
        ) % 4 == 0
    shell = Counter()
    table = {}
    multiplicity = 0
    for H in PARAMETERS:
        positions = mask(H)
        s = canonical(H)
        assert len(positions) % 4 == 0
        # Check W.y = y^2 mod 2 using the integer part's syndrome.
        assert (
            len(positions) - 2 * sum(W[z - 1] for z in positions) + 4 * dot(H ^ 24, s)
        ) % 8 == 0
        if H & 7:
            assert len(positions) == 12 and span(positions) == set(PARAMETERS)
        shell.update(ordinary_shell(H))
        table[H] = local_minima(H)
        assert table[H][s][0] == 8 * (H == 24)
        if table[H][s][0] == 0:
            multiplicity += table[H][s][1]
    assert shell == {0: 1, 12: 4600}
    assert multiplicity == 94208
    print(
        "Direct block, norm three",
        shell[12],
        "characteristic norm fifteen",
        multiplicity,
    )
    return table


def gluing_test(table):
    # Test the cost at every mask and every syndrome, including those
    # that do not occur in the model.
    for H, S in product(PARAMETERS, repeat=2):
        cost = table[H][S][0]
        a, b = (S >> 3) & 1, S >> 4
        h, t, u = H & 7, (H >> 3) & 1, H >> 4
        if h:
            match = dot(h, S) == ((1 - t) * (1 - a) ^ (1 - u) * (1 - b))
            assert cost == -4 * match
        elif H == 0:
            assert cost == -4 * (a + b)
        else:
            assert cost == 4 * (t + u - (1 - t) * a - (1 - u) * b)
    # An outside block with zero mask must admit cost zero, and
    # the same shift must preserve cost zero for every test mask.
    shifts = {s for s in PARAMETERS if table[0][s][0] == 0}
    assert shifts == set(range(8))
    for H in PARAMETERS:
        if H & 7:
            allowed = {s for s in PARAMETERS if table[H][s][0] == 0}
            shifts = {d for d in shifts if any(s ^ d in allowed for s in allowed)}
    assert shifts == {0}

    def outer(a, b):
        return sum((a * ((b >> j) & 1)) << (5 * j) for j in range(5))

    # Linear constraints on the 25 bits of a difference map.
    rows = [outer(H, K) ^ outer(K, H) for H, K in product(PARAMETERS, repeat=2)]
    assert rank(rows) == 10
    rows += [outer(H ^ 24, H) for H in PARAMETERS]
    changes = span(outer(z, z) for z in COLUMNS if z >= 8)
    assert rank(rows) == 14 and len(changes) == 1 << 11
    for z in COLUMNS[7:]:
        assert not any(dot(outer(z, z), row) for row in rows)
    for F in changes:
        for H in PARAMETERS:
            delta = syndrome((F >> (5 * j)) & 31 for j in range(5) if H >> j & 1)
            assert table[H][canonical(H) ^ delta][0] == 8 * (H == 24)
    print(
        "Mask and syndrome pairs",
        32**2,
        "allowed cross shifts",
        sorted(shifts),
        "isometric gluings",
        len(changes),
    )


if __name__ == "__main__":
    generators()
    gluing_test(frame_test())
