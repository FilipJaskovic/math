"""Independent even-modulus check of the incidence and lift conditions."""

from collections import Counter
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")


def dot(v, w):
    return sum(x * y for x, y in zip(v, w))


def seed(m):
    # The quaternion (1,1,1,2) has norm 7, equal to -1 mod 4 and mod 8.
    b = ((1, -1, -1, -2), (1, 1, -2, 1), (1, 2, 1, -1), (2, -1, 1, 1))
    graph = [v + tuple(dot(row, v) % m for row in b) for v in product(range(m), repeat=4)]
    for blocks in product(graph, repeat=m // 2):
        yield sum(blocks, ())


def complete(m, rows):
    code = {x for x in seed(m) if all(dot(x, v) % m == 0 for v in rows)}
    for v in rows:
        if v not in code:
            code = {
                tuple((a + t * b) % m for a, b in zip(x, v))
                for x in code
                for t in range(m)
            }
    assert len(code) == m ** (2 * m)
    assert all(dot(x, x) % (2 * m) == 0 for x in code)
    assert all(v in code for v in rows)
    return code


def lifts(m, w):
    """Minimum squared length in the required sum class and its multiplicity."""
    x = [a if 2 * a <= m else a - m for a in w]
    maximum = max(map(abs, x))
    count = sum(abs(a) == maximum for a in x)
    norm = dot(x, x)
    if 2 * maximum == m:
        return norm, 2 ** (count - 1)
    if sum(x) % (2 * m) == m:
        return norm, 1
    return norm + m * (m - 2 * maximum), count if maximum else 2 * count


def check(m, repeated):
    n = 4 * m
    rows = [tuple(1 - ((i & j).bit_count() % 2) for j in range(n)) for i in range(n)]
    prescribed = rows[:]
    if repeated:
        prescribed = rows[:8] + [tuple(2 * (j in (0, 8)) for j in range(n))]
    code = complete(m, prescribed)
    incidence = [x for x in code if max(x) == 1 and sum(x) == n // 2]
    assert all(dot(x, y) == m for x in rows[1:] for y in rows[1:] if x != y)
    r = n - 1 - len(incidence) // 2
    counts = Counter()
    for w in code:
        norm, multiplicity = lifts(m, w)
        assert (norm - m**2) % (2 * m) == 0
        counts[norm] += multiplicity
    mu = min(counts)
    d = (m**2 - mu) // (2 * m)
    assert (d, r) == ((1, 8) if repeated else (0, 0))
    assert counts[mu] % (1 << max(0, n - 1 - 12 * d)) == 0
    return m, d, r, counts[mu]


if __name__ == "__main__":
    print("Type II (m, d, r, number of minimizing lifts):",
          [check(2, False), check(4, False), check(4, True)])
