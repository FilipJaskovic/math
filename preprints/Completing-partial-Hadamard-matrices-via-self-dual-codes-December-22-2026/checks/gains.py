"""Check the exact gains 0, 3, 9, 23 for the order-28 replacement.

Each sign line has a unique representative with initial sign +1.
Bit i of an integer marks a minus in coordinate i, starting at zero.
Only the upper bound nine requires enumerating signs.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

source = run_path(str(Path(__file__).with_name("verify.py")))
dot = source["dot"]
H = source["paley"]()
R = [tuple(int(c) - 2 for c in r) for r in source["TABLE"].splitlines()]


def basis(matrix, p=7):
    """Echelon basis in order of entering rows, keeping early independent rows."""
    pivots = []
    for row in matrix:
        v = [x % p for x in row]
        for j, u in pivots:
            v = [(a - v[j] * b) % p for a, b in zip(v, u)]
        i = next((k for k, x in enumerate(v) if x), None)
        if i is not None:
            inv = pow(v[i], -1, p)
            pivots.append((i, [x * inv % p for x in v]))
    return [v for i, v in pivots]


def projective(y):
    c = next((b for b in y if b % 7), 0)
    assert c
    s = pow(c, -1, 7)
    return tuple(x * s % 7 for x in y)


def bits(x):
    return sum((c < 0) << i for i, c in enumerate(x))


def perpendicular(a, b):
    return (a ^ b).bit_count() == 14


def witnesses():
    # The leading 3-by-3 minor of R F^T is nonsingular and spans the product.
    A = [[dot(u, v) % 7 for v in H[5:]] for u in R]
    assert [r[:3] for r in A[:3]] == [[2, 0, 0], [2, 1, 6], [0, 2, 6]]
    assert len(basis(A)) == 3
    assert len({tuple(s * a % 7 for a in c) for c in zip(*A) for s in (-1, 1)}) == 46
    for b, s in enumerate(
        (
            "78bd44a d51b706 cbc95d0",
            "399f740 b7aa234 d3cdc28 76e51d0 cc4f3a4 5f35a06 620767e f03b8e2 3459e9c",
        ),
        1,
    ):
        nums = [int(t, 16) for t in s.split()]
        assert all(0 <= a < 2**28 and a % 2 == 0 for a in nums)
        rows = [tuple(1 - 2 * (a >> i & 1) for i in range(28)) for a in nums]
        assert all(not dot(x, y) for x, y in combinations(H[:5] + rows, 2))
        assert len(basis([[dot(r, x) for r in R] for x in rows])) == b
        assert len(rows) == 3**b
    print("Gains 3, 9, 23 attained at ranks 1, 2, 3")


def candidates():
    """Join signs of length fourteen by their five integer inner products."""

    def halves(columns, normalized):
        for v in product((-1, 1), repeat=14 - normalized):
            x = (1,) * normalized + v
            yield tuple(dot(h, x) for h in columns), x

    match = defaultdict(list)
    for k, x in halves([r[:14] for r in H[:5]], 1):
        match[k].append(x)
    for k, y in halves([r[14:] for r in H[:5]], 0):
        for x in match.get(tuple(-i for i in k), ()):
            yield x + y


def points():
    # Orthogonal to the first five rows, so nine coordinates suffice.
    assert len(basis(H[:5])) == 5
    A = basis(H[:5] + R)
    assert len(A) == 14
    P = defaultdict(list)
    for x in candidates():
        y = tuple(dot(a, x) % 7 for a in A[5:])
        P[projective(y)].append(bits(x))
    assert Counter(map(len, P.values())) == {1: 129841, 2: 1593, 3: 8}
    assert len({x for xs in P.values() for x in xs}) == 133051
    assert all(perpendicular(a, b) for xs in P.values() for a, b in combinations(xs, 2))
    print(
        "133051 sign lines. Projective multiplicities 129841 single, 1593 double, 8 triple"
    )
    return P


def two_pairs(P):
    """Two distinct projective points each used at least twice."""
    pairs = [(u, a, b) for u, words in P.items() for a, b in combinations(words, 2)]
    assert len(pairs) == 1617
    hist = Counter()
    for (u, a, b), (v, c, d) in combinations(pairs, 2):
        if u == v or not (
            perpendicular(a, c)
            and perpendicular(a, d)
            and perpendicular(b, c)
            and perpendicular(b, d)
        ):
            continue
        tags = [u, v] + [
            projective(tuple((x + t * y) % 7 for x, y in zip(u, v)))
            for t in range(1, 7)
        ]
        assert len(set(tags)) == 8
        pool = [a, b, c, d]
        for tag in tags:
            for z in P.get(tag, ()):
                if (
                    perpendicular(z, a)
                    and perpendicular(z, b)
                    and perpendicular(z, c)
                    and perpendicular(z, d)
                ):
                    pool.append(z)
        assert all(perpendicular(x, y) for x, y in combinations(pool, 2))
        hist[len(pool)] += 1
    assert hist == {4: 37692, 5: 7116, 6: 1003, 7: 136, 8: 22, 9: 10}
    print(
        "Two repeated points,",
        sum(hist.values()),
        "eligible pair choices, maximum",
        max(hist),
    )


def three_at_one(P):
    """Group other orthogonal rows by the line through a fixed triple."""
    hist = Counter()
    for u, xs in P.items():
        if len(xs) != 3:
            continue
        a, b, c = xs
        i = next(i for i, v in enumerate(u) if v)
        assert u[i] == 1
        lines = Counter()
        for v, words in P.items():
            for z in words:
                if perpendicular(z, a) and perpendicular(z, b) and perpendicular(z, c):
                    r = projective(tuple((x - v[i] * y) % 7 for x, y in zip(v, u)))
                    lines[r] += 1
        hist.update(s + 3 for s in lines.values())
    assert hist == {4: 16152, 5: 1634, 6: 178, 7: 18, 8: 1}
    print(
        "One triple,", sum(hist.values()), "nonempty continuations, maximum", max(hist)
    )


if __name__ == "__main__":
    witnesses()
    P = points()
    two_pairs(P)
    three_at_one(P)
