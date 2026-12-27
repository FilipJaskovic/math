"""Field counts and exact diagonal transfers, including composite exponents."""

from fractions import Fraction
from itertools import combinations, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def distance_ratio(p):
    return {2: Fraction(11, 100), 3: Fraction(3, 19), 5: Fraction(1, 5)}[p]


def verify_counts():
    # Bound the volume at the smallest possible alphabet in each case.
    table = [
        (2, 36, 4, Fraction(39, 178), range(8, 36, 8), Fraction(1, 2), 28),
        (3, 32, 5, Fraction(29, 144), range(12, 32, 12), Fraction(1, 6), 20),
        (5, 44, 9, Fraction(3, 20), range(12, 44, 2), Fraction(17, 20), 16),
    ]
    tested = 0
    for p, n0, mode, bound, lengths, last, copies in table:
        t = distance_ratio(p)
        x, y = t.as_integer_ratio()
        assert copies * t >= 3
        assert (p - 1)**(2*x) * y**(2*y) < p**y * x**(2*x) * (y-x)**(2*y-2*x)
        assert mode == (n0 + 1) * x // y
        assert comb(n0, mode) * t**mode * (1 - t)**(n0 - mode) <= bound
        assert bound == (p - 1) * (1 - t / ((p - 1) * (1 - t))) / p**2
        for n in lengths:
            v = sum(comb(n, i) * (p - 1)**i for i in range(n * x // y + 1))
            assert v <= last * (p - 1) * p**(n // 2 - 2)
            tested += 1
    for p, r in product((2, 3, 5), (1, 2, 3)):
        words = list(product(range(p), repeat=r))
        count = sum(dot(u, v) % p == 0 for u in words for v in words) - 1
        assert count == (p**r - 1) * (p ** (r - 1) + 1)
    print("Transfer counts: 9 split spaces, 3 distance bounds,", tested, "short volume checks")


def duals(rows, p):
    """Solve for the dual vectors by reducing the rows with a change of basis."""
    n = len(rows[0])
    r = len(rows)
    matrix = [list(row) + [int(i == j) for j in range(r)] for i, row in enumerate(rows)]
    pivots = []
    for col in range(n):
        k = len(pivots)
        pivot = next((i for i in range(k, r) if matrix[i][col] % p), None)
        if pivot is None:
            continue
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        factor = pow(matrix[k][col], -1, p)
        matrix[k] = [factor * x % p for x in matrix[k]]
        for i in range(r):
            if i != k:
                a = matrix[i][col]
                matrix[i] = [(x - a * y) % p for x, y in zip(matrix[i], matrix[k])]
        pivots.append(col)
    assert len(pivots) == r
    vectors = [[0] * n for _ in rows]
    for i, col in enumerate(pivots):
        for j in range(r):
            vectors[j][col] = matrix[i][n + j]
    for j, v in enumerate(vectors):
        assert all(dot(w, v) % p == int(i == j) for i, w in enumerate(rows))
    return vectors


def seed(n, p):
    if p == 2:
        block = [[1] * 8] + [[x >> j & 1 for x in range(8)] for j in range(3)]
    elif p == 5 and n == 10:
        block = [[1, 2]]
    else:
        q = {3: 11, 5: 19}[p]
        squares = {i**2 % q for i in range(1, q)}
        block = [[1] * (q + 1)] + [
            [1] + [1 if (i - j) % q in squares else -1 for j in range(q)]
            for i in range((q - 1) // 2)
        ]
    b = len(block[0])
    assert n % b == 0
    rows = [
        [0] * j + row + [0] * (n - b - j)
        for j in range(0, n, b)
        for row in block
    ]
    if p == 5 and n == 10:
        # Intersect with 1^perp and adjoin 1. No word of weight 1 or 2
        # can have both zero dot product with 1 and zero norm at odd p.
        ref = rows[0]
        a = pow(sum(ref), -1, p)
        rows = [[1] * n] + [
            [(x - sum(v) * a * y) % p for x, y in zip(v, ref)] for v in rows[1:]
        ]
        for x, y in product(range(p), repeat=2):
            assert (x + y) % p or (x**2 + y**2) % p or x == y == 0
    elif p == 5:
        # Minimum distance > 4 iff every four columns of this self-dual
        # generator are independent. Independence is checked by duals().
        assert b == n == 20
        for cols in combinations(zip(*rows), 4):
            duals(cols, p)
    else:
        weights = [
            sum(dot(a, col) % p != 0 for col in zip(*block))
            for a in product(range(p), repeat=len(block))
            if any(a)
        ]
        assert min(weights) > distance_ratio(p) * n
        rows[0] = [1] * n
    assert len(rows) == n // 2
    return rows


def lift(n, p, modulus):
    rows = seed(n, p)
    dual = duals(rows, p)
    size = len(rows)
    q = p
    while True:
        assert rows[0] == [1] * n
        for u in rows:
            assert all(dot(u, v) % q == 0 for v in rows)
            assert dot(u, u) % ((2 if p == 2 else 1) * q) == 0
        if q == modulus:
            return rows
        assert modulus % (q * p) == 0
        corrections = [[0] * n]
        for i, v in enumerate(rows[1:], 1):
            t = [-dot(v, u) // q % p for u in rows[:i]]
            if p == 2:
                t.append((-dot(v, v) // (2 * q) - (q == 2) * t[0]) % p)
            else:
                t.append(-dot(v, v) // q * pow(2, -1, p) % p)
            corrections.append([dot(t, col[: i + 1]) % p for col in zip(*dual)])
        assert len(corrections) == size
        rows = [[x + q * y for x, y in zip(v, e)] for v, e in zip(rows, corrections)]
        q *= p


def check(n, m, factors):
    matrices = []
    for p, q in factors:
        matrices.append((lift(n, p, q), m // q * pow(m // q, -1, q)))
    rows = [
        [sum(mat[i][j] * c for mat, c in matrices) % m for j in range(n)]
        for i in range(n // 2)
    ]
    assert rows[0] == [1] * n
    for v in rows:
        assert all(dot(v, u) % m == 0 for u in rows)
        if m % 2 == 0:
            assert dot(v, v) % (2 * m) == 0
        # All pairings arising from a characteristic covector obey a = m*b mod 2.
        for b in (0, 1):
            a = m * b % 2
            assert (dot(v, v) // m * b - sum(v) // m * a) % 2 == 0
    return rows


if __name__ == "__main__":
    verify_counts()
    cases = {
        2: (8, [(2, 2)]), 3: (12, [(3, 3)]), 4: (8, [(2, 4)]),
        5: (20, [(5, 5)]), 6: (24, [(2, 2), (3, 3)]),
        8: (16, [(2, 8)]), 9: (36, [(3, 9)]),
        12: (24, [(2, 4), (3, 3)]), 16: (32, [(2, 16)]),
    }
    for m, (n, factors) in cases.items():
        check(n, m, factors)
    check(10, 5, [(5, 5)])
    print("Lifted Gram, distance and characteristic checks at exponents", list(cases), "(two lengths at 5)")
