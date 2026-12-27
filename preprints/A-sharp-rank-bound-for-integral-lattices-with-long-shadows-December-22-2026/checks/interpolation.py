"""Check the two-face inequalities by polynomial separation and Taylor reconstruction.

Rank computations use only primitive integer row operations.  All faces and
all sign characters of the group of half differences are obtained from X.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, gcd
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

m = run_path(str(Path(__file__).with_name("measures.py")))
s = run_path(str(Path(__file__).with_name("signs.py")))
faces, dot, norm, signs, moment, cost = (
    m[k] for k in ("faces", "dot", "norm", "signs", "moment", "cost")
)


def reduce_row(v, basis):
    for j, e in basis:
        if v[j]:
            a, b = v[j], e[j]
            v = tuple(b * x - a * y for x, y in zip(v, e))
            d = gcd(*v)
            if d > 1:
                v = tuple(x // d for x in v)
    return v


@lru_cache(None)
def filtration(X):
    # Multiply a basis modulo the preceding piece by each coordinate.
    cols = tuple(zip(*X))
    basis = []
    new = [(1,) * len(X)]
    sizes = []
    while len(basis) < len(X):
        additions = []
        for v in new:
            w = reduce_row(v, basis)
            if any(w):
                basis.append((next(i for i, e in enumerate(w) if e), w))
                additions.append(w)
        assert additions
        sizes.append(len(basis))
        new = [tuple(a * b for a, b in zip(v, col)) for v in additions for col in cols]
    return [basis[:i] for i in sizes]


@lru_cache(50000)
def degree(X, f):
    for i, basis in enumerate(filtration(X)):
        if not any(reduce_row(f, basis)):
            return i
    raise AssertionError("Incomplete interpolation basis")


@lru_cache(None)
def exponents(X, A):
    tab = []
    for x in A:
        e = tuple(norm(x) - dot(v, x) for v in X)
        assert all(0 <= a <= 2 * norm(x) and not a % 2 for a in e)
        tab.append(tuple(a // 2 for a in e))
    return tab


@lru_cache(None)
def separator(A, xi):
    # An annihilator of the preceding degree obtained by back substitution.
    d = degree(A, xi)
    rows = filtration(A)[d - 1] if d else []
    res = reduce_row(xi, rows)
    i = next(i for i, t in enumerate(res) if t)
    w = tuple(int(i == k) for k in range(len(A)))
    for j, b in reversed(rows):
        c = dot(b, w)
        w = tuple(b[j] * v - c * (k == j) for k, v in enumerate(w))
        f = gcd(*w)
        w = tuple(t // f for t in w)
    assert all(dot(w, b) == 0 for j, b in rows) and dot(w, xi)
    return w, d


def recover(X, A, B, ma, mb, mu, j, ell, counts):
    n = norm(A[0])
    k = max(0, n - ell)
    t = moment(B, mb)[1]
    i = next(i for i, c in enumerate(t) if c)
    y = B[i]
    weights = tuple(z * dot(v, y) ** j for v, z in zip(X, mu))
    xi = tuple(e * z for e, z in zip(signs(A), ma))
    nu, d = separator(A, xi)
    G = [0] * (n + 1)
    columns = [[] for _ in range(ell + 1)]
    for row, e, a, u in zip(exponents(X, A), signs(A), ma, nu):
        g = [0] * (n + 1)
        for exponent, z in zip(row, weights):
            g[exponent] += z
        assert g[0] == a * t[i]
        G = [v + e * u * z for v, z in zip(G, g)]
        # Divide exactly by (1-Z)^k, storing coefficients in ascending order.
        q = g.copy()
        for _ in range(k):
            for h in range(1, len(q)):
                q[h] += q[h - 1]
            assert q.pop() == 0
        assert len(q) - 1 <= ell
        values = []
        for h in range(ell + 1):
            diff = sum((-1) ** (z - h) * comb(z, h) * g[z] for z in range(h, n + 1))
            columns[h].append(e * diff)
            values.append(
                sum((-1) ** (z - h) * comb(z, h) * q[z] for z in range(h, len(q)))
            )
        assert sum(values) == g[0]
        counts["Taylor reconstructions"] += 1
    assert G[0] == t[i] * dot(nu, xi) != 0
    for root, order in [(1, k), (-1, d)]:
        for h in range(order):
            assert (
                sum(v * comb(z, h) * root ** (z - h) for z, v in enumerate(G) if z >= h)
                == 0
            )
    counts["dual polynomials"] += 1
    for h, column in enumerate(columns):
        assert degree(A, tuple(column)) <= h
        counts["jet degrees"] += 1


def verify(X, counts):
    X = tuple(X)
    D = norm(X[0])
    data = []
    for _, ub, A, rows, sb in faces(X):
        # Recover the other factor by subtracting the fixed first entry.
        B = tuple(tuple(a - b for a, b in zip(X[row[0]], A[0])) for row in rows)
        assert signs(B) == sb
        data.append((A, B, rows, cost(A), ub))
    for t in s["character_masks"](X):
        mu = tuple(e * (1 - 2 * ((t >> i) & 1)) for i, e in enumerate(signs(X)))
        R = D - moment(X, mu)[0]
        for A, B, rows, ua, ub in data:
            u = mu[rows[0][0]]
            ma = tuple(u * mu[x] for x in rows[0])
            mb = tuple(u * mu[row[0]] for row in rows)
            assert all(
                mu[x] == u * a * b for b, row in zip(mb, rows) for x, a in zip(row, ma)
            )
            ra = norm(A[0]) - moment(A, ma)[0]
            j = moment(B, mb)[0]
            rb = norm(B[0]) - j
            xi = tuple(a * e for a, e in zip(ma, signs(A)))
            d = degree(A, xi)
            assert abs(2 * ua - ra) <= d <= R - rb
            assert ua + ub <= R
            counts["splittings"] += 1
            counts["nonzero lower equality"] += d == abs(2 * ua - ra) > 0
            counts["nonzero upper equality"] += d == R - rb > 0
            counts["two positive parts tight"] += ua + ub == R and ua * ub > 0
            counts["negative order allowance"] += R - rb > norm(A[0])
            counts["constant quotient"] += R - rb == 0
            if norm(A[0]) and norm(B[0]):
                recover(X, A, B, ma, mb, tuple(u * x for x in mu), j, R - rb, counts)


def main():
    cross = [
        tuple(2 * t * (i == j) for i in range(5)) for j in range(5) for t in (-1, 1)
    ]
    d4 = [x for x in product((-1, 1), repeat=4) if x.count(-1) % 2 == 0]
    h7 = [
        x
        for x in product((-1, 1), repeat=7)
        if all(
            sum(x[i - 1] < 0 for i in range(1, 8) if i & j) % 2 == 0 for j in (1, 2, 4)
        )
    ]
    ternary = [x for x in product((-1, 1), repeat=6) if x.count(-1) % 3 == 0]
    counts = Counter()
    for X in (
        cross,
        [x + (a,) for x in ((1,) * 3, (-1,) * 3) for a in (-1, 1)],
        d4,
        h7,
        ternary,
        [x + (a,) for a in (-1, 1) for x in d4],
        [x + (a,) * 3 for a in (-1, 1) for x in d4],
        [x + y for x in d4 for y in d4],
    ):
        verify(X, counts)
    assert all(counts.values())
    print("Interpolation on every face", sorted(counts.items()))


if __name__ == "__main__":
    main()
