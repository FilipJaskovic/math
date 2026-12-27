"""Line sums, small exhaustive checks, and paths over prime and composite rings."""

from itertools import combinations, product
from math import prod

if not __debug__:
    raise SystemExit("Use Python without -O.")


def integer_tests():
    for r in range(3, 202, 2):
        pairs = {
            (a, b)
            for a in range(-r, r + 1)
            for b in range(-r + abs(a), r - abs(a) + 1)
            if (a - r * b - r) % (r * r + 1) == 0
        }
        assert pairs == {(r, 0), (0, -1), (-1, r - 1)}
        K = (r - 1) // 2
        m = (r * r + 1) // 2
        jumps = {
            (c, d, a)
            for c in (-r, -1, 1, r)
            for d in (1, r)
            for a in range(1, K + 1)
            if (d - c - 2 * a) % m == 0
        }
        assert jumps == {(-1, 1, 1), (1, r, K)}


def classes(r):
    # For 9 represent a+bi by a+3b, with i^2=-1.
    def add(x, y):
        if r == 9:
            return (x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)
        return (x + y) % r

    def mul(x, y):
        if r == 9:
            a, b = x % 3, x // 3
            c, d = y % 3, y // 3
            return (a * c - b * d) % 3 + 3 * ((a * d + b * c) % 3)
        return (x * y) % r

    F = range(r)

    def translates(graph):
        return [frozenset(r * x + add(graph[x], b) for x in F) for b in F]

    S = [[frozenset(r * x + y for y in F) for x in F]]
    K = (r - 1) // 2
    if r == 9:
        squares = {mul(x, x) for x in F}
        slopes = [0] + [v for v in F if v not in squares][: K - 2]
    else:
        slopes = list(range(K - 1))
    for a in slopes:
        S.append(translates([mul(a, x) for x in F]))
    assert len(S) == K
    if r == 9:
        f = [mul(x, mul(x, x)) for x in F]
        assert all(any(f[x] != add(mul(a, x), b) for x in F) for a in F for b in F)
    else:
        f = [mul(K, x) for x in F]
    chosen = {r * x + f[x] for x in F}
    assert all(len(chosen & line) == 1 for group in S for line in group)
    S.append(translates(f))
    for group in S:
        assert set().union(*group) == set(range(r * r))
        assert len(group) == r and all(len(line) == r for line in group)
    for a, b in combinations(S, 2):
        assert all(len(x & y) == 1 for x in a for y in b)
    return S


def factors(m):
    p = 2
    while m > 1:
        while m % p == 0:
            yield p
            m //= p
        p += 1


def path(r):
    S = classes(r)
    N = r * r + 1
    m = N // 2
    inv = pow(r, -1, m)
    decode = {1: (1, 1), m - 1: (-1, -1), r: (1, -1), m - r: (-1, 1)}
    assert len(decode) == 4
    masks = {0, ((1 << N) - 1) << N}
    final_coeff = []
    for point in range(r * r):
        through = [next(line for line in group if point in line) for group in S]
        # Form a vector of U by summing centered indicators. Recover the real
        # row from the four residues and check the other projection separately.
        u = [
            (1 - 2 * inv * sum(int(j in line) - inv for line in through)) % m
            for j in range(r * r)
        ] + [1]
        x, y = zip(*(decode[t] for t in u))
        assert sum(x) == sum(y) == 0
        v = [(a + b - r * (a - b)) // 2 for a, b in zip(x, y)]
        assert all((u[j] * v[j]) % m == 1 for j in range(N))
        assert all(sum(v[j] for j in line) % m == r for group in S for line in group)
        for word in (x + y, y + tuple(-t for t in x)):
            assert sum(word) == 0
            masks.add(sum((t < 0) << i for i, t in enumerate(word)))
        j = S[-1].index(through[-1])
        final_coeff.append(
            tuple((-2 * inv * ((i == j) - (j == r - 1))) % m for i in range(r - 1))
        )
    assert len(masks) == 2 * N
    assert all((x ^ y).bit_count() == N for x, y in combinations(masks, 2))
    factors_m = list(factors(m))
    strides = [m] * (r - 1)
    old = 2
    for j in range(r - 1):
        for p in factors_m:
            strides[j] //= p
            t = 2 + 2 * sum(
                all(c % d == 0 for c, d in zip(row, strides)) for row in final_coeff
            )
            expected = (
                old
                if strides[j] > 1
                else (2 * N if j == r - 2 else 2 + 2 * r * (j + 1))
            )
            assert t == expected
            old = t
    assert prod(factors_m) == m and old == 2 * N
    assert (r - 1) * len(S) == m - 1
    print("r =", r, "modulus", m, "steps", (m - 1) * len(factors_m), "rows", len(masks))


def exhaustive_three():
    # Test every normalized candidate by direct span membership, with no row formula.
    half = [
        tuple(1 - 2 * (i in neg) for i in range(10))
        for neg in combinations(range(9), 5)
    ]
    words = [
        (
            tuple((2 * a - b) % 5 for a, b in zip(x, y)),
            tuple((2 * b - a) % 5 for a, b in zip(x, y)),
        )
        for x in half
        for y in half
    ]
    assert len(words) == 15876

    def ell(T):
        return tuple((int(i in T) - 2) % 5 for i in range(9)) + (0,)

    def plus(u, v, c=1):
        return tuple((a + c * b) % 5 for a, b in zip(u, v))

    def count(basis):
        # The infinity coordinate is fixed at 1.
        span = {(1,) * 10}
        for v in basis:
            span = {plus(u, v, c) for u in span for c in range(5)}
        assert len(span) == 5 ** len(basis)
        return 2 + 2 * sum(
            u in span and all(sum(x * y for x, y in zip(v, b)) % 5 == 0 for b in basis)
            for u, v in words
        )

    S, e = classes(3)
    old = [ell(T) for T in S[:2]]
    assert [count(old[:j]) for j in range(3)] == [2, 2, 2]
    a, b = map(ell, e[:2])
    line_counts = [count(old + [w]) for w in [b] + [plus(a, b, c) for c in range(5)]]
    assert sorted(line_counts) == [2, 2, 2, 8, 8, 8]
    assert count(old + [a, b]) == 20
    # All 27 choices of a transversal against the single old class.
    for T in product(*S):
        assert count(old + [ell(T)]) == 8
    print(
        "Order 20. All 15876 candidates, six intermediate subspaces and all 27 first transversals."
    )


if __name__ == "__main__":
    integer_tests()
    exhaustive_three()
    for r in (3, 5, 7, 9, 11, 13, 17, 19):
        path(r)
