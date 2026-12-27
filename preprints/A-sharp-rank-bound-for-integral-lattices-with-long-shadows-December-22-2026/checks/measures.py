"""Recover faces and ordinary moments. Check a signed first layer."""

from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import prod

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def minus(y):
    return tuple(-b for b in y)


def half(x, y):
    assert all((a + b) % 2 == 0 for a, b in zip(x, y))
    return tuple((a + b) // 2 for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def norm(x):
    return dot(x, x)


def distance(x, y):
    return norm(half(x, minus(y)))


def signs(points):
    return tuple((-1) ** distance(x, points[0]) for x in points)


@lru_cache(None)
def kernels(X):
    D = norm(X[0])
    assert all(norm(x) == D for x in X)
    return tuple(
        tuple(tuple(dot(x, y) ** j for y in X) for x in X) for j in range(D + 1)
    )


@lru_cache(8000)
def moment(X, mu):
    """First nonzero moment evaluated on all pure powers from X."""
    if not any(mu):
        return norm(X[0]) + 1, ()
    for j, kernel in enumerate(kernels(X)):
        coeff = tuple(dot(row, mu) for row in kernel)
        if any(coeff):
            assert dot(mu, coeff) > 0
            return j, coeff
    raise AssertionError("Interpolation failed")


def cost(X):
    r = norm(X[0]) - moment(X, signs(X))[0]
    assert r % 2 == 0
    return r // 2


def faces(X):
    by_y = defaultdict(set)
    for v, w in product(X, repeat=2):
        x, y = half(v, w), half(v, minus(w))
        assert dot(x, y) == 0
        by_y[y].add(x)
    grouped = defaultdict(list)
    for y, points in by_y.items():
        grouped[tuple(sorted(points))].append(y)
    index = {x: i for i, x in enumerate(X)}
    for A, points in grouped.items():
        B = tuple(sorted(points))
        assert all(by_y[x] == set(B) for x in A)
        E = norm(B[0])
        assert all(norm(y) == E for y in B)
        rows = [tuple(index[add(x, y)] for x in A) for y in B]
        yield E, cost(B), A, rows, signs(B)


def external():
    # The preimage of the binary code with parity-check columns
    # 1,1,2,2,0 | 3,3. The fifth coordinate is a unit of the external
    # class. The final two make up the class whose first layer we test.
    X = tuple(
        x
        for x in product((1, -1), repeat=7)
        if x[0] * x[1] == x[2] * x[3] == x[5] * x[6]
    )
    W = tuple(x for x in X if x[:5] == (1,) * 5)
    B = tuple(x for x in X if x[-2:] == (1,) * 2)
    b, d = (1,) * 5 + (0, 0), (0,) * 5 + (1, 1)
    Xb = tuple(add(x, minus(d)) for x in B)
    Xd = tuple(add(x, minus(b)) for x in W)
    assert (cost(X), cost(Xb), cost(Xd)) == (2, 2, 1)
    assert (len(X), len(B), len(W)) == (32, 8, 2)
    assert signs(X) == tuple(prod(x) for x in X)
    assert moment(Xb, signs(Xb))[0] == 1
    for coefficient in (0, 1, 2):
        # Q(x)=(x_4+c*x_0)/8. Clear the common denominator eight.
        nu = tuple(prod(x) * (x[4] + coefficient * x[0]) for x in X)
        assert moment(X, nu)[0] == 2
        layers = Counter()
        first = []
        for x, v in zip(X, nu):
            p = half(X[0], minus(x))
            i = dot(p, d)
            layers[i] += v
            if i == 1:
                first.append((p, -v))
                assert all(abs(dot(p, y)) == 1 for y in Xd)
        assert layers == {0: 8, 1: -16, 2: 8}
        assert all(sum(v * p[i] for p, v in first) == 8 for i in (5, 6))
        for x, y in product(Xd, repeat=2):
            assert sum(v * dot(p, x) * dot(p, y) for p, v in first) == 8 * dot(x, y)
        counts = Counter(v for p, v in first)
        assert (0 in counts) == (coefficient == 1)
        assert (min(counts) < 0) == (coefficient == 2)
        print("First layer with denominator 8", sorted(counts.items()))


if __name__ == "__main__":
    external()
