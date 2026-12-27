"""Independent witnesses for every new positive completion count through ten rows."""
from fractions import Fraction
from itertools import combinations, product
from math import lcm

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def orthogonal(rows):
    n = len(rows[0])
    assert all(len(x) == n and set(x) <= {-1, 1} for x in rows)
    return all(not sum(a*b for a, b in zip(x, y)) for x, y in combinations(rows, 2))


def available(F):
    """Solve Fv = 0 by rational row reduction, trying signs at free coordinates."""
    n = len(F[0])
    basis = {}
    for x in F:
        r = list(x)
        for i, b in basis.items():
            if r[i]:
                r = [y-r[i]*z for y, z in zip(r, b)]
        i = next((j for j, t in enumerate(r) if t), None)
        if i is None:
            continue
        r = [z/Fraction(r[i]) for z in r]
        for j, y in basis.items():
            if y[i]:
                basis[j] = [t-y[i]*z for t, z in zip(y, r)]
        basis[i] = r
    free = [j for j in range(n) if j not in basis]
    if not free:
        return []
    den = lcm(*(b[i].denominator for b in basis.values() for i in free))
    pivots = {j: [-int(y[i]*den) for i in free] for j, y in basis.items()}
    lines = []
    for tail in product((1, -1), repeat=len(free)-1):
        v = [0]*n
        for j, s in zip(free, (1, *tail)):
            v[j] = s
        for j, y in pivots.items():
            t = sum(s*z for s, z in zip((1, *tail), y))
            if abs(t) != den:
                break
            v[j] = t//den
        else:
            assert all(not sum(a*b for a, b in zip(x, v)) for x in F)
            lines.append(tuple(v))
    return lines


def cliques(rows, need, first=False):
    """Yield the orthogonal subsets, ordered only for the enumeration."""
    n = len(rows[0])
    mask = [sum(1 << i for i, x in enumerate(r) if x < 0) for r in rows]
    upper = [set(j for j in range(i+1, len(rows)) if 2*(x ^ mask[j]).bit_count() == n)
             for i, x in enumerate(mask)]

    def extend(candidates, k):
        if k == 0:
            yield ()
        elif len(candidates) >= k:
            for i in sorted(candidates):
                for rest in extend(candidates & upper[i], k-1):
                    yield (i, *rest)

    gen = extend(set(range(len(rows))), need)
    if first:
        return [rows[i] for i in next(gen)]
    return sum(1 for _ in gen)


def walsh(n):
    assert not n & (n-1)
    return [tuple((-1)**((i & j).bit_count()) for j in range(n)) for i in range(n)]


def paley(p):
    sq = {j*j % p for j in range(1, p)}
    return [(1,)*(p+1)]+[(1,)+tuple(1 if (x-i) % p in sq else -1 for x in range(p))
                         for i in range(p)]


def double(A, B):
    return [x+y for x, y in zip(A, B)]+[x+tuple(-t for t in y) for x, y in zip(A, B)]


def reorder(H, start):
    return [H[i] for i in [*start, *(j for j in range(len(H)) if j not in start)]]


def sixty():
    # Build A and B of order 24. A starts with four Walsh rows, each sign repeated six times.
    top = [tuple(x for t in row for x in [t]*6) for row in walsh(4)]
    P = paley(11)
    perm = sorted(range(12), key=lambda j: -P[1][j])
    W = [tuple(r[j] for j in perm) for r in P]
    A = reorder(double(W, W), [0, 1, 12, 13])
    assert set(A[:4]) == set(top)
    # First six rows of an order-12 matrix. Complete them by a six-clique.
    columns = [(1,)*6, (1,)*6, (1,)*3+(-1,)*3]
    for i, j in product(range(3), repeat=2):
        columns.append(tuple(-1 if k == j else 1 for k in range(3))+
                       tuple(1 if k == i else -1 for k in range(3)))
    X = list(zip(*columns))
    assert orthogonal(X)
    Q = X+cliques(available(X), 6, first=True)
    B = [tuple(y for x in r for y in (x, s*x)) for s in (1, -1) for r in Q]
    return [x+y for x, y in zip(A, A)]+[x+tuple(-t for t in x) for x in B]


def cases():
    # Expected count, Walsh order, omitted row indices.
    for c, n, rows in [
        (1, 4, [0]),
        (2, 4, range(4)),
        (3, 16, [0, 1, 2, 4, 8, 9, 14]),
        (4, 32, [0, 1, 2, 3, 4, 8, 16, 28]),
        (5, 64, [0, 1, 2, 4, 8, 16, 17, 32, 38, 56]),
        (6, 8, [0, 1, 2, 4, 6, 7]),
        (10, 16, [0, 1, 2, 4, 8, 10, 13, 14]),
        (14, 32, [0, 1, 2, 4, 8, 12, 16, 21, 26, 28]),
        (16, 32, [0, 1, 2, 4, 8, 16, 18, 21, 26, 28]),
        (22, 16, [0, 1, 2, 3, 4, 8, 9, 13, 14]),
        (24, 16, [0, 1, 2, 4, 8, 12, 13, 14]),
        (30, 8, [0, 1, 2, 3, 4, 5, 7]),
        (32, 32, [0, 1, 2, 4, 8, 16, 20, 25, 26, 28]),
        (36, 32, [0, 1, 2, 4, 8, 16, 17, 22, 26, 28]),
        (46, 16, [0, 1, 2, 4, 5, 6, 8, 13, 14, 15]),
        (104, 16, [0, 1, 2, 4, 6, 8, 10, 11, 13, 14]),
        (120, 32, [0, 1, 2, 4, 8, 16, 24, 25, 26, 28]),
        (480, 8, range(8)),
        (864, 16, [0, 1, 2, 4, 7, 8, 11, 12, 13, 14]),
    ]:
        yield c, walsh(n), rows
    P, W, V = paley(11), walsh(8), walsh(16)
    yield 8, P, range(8)
    yield 12, double(P, P), [0, 1, 3, 4, 5, 6, 12, 13, 15]
    yield 48, double(W, reorder(W, [0, 1, 2, 3, 4, 5, 7, 6])), range(8)
    yield 60, sixty(), [*range(4), *range(24, 30)]
    yield 72, P, range(3, 12)
    yield 80, double(reorder(V, [0, 4, 2, 6, 1, 5]), reorder(V, [0, 8, 4, 2, 1, 9])), [
        *range(6), *range(18, 22)]
    yield 240, double(reorder(V, [0, 4, 2, 1, 7]), reorder(V, [0, 8, 4, 2, 1])), [
        *range(5), *range(16, 21)]
    yield 1440, P, range(2, 12)


def witnesses():
    result = {}
    for c, H, omit in cases():
        n, d = len(H), len(omit)
        assert len(H[0]) == n and orthogonal(H)
        F = [r for i, r in enumerate(H) if i not in omit]
        if not F:
            F = [(0,)*n]
        lines = available(F)
        assert cliques(lines, d) == c, (c, d, n)
        assert c not in result
        result[c] = d
    assert len(result) == 27
    for d in sorted(set(result.values())):
        print("first at", d, "missing", sorted(c for c, r in result.items() if r == d))


if __name__ == "__main__":
    witnesses()
