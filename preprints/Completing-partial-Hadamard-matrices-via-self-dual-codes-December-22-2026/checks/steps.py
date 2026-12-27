"""Distance steps at nine, two half sums at ten, and direct tests at width twenty."""
from collections import Counter
from itertools import combinations
from math import prod
from pathlib import Path
from random import Random
from runpy import run_path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

tools = run_path(str(Path(__file__).with_name("witnesses.py")))
available, cliques, double, orthogonal, paley, walsh = (
    tools[k] for k in ("available", "cliques", "double", "orthogonal", "paley", "walsh")
)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def product_row(F):
    return tuple(prod(x) for x in zip(*F))


def divisor(rows):
    """Gcd of the maximal minors by unimodular column operations."""
    A = [list(row) for row in rows]
    r, n = len(rows), len(rows[0])
    result = 1
    for i in range(r):
        for j in range(i+1, n):
            while A[i][j]:
                q = A[i][i] // A[i][j]
                for row in A:
                    row[i], row[j] = row[j], row[i]-q*row[j]
        assert A[i][i]
        result *= abs(A[i][i])
    return result


def nine(F):
    n = len(F[0])
    assert len(F) == n-9 and orthogonal(F)
    P = product_row(F)
    lines = available(F)
    assert lines
    if any(dot(P, r) for r in F):
        assert cliques(lines, 9)
        return 0
    g, rem = divmod(divisor([*F, P]), divisor(F))
    assert not rem and not g % 4 and not n % g
    q = n//g
    distances = {(n-s*dot(P, z))//2 for z in lines for s in (-1, 1)}
    assert distances == set(range(0, n+1, g))
    assert bool(cliques(lines, 9)) == (q > 1)
    middle = [z for z in lines if not dot(P, z)]
    assert (bool(middle) and bool(cliques(middle, 8))) == (q % 2 == 0)
    return q


def halves(F, P):
    if sum(P):
        return True
    n = len(P)
    parts = [[i for i, t in enumerate(P) if t == s] for s in (1, -1)]
    y = [0]*n
    for H in parts:
        rows = available([tuple(x[i] for i in H) for x in F])
        assert len(rows) <= 16
        if not rows:
            return True
        for i, t in zip(H, rows[0]):
            y[i] = t
    A = [tuple(x*t for x, t in zip(r, y)) for r in F]
    assert all(not sum(r) and not dot(P, r) for r in A)
    D = divisor(A)
    quotients = []
    for H in parts:
        g, rem = divmod(divisor([*A, tuple(int(i in H) for i in range(n))]), D)
        q, mod = divmod(n//2, g)
        assert not rem and not mod and not (n//4) % q
        quotients.append(q)
    return min(quotients) > 1


def direct(F):
    assert orthogonal(F)
    a = len(F[0])-len(F)
    P, lines = product_row(F), available(F)
    result = bool(lines) and bool(cliques(lines, a))
    if a == 8:
        assert result == bool(lines)
    elif a == 10:
        assert result == halves(F, P) and lines
    elif a == 11:
        assert lines and all(any(not dot(y, z) for z in lines) for y in lines)
    else:
        raise AssertionError(a)
    if a > 8:
        failed = True
        for block in combinations(lines, a-9):
            if orthogonal(block):
                partner = product_row([P, *block])
                common = [z for z in lines if all(not dot(y, z) for y in block)]
                failed &= len(common) == 1 and abs(dot(partner, common[0])) == len(P)
        assert result != failed
    return result


def paley27():
    # F_3[t]/(t^3-t+1) with little-endian ternary coefficients.
    def difference(x, y):
        return sum(((x//t-y//t) % 3)*t for t in (1, 3, 9))

    def square(x):
        a, b, c = x % 3, (x//3) % 3, x//9
        return (a*a-2*b*c) % 3+3*((2*a*b+2*b*c-c*c) % 3)+9*((b*b+2*a*c+c*c) % 3)

    sq = {square(x) for x in range(1, 27)}
    return [(1,)*28]+[(1,)+tuple(1 if difference(x, a) in sq else -1 for x in range(27))
                      for a in range(27)]


def williamson36():
    blocks = []
    for i in range(1, 5):
        row = tuple(1 if j in (0, i, 9-i) else -1 for j in range(9))
        blocks.append([row[k:]+row[:k] for k in range(9)])
    A, B, C, D = blocks

    def minus(V):
        return [tuple(-x for x in row) for row in V]

    return [a+b+c+d for block in [
        (A, B, C, D), (minus(B), A, minus(D), C),
        (minus(C), D, A, minus(B)), (minus(D), minus(C), B, A)
    ] for a, b, c, d in zip(*block)]


def main():
    masks = (0, 0xffc00, 0xf83e0, 0xc1f4c, 0x5726a, 0x64cf8,
             0xce29c, 0x3d15c, 0x7258e, 0x4d9a6, 0xaa86e, 0x939b8)
    A = [tuple(1-2*(w >> i & 1) for i in range(20)) for w in masks]
    assert orthogonal(A) and not direct(A) and nine(A[:-1]) == 1
    P, W = paley(11), walsh(8)
    for H, omit, expected in [
        (double(W, W), [0, *range(8, 16)], 2),
        (P, range(3, 12), 3),
        (walsh(16), [0, 1, 2, 3, 4, 5, 6, 8, 15], 4),
        (double(P, P), [0, 1, 3, 4, 5, 6, 12, 2, 14], 6)
    ]:
        assert orthogonal(H) and nine([r for j, r in enumerate(H) if j not in omit]) == expected
    print("nine missing, step quotients 1, 2, 3, 4, 6 and all distance sets verified")
    print("order 20, nine missing, step frequencies", sorted(Counter(nine(F) for F in combinations(A, 11)).items()))
    for a in (10, 11):
        outcomes = Counter(direct(F) for F in combinations(A, 20-a))
        assert outcomes[False] and outcomes[True]
        print("order 20, missing", a, "failures", outcomes[False], "successes", outcomes[True])
    rng = Random(26062026)
    good = 0
    for H in (P, walsh(16), paley(19), double(P, P), paley27(), walsh(32), williamson36()):
        n = len(H)
        assert orthogonal(H)
        for omit in [range(10)]+[rng.sample(range(n), 10) for _ in range(5)]:
            assert direct([r for i, r in enumerate(H) if i not in omit])
            good += 1
    print(good, "additional successful ten-row tests at widths 12 through 36")


if __name__ == "__main__":
    main()
