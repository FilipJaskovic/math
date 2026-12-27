"""The two complementary sets of indices and all four tests in the core lemma."""

from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O.")

ranks = run_path(str(Path(__file__).with_name("ranks.py")))
dot = ranks["outer"]["dot"]
outside = {19: (0, 1, 2, 3, 4, 5, 6, 12),
           27: (0, 5, 6, 11, 12, 15, 18, 21, 25, 26)}
Q = ranks["seed_core"](27)
T = tuple(i for i in range(27) if i not in outside[27])


def reduce_rows(rows, p):
    A = [[x % p for x in r] for r in rows]
    pivots = []
    for j in range(len(A[0])):
        k = len(pivots)
        i = next((i for i in range(k, len(A)) if A[i][j]), None)
        if i is None:
            continue
        A[i], A[k] = A[k], A[i]
        t = pow(A[k][j], -1, p)
        A[k] = [x*t % p for x in A[k]]
        for i in range(len(A)):
            if i != k and A[i][j]:
                A[i] = [(x-A[i][j]*y) % p for x, y in zip(A[i], A[k])]
        pivots.append(j)
    return A[:len(pivots)], pivots


def kernel(M, p, unconstrained, expected):
    R, pivots = reduce_rows(M, p)
    n = len(M[0])
    assert len(pivots) == expected
    free = [j for j in range(n) if j not in pivots]
    assert not unconstrained or pivots[0] == 0
    for v in product((-1, 0, 1), repeat=len(free)):
        if not any(v):
            continue
        x = [0]*n
        for j, a in zip(free, v):
            x[j] = a
        for j, r in zip(pivots, R):
            x[j] = (-dot(x, r)+1) % p-1
        if all(abs(a) <= 1 for a in x[unconstrained:]):
            assert all(dot(x, row) % p == 0 for row in M)
            yield x


def core(q, C):
    K = ranks["seed_core"](q)
    B = tuple(j for j in range(q) if j not in C)
    assert sorted(B+C) == list(range(q)) and len(B)*(q+49) < 49*q
    diff = [[K[i][j]-K[C[0]][j] for j in B] for i in C[1:]]
    counts = Counter()
    for e in kernel(diff, 3, 0, len(C)-1):
        a = [dot(e, [K[i][j] for j in B]) for i in C]
        if len(set(a)) == 1:
            assert a[0] == 0 and sum(e) != 0
            counts[abs(sum(e))] += 1
    assert counts == ({} if q == 19 else {2: 4, 4: 6, 8: 2})

    M = [[1]+[K[i][j] for i in B] for j in B]
    trials = []
    for p in (3, 5):
        number = 0
        for v in kernel(M, p, 1, (14 if q == 27 else 10) if p == 3 else len(B)):
            number += 1
            u = v[1:]
            c = -dot(M[next(i for i, t in enumerate(u) if t)][1:], u)
            assert (c-v[0]) % p == 0
            assert any(abs(c+dot(row[1:], u)) != p*(1-abs(x)) for row, x in zip(M, u))
        trials.append(number)
    assert trials == ([8, 0] if q == 19 else [80, 0])

    p = 1009
    assert all(p % i for i in range(2, 32))
    A = [[1]*len(B)] + [[K[i][j] for j in B] for i in C]
    R, pivots = reduce_rows(A, p)
    assert len(pivots) == len(A)
    signs = set()
    for v in product((-1, 1), repeat=len(A)):
        row = tuple(dot(v, col) % p for col in zip(*R))
        if all(x in (1, p-1) for x in row):
            signs.add(row)
    assert signs == {tuple(a*x % p for x in r) for r in A for a in (1, -1)}

    changes = {tuple(j for j, k in zip(C, C[1:]+C[:1]) if K[i][j] != K[i][k])
               for i in B}
    assert () not in changes and len(changes) == len(B)
    print("q", q, "constant tests by absolute sum", sorted(counts.items()),
          "scale trials", trials, "signs in span", len(signs), "change sets", len(changes))


if __name__ == "__main__":
    for q, C in outside.items():
        core(q, C)
