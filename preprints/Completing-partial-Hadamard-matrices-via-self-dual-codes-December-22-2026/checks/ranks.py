"""Exact seed ranks, simultaneous bases and the two-core recursion."""

from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

base = run_path(str(Path(__file__).with_name("gains.py")))
H, dot, basis = (base[t] for t in ("H", "dot", "basis"))
S = [
    [v * (1 if i == 0 else -1) - int(i == j) for j, v in enumerate(row)]
    for i, row in enumerate(H)
]
Q = [r[1:] for r in S[1:]]
def rank(matrix):
    """Ternary elimination with positive and negative supports packed separately."""
    pivots = {}
    for v in matrix:
        pos = sum(1 << j for j, x in enumerate(v) if x % 3 == 1)
        neg = sum(1 << j for j, x in enumerate(v) if x % 3 == 2)
        while pos | neg:
            i = (pos | neg).bit_length() - 1
            if (neg >> i) & 1:
                pos, neg = neg, pos
            if i not in pivots:
                pivots[i] = (pos, neg)
                break
            b, a = pivots[i]  # add the negative of the pivot
            zero = ~(pos | neg)
            free = ~(a | b)
            pos, neg = (
                (pos & free) | (a & zero) | (neg & b),
                (neg & free) | (b & zero) | (pos & a),
            )
            assert not (pos & neg) and (pos | neg).bit_length() <= i
    return len(pivots)



outer = run_path(str(Path(__file__).with_name("outer.py")))

def seed_core(q):
    X, Y = outer["designs"]("0", (q+1)//4)
    h = range(q+1)
    assert all(X[i][j] == (i == j) and Y[i][j] == -Y[j][i] for i in h for j in h)
    G = [[Y[i][j]*Y[0][i]*Y[0][j] for j in h[1:]] for i in h[1:]]
    assert all(sum(r) == 0 and all(outer["dot"](r,s) == q*(i == j)-1
               for j,s in enumerate(G)) for i,r in enumerate(G))
    return G


def red_rank(M, p):
    return rank(M) if p == 3 else len(outer["pivots"](M, p))


def joint(X, Y, p):
    return (red_rank([x+y for x, y in zip(X, Y, strict=True)], p), red_rank(X+Y, p))


def state(X, Y, p):
    r = red_rank(Y, p)
    if 2*r == len(Y):
        z = r
    else:
        z = red_rank([x+y for x, y in zip(X, Y)] + [y+[0]*len(Y) for y in Y], p)-r
    return (r, z, max(joint(X, Y, p)))


def bound(q, state):
    r, z, t = state
    return ((q-2)*r+t, (q-1)*r+z, 2*(q-1)*r+z)


def seeds(q, p):
    for word in outer["WORDS"]:
        a = len(word)
        n = a*(q+1)
        X, Y = outer["designs"](word, (q+1)//4)
        expected = {(27, 3): (56, 70), (27, 9): (182, 196)}.get((q, a), (n, n))
        assert joint(X, Y, p) == expected
        chosen = outer["pivots"](zip(*Y), p)
        assert len(chosen) == n//2
        # Short reproducible choices for the second prime, when needed.
        if a == 5 or (q, a) == (19, 9):
            c = 3 if a == 5 else 1
            chosen = sorted(range(n), key=lambda j: pow(j+c, 3, 257))[:n//2]
        rest = sorted(set(range(n)).difference(chosen))
        assert len(chosen) == len(rest) == n//2
        primes = [b for b in (3, 5, 7, 19) if a*q % b == 0]
        for b in primes:
            if b != p:
                assert red_rank(X, b) == red_rank(Y, b) == n//2
            for half in (chosen, rest):
                assert red_rank([Y[i] for i in half], b) == n//2
        print("q", q, "a", a, "joint ranks", expected, "two bases of size", n//2, "at", primes)


def recurse(X, Y, A, B, selected):
    q = len(A)
    m = range(len(Y))
    inner = range(q)
    X1 = [[Y[i][j]*int(u == v) for j in m for v in inner] for i in m for u in inner]
    Y1 = [[X[i][j]+Y[i][j]*(A if j in selected else B)[u][v]
           for j in m for v in inner] for i in m for u in inner]
    return X1, Y1


def pair(q, p, K, perm):
    assert sorted(perm) == list(range(q))
    K1 = [[K[i][j] for j in perm] for i in perm]
    assert red_rank([[x-y for x, y in zip(a, b)] for a, b in zip(K, K1)], p) == q-1
    X, Y = outer["designs"]("0", (q+1)//4)
    cols = set(outer["pivots"](Y, p))
    x, y = recurse(X, Y, K, K1, cols)
    r = len(Y)//2
    assert red_rank(y, p) == q*r
    assert joint(x, y, p) == ((q+1)*r, (2*q-1)*r)
    assert bound(q, (r, r, 2*r)) == (q*r, q*r, (2*q-1)*r)
    print("q", q, "core difference rank", q-1, "level two ranks", (q*r, (q+1)*r, (2*q-1)*r))


def small():
    """Exhaust all assignments at q=3 from a conference seed and sample both variants later."""
    C = [[0, 1, -1], [-1, 0, 1], [1, -1, 0]]
    D = [list(row) for row in zip(*C)]
    X = [[int(i == j) for j in range(4)] for i in range(4)]
    Y = [[0, 1, 1, 1]] + [[-1]+r for r in C]
    trials = 0

    def test(X, Y, masks):
        nonlocal trials
        old = state(X, Y, 3)
        best = bound(3, old)
        if joint(X, Y, 3)[0] < old[2]:
            X, Y = [list(c) for c in zip(*X)], [list(c) for c in zip(*Y)]
        cols = set(outer["pivots"](Y, 3))
        x, y = recurse(X, Y, C, D, cols)
        assert state(x, y, 3) == best
        for mask in masks:
            a, b = recurse(X, Y, C, D, {j for j, t in enumerate(mask) if t})
            assert all(i <= j for i, j in zip(state(a, b, 3), best))
            trials += 1
        return x, y

    X, Y = test(X, Y, product((0, 1), repeat=4))
    X, Y = test(X, Y, product((0, 1), repeat=12))
    X, Y = test(X, Y, [(0,)*36, (1, 0)*18])
    assert state(X, Y, 3) == (46, 50, 82)
    print("Small recursion assignments", trials, "fourth level", state(X, Y, 3))


if __name__ == "__main__":
    for q, p in ((19, 19), (27, 3)):
        seeds(q, p)
        pair(q, p, seed_core(q), [(2*i+1) % q for i in range(q)])
    small()
