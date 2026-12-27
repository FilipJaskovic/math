"""Cyclic neighbors attaining the simultaneous one-move bounds."""

from pathlib import Path
import re
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

root = Path(__file__).parent
paley = run_path(str(root / "witnesses.py"))["paley"]
paley27 = run_path(str(root / "verify.py"))["paley"]
paper = (root.parent / "build" / "sections" / "neighbors.tex").read_text(encoding="utf-8")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def direct(P, p, v, level):
    """Check all columns without constructing an order-20412 dense matrix."""
    h, q = len(P), len(P)-1
    core = [[-x if i != j else 0 for j, x in enumerate(r[1:])]
            for i, r in enumerate(P[1:])]
    S = [[0]+[1]*q]+[[-1]+row for row in core]
    assert all(S[i][j] == -S[j][i] and dot(r, t) == q*(i == j)
               for i, r in enumerate(S) for j, t in enumerate(S))
    if level == 1:
        X = [[int(i == j) for j in range(h)] for i in range(h)]
        Y = S
    else:
        assert level == 2
        X = [[s*(a == b) for s in r for b in range(q)] for r in S for a in range(q)]
        Y = [[(i == j) + s*core[a][b] for j, s in enumerate(r) for b in range(q)]
             for i, r in enumerate(S) for a in range(q)]

    local = [r[1:] for r in P[1:]]
    columns = list(zip(*local))
    j0 = X[0].index(1) if 1 in X[0] else X[0].index(-1)
    blocks = [tuple(X[0][j0]*(r[j0]-s[j0]*z) for z in columns[0])
              for r, s in zip(X, Y)]
    assert blocks[0] == (1,)*q
    blocks[0] = tuple(v[1:])
    first = blocks[0].index(0)
    # A local half-difference that avoids the normalizing row.
    pair = next(c for c in columns if c[first] == 1)
    move = [(1-z)//2 for z in pair]
    assert sum(move) == 2*p and all(dot(move, col) % p == 0 for col in columns)
    assert sum(move)*(p+1)//2 == p*(p+1)
    scalar = {r: sum(r) for r in set(blocks)}
    inner = {r: [dot(r, col) for col in columns] for r in scalar}
    for x, y in zip(zip(*X), zip(*Y)):
        constant, weights = 0, dict.fromkeys(scalar, 0)
        for a, b, r in zip(x, y, blocks):
            assert abs(a)+abs(b) == 1
            constant += a*scalar[r]
            weights[r] += b
        assert all((constant - sum(t*inner[r][k] for r, t in weights.items())) % p == 0
                   for k in range(q))
    return [z for r in blocks for z in r]

def check(p, text, charge):
    h = 4*p
    P = paley27() if p == 7 else paley(h-1)
    v = list(map(int, text))
    assert v[0] == 1 and len(v) == h and all(0 <= t < p for t in v)
    assert dot(v, v) % p == 0 and all(dot(v, c) % p == 0 for c in zip(*P))
    shared = 3 if p == 3 else 1
    assert v.count(0) == shared
    a = [z if z % 2 else z-p for z in v if z]
    assert sum(t*t-1 for t in a) == 8*charge
    for level in (1, 2):
        n = h*(h-1)**level
        assert n % (p*p) == (-1)**level*h % (p*p)
        r = n-shared
        B = (p*p-1)*r//8
        delta = B//(p*p)
        assert B % (p*p) == charge+p*(level % 2)
        w = direct(P, p, v, level)
        assert len(w) == n and w.count(0) == shared
        lift = [z if z % 2 else z-p for z in w if z]
        if level == 1:
            k = next(i for i, t in enumerate(lift) if abs(t) == p-2)
            lift[k] += -2*p if lift[k] > 0 else 2*p
        assert all((u-z) % p == 0 for u, z in zip(lift, [t for t in w if t], strict=True))
        assert len(lift) == r and r > p*p and all(z % 2 for z in lift)
        assert dot(lift, lift) == p*p*(r-8*delta)
        print("index", p, "order", n, "shared", shared, "gain", r, "deficit", delta)


if __name__ == "__main__":
    data = re.findall(r"(?m)^\s*(\d+)&\\texttt\{(\d+)\}&(\d+)", paper)
    assert [int(p) for p, _, _ in data] == [3, 5, 7]
    for p, v, t in data:
        check(int(p), v, int(t))
