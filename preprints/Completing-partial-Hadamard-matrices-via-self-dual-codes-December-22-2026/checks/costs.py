"""Minimum nonlocal costs at width 28. Coordinates follow the printed Paley array."""

from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

data = run_path(str(Path(__file__).with_name("ranks.py")))
dot = data["outer"]["dot"]


def sevens(A):
    columns = data["basis"](list(zip(*A)), 3)
    assert len(columns) == 8
    length = len(A)
    counts = Counter()
    for c in product(range(3), repeat=len(columns)):
        counts[sum(dot(c, row) % 3 != 0 for row in zip(*columns))] += 1
    total = sum(n*sum((-1)**i * 2**(7-i) * comb(j, i) * comb(length-j, 7-i)
                      for i in range(8)) for j, n in counts.items())
    size, rem = divmod(total, 2 * 3**8)
    assert not rem
    return size


def labels(H):
    ways = Counter({(0,)*5: 1})
    for j in range(1, 28):
        v = tuple(r[j] for r in H[:5])
        ways.update({tuple(a+b for a, b in zip(t, v)): n for t, n in ways.items()})
    return ways[(12, -2, -2, -2, -2)]


def witness(G, H):
    border = [[0] + [1]*27] + [[-1]+r for r in G]
    assert data["rank"](border) == 14
    z = [x if j in (3, 4, 5, 7, 12, 23) else 0 for j, x in enumerate(G[0])]
    assert sum(z) == 0
    g = [dot(row, z) for row in G]
    assert g[0] == 6 and Counter(map(abs, g)) == {0: 18, 3: 6, 6: 3}
    assert [dot(col, g) for col in zip(*G)] == [27*t for t in z]
    assert H[5][2] == -1 and H[5][8] == 1
    assert all(r[2] == r[8] for r in H[:5])
    assert {r[2] for r in H[1:5]} == {-1, 1}
    # The two unnormalized local cost bounds in the last paragraph.
    assert [A for A in range(1, 32) if 5*(2*A)**2 <= 81] == [1, 2]
    assert [A for A in (1, 2) if 10*(2*A)**2 <= 81] == [1]


if __name__ == "__main__":
    a, b = sevens(data["S"]), sevens(data["Q"])
    c = labels(data["H"])
    assert (a, b, c) == (9828, 7371, 64020)
    witness(data["seed_core"](27), data["H"])
    print("Cost 21, ternary counts", a, b, "local labels", c)
    print("Lines at level one", a*c, "per preceding position at later levels", b*c)
    print("Cost 63, six-symbol switch verified")
