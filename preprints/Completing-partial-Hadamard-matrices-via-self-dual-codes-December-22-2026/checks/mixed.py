"""Count all two-level orders at width 20412 and check one sign directly."""

from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O.")

paley = run_path(str(Path(__file__).with_name("ranks.py")))
extra = run_path(str(Path(__file__).with_name("block.py")))
S, Q, G = paley["S"], paley["Q"], extra["Q"]
dot = extra["dot"]
R = paley["base"]["R"]
B = [[int(i == j) + x for j, x in enumerate(row)] for i, row in enumerate(Q)]
positions = list(product(range(28), range(27)))


def pair(i, u, j, k):
    return S[i][j] * (u == k), int(i == j) + S[i][j] * G[u][k]


def mixed():
    m = 7 * 27**2
    # All coefficients are multiplied by 27.
    p = [sum(row[1:10]) for row in S]
    assert p == [9] + 9 * [0] + 9 * [-3] + 9 * [3]
    w = {
        (i, u): (p[i] if u == 1 else 27 * (i == 0) - p[i])
        for i in range(28)
        for u in (1, 2)
    }
    w = {t: value for t, value in w.items() if value}
    assert len(w) == 38 and sum(x * x for x in w.values()) == 27**2
    assert all(u in extra["T"] for i, u in w)
    blocks = []
    for j, k in positions:
        x = y = 0
        for (i, u), weight in w.items():
            a, b = pair(i, u, j, k)
            x += weight * a
            y += weight * b
        assert x % 27 == y % 27 == 0 and abs(x) + abs(y) == 27
        # The fifth row of each group is the first missing one.
        row = tuple((x + y * t) // 27 for t in B[4])
        assert all(abs(t) == 1 for t in row)
        blocks.append(row)
    assert sum(map(len, blocks)) == 4 * m
    # Multiply by the full unnormalized Hadamard matrix using J and B.
    const = [sum(block) for block in blocks]
    inner = [[dot(r, block) for r in B] for block in blocks]
    for i, u in positions:
        acc = [0] * 27
        c = 0
        for idx, (j, k) in enumerate(positions):
            a, b = pair(i, u, j, k)
            c += a * const[idx]
            if b:
                for z, t in enumerate(inner[idx]):
                    acc[z] += b * t
        expected = 4 * m // 27 * w.get((i, u), 0)
        assert [x + c for x in acc] == [0] * 4 + [expected] + [0] * 22
    # Normalizing both the frame and the sign preserves the products above.
    local = (1,) + tuple(-x for x in B[4])
    tag = [dot(r, local) for r in R]
    assert gcd(3, *tag) == gcd(7, *tag) == 1
    image = [27 * t * x for t in w.values() for x in tag]
    assert m // gcd(m, *image) == 63
    print("Width", 4 * m, "and 38 active groups. All row products verified. Order 63.")


def order_words():
    """Unlabelled partitions whose parts have column sum divisible by three."""
    pivots = paley["outer"]["pivots"](zip(*S), 3)
    assert len(pivots) == 8

    def sums(columns):
        values = {0: (0,) * len(pivots)}
        for j in columns:
            col = [S[i][1+j] for i in pivots]
            values.update({
                mask | (1 << j): tuple((a+b) % 3 for a, b in zip(v, col))
                for mask, v in values.items()
            })
        return values

    mates = defaultdict(list)
    for mask, v in sums(range(13, 27)).items():
        mates[tuple((-x) % 3 for x in v)].append(mask)
    allowed = {
        a | b for a, v in sums(range(13)).items() for b in mates[v]
    }
    assert Counter(m.bit_count() for m in allowed) == {
        0: 1, 6: 351, 9: 1326, 12: 8775, 15: 8775, 18: 1326, 21: 351, 27: 1,
    }
    full = (1 << 27)-1
    assert all((full ^ m) in allowed for m in allowed)
    first = defaultdict(list)
    for block in allowed:
        if block:
            first[block & -block].append(block)

    @cache
    def partitions(m):
        assert m in allowed
        shape = Counter({(m.bit_count(),): 1})
        for block in first[m & -m]:
            if block == m or block & ~m:
                continue
            for rest, count in partitions(m ^ block).items():
                shape[tuple(sorted((block.bit_count(),) + rest))] += count
        return shape

    table = partitions(full)
    assert table == {
        (27,): 1, (6, 21): 351, (9, 18): 1326, (12, 15): 8775,
        (6, 6, 15): 10881, (6, 9, 12): 35100, (9, 9, 9): 1144,
        (6, 6, 6, 9): 16263,
    }
    counts = [sum(n for part, n in table.items() if len(part) == j)
              for j in range(1, 5)]
    assert counts == [1, 10452, 47125, 16263]
    print("Partitions by number of parts, including the constant choice:", counts)


if __name__ == "__main__":
    mixed()
    order_words()
