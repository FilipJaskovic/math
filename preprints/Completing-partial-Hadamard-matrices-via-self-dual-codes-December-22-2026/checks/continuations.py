"""Bound the rank of every completion through each first-step triple."""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

data = run_path(str(Path(__file__).with_name("paths.py")))
base = data["base"]
perp, proj = base["perpendicular"], base["projective"]


def project(v, u):
    """Project away from u and normalize a nonzero quotient vector."""
    i = next(i for i, t in enumerate(u) if t)
    assert u[i] == 1
    return proj(tuple((x - v[i] * y) % 7 for x, y in zip(v, u)))


def line(u, v):
    return [u, v] + [
        proj(tuple((x + t * y) % 7 for x, y in zip(u, v))) for t in range(1, 7)
    ]


def quotient(points, T):
    (u,) = [v for v, xs in points.items() if set(T) == set(xs)]
    a, b, c = T
    table = defaultdict(list)
    for v, words in points.items():
        for w in words:
            if perp(w, a) and perp(w, b) and perp(w, c):
                table[project(v, u)].append(w)
    return table


def line_bound(table):
    repeated = [v for v, xs in table.items() if len(xs) > 1]
    best = 7 + max(map(len, table.values()))
    for u, v in combinations(repeated, 2):
        best = max(best, sum(len(table.get(key, ())) for key in line(u, v)))
    return best


def exceptional(Q):
    assert Counter(map(len, Q.values())) == {1: 1989, 2: 209, 3: 21}
    signatures = {x: k for k, v in Q.items() for x in v}
    counts = Counter()
    peak = 0
    seen = set()
    n = 0
    for x, u in signatures.items():
        src = Q[u]
        q = defaultdict(list)
        for y, v in signatures.items():
            if v != u and perp(x, y):
                q[project(v, u)].append(y)
        weights = sorted(q.items(), key=lambda z: -len(z[1]))
        count = len(src)
        top = len(weights[0][1])
        peak = max(peak, top)
        assert count + top + 7 < 20
        # The two largest occupied buckets in any putative completion must
        # have capacities f >= g >= 2 satisfying f + 7*g >= 20-count.
        for i, (a, first) in enumerate(weights):
            if count + 8 * len(first) < 20:
                break
            for b, second in weights[i + 1 :]:
                if len(second) < 2 or count + len(first) + 7 * len(second) < 20:
                    break
                n += 1
                keys = line(a, b)
                total = count + sum(len(q.get(key, ())) for key in keys)
                if total < 20:
                    continue
                pool = src + [w for key in keys for w in q.get(key, ())]
                for h in first:
                    for j in second:
                        if not perp(h, j):
                            continue
                        size = sum(
                            w == h or w == j or (perp(w, h) and perp(w, j))
                            for w in pool
                        )
                        assert size < 20
                        counts[size] += 1
                seen.add(tuple(sorted(pool)))
    assert n == 514840 and peak == 7 and len(seen) == 4
    assert counts == {3: 1, 4: 2, 5: 24, 6: 3, 8: 81, 12: 72}
    print(
        "Last triple,",
        n,
        "bucket pairs,",
        len(seen),
        "distinct large pools,",
        sum(counts.values()),
        "orthogonal witness pairs, maximum",
        max(counts),
    )


if __name__ == "__main__":
    points = base["points"]()
    expected = [(2491, 12), (2478, 11), (2519, 14), (2526, 11),
                (2515, 12), (2520, 12), (2512, 12), (2470, 11)]
    for i, batches in enumerate(data["paths"](), 1):
        T = batches[0]
        table = quotient(points, T)
        total = sum(map(len, table.values()))
        best = line_bound(table)
        assert (total, best) == expected[i-1] and best <= 14
        print("Triple", i, "candidates", total, "line bound", best)
        if i == 8:
            assert T == [0x72971F0, 0xE46B4D4, 0x7FF1600]
            exceptional(table)
    assert i == 8
