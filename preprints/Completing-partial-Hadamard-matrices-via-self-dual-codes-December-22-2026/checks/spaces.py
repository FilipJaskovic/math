"""Exhaust the heavy two- and three-dimensional image spaces at width 28.

This is the longest check. Arithmetic uses two blocks of four base-seven
digits. The search needs only projective coordinates and multiplicities,
with the signs themselves used at the end to certify each hit.
"""

from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

source = run_path(str(Path(__file__).with_name("gains.py")))
P = 7
B = P**4
digits = list(product(range(P), repeat=4))


def code(x):
    a, b, c, d = x
    return ((a*P+b)*P+c)*P+d


def tables():
    """add[a][b] is digitwise addition. key(0,b) normalizes b alone."""
    blocks = tuple(range(B))
    small = [[(i//7+j//7) % 7 * 7 + (i+j) % 7 for j in range(49)]
             for i in range(49)]
    add = [tuple(blocks[49*h+l] for h in small[a//49] for l in small[a % 49])
           for a in blocks]
    mul = [[code([k*i % P for i in x]) for x in digits] for k in range(P)]
    inv = [0] + [pow(next(t for t in x if t), -1, P) for x in digits[1:]]
    mul[0] = [mul[inv[a]][a] for a in blocks]
    reps = [a for a in blocks if a == mul[0][a]]
    assert len(reps) == 401
    labels = {a: i*B for i, a in enumerate(reps)}
    left = [(labels[mul[0][a]], mul[inv[a]]) for a in blocks]
    return add, mul, left, reps


ADD, MUL, LEFT, REP = tables()


def vector(k):
    return REP[k//B], k % B


def coordinates(k):
    a, b = vector(k)
    return digits[a]+digits[b]


def project(u, j, v):
    x = tuple((b-v[j]*a) % P for a, b in zip(u, v))
    x = x[:j]+x[j+1:]
    return source["projective"](x)


def directions(seen, a, b, weight):
    """For the anchor (1,a,b) count the other points modulo the anchor.

    seen[k,x] holds the second blocks of points with pivot entry k and
    first block x, repeated according to weight. Singletons are visited
    last in the chosen order, so no weight exceeds one after such an anchor.
    """
    required = 3 if weight == 1 else 2
    counts = bytearray(len(REP)*B)
    high = []
    for c, buckets in enumerate(seen):
        if not buckets:
            continue
        tx = ADD[MUL[-c][a] if c else 0]
        ty = ADD[MUL[-c][b] if c else 0]
        for x, ys in buckets.items():
            offset, scale = LEFT[tx[x]]
            for y in ys:
                k = offset + scale[ty[y]]
                counts[k] += 1
                if counts[k] == required:
                    high.append(k)
    assert not counts[0]
    return counts, high


def heavy_lines(counts, high, weight):
    """Test the two heaviest directions of each possible quotient line."""
    target = 23-weight
    peak = max((counts[k] for k in high), default=0)
    assert peak+weight <= 9
    assert peak+7*(2 if weight == 1 else 1) < target
    eligible = sorted(((counts[k], k, *vector(k)) for k in high
                       if peak+7*counts[k] >= target), reverse=True)
    for i, (w, k, a, b) in enumerate(eligible):
        translates = [(ADD[m[a]], ADD[m[b]]) for m in MUL[1:]]
        for j in range(i+1, len(eligible)):
            v, h, x, y = eligible[j]
            slack = w+7*v-target
            if slack < 0:
                break
            for ax, by in translates:
                base, scale = LEFT[ax[x]]
                z = base + scale[by[y]]
                f = counts[z]
                if f > v or (f == v and z > h):
                    break
                slack -= v-f
                if slack < 0:
                    break
            else:
                yield k, h


def span(points):
    out = set()
    for c in product(range(P), repeat=len(points)):
        if any(c):
            z = tuple(sum(a*b for a, b in zip(c, x)) % P for x in zip(*points))
            out.add(source["projective"](z))
    return frozenset(out)


def spaces(groups):
    # The first occupied point of every space accounts for its entire weight.
    pts = sorted(groups, key=lambda x: (-len(groups[x]), x.index(1), x))
    assert all(next(i for i in x if i) == 1 for x in pts)
    rank2, rank3 = [], []
    pivot = None
    for i in reversed(range(len(pts))):
        u = pts[i]
        j = u.index(1)
        if j != pivot:
            pivot = j
            seen = [defaultdict(list) for _ in range(P)]
            for v in pts[i+1:]:
                z = v[:j]+v[j+1:]
                seen[v[j]][code(z[:4])].extend([code(z[4:])]*len(groups[v]))
        w = len(groups[u])
        r = u[:j]+u[j+1:]
        a, b = code(r[:4]), code(r[4:])
        counts, high = directions(seen, a, b, w)
        for k in high:
            if counts[k]+w == 9:
                rank2.append((u, j, {coordinates(k)}))
        for k, h in heavy_lines(counts, high, w):
            rank3.append((u, j, span([coordinates(k), coordinates(h)])))
        seen[1][a].extend([b]*w)
    return rank2, rank3


def flags(groups, points):
    flat = span(source["basis"](points))
    assert len(flat) == 57 and flat.intersection(groups) == set(points)
    planes = {span(pair) for pair in combinations(flat, 2)}
    assert len(planes) == 57
    hist = Counter()
    for plane in planes:
        s = sum(len(groups.get(k, ())) for k in plane)
        for k in plane:
            n = len(groups.get(k, ()))
            hist[n, s-n, 23-s] += 1
    before = Counter()
    for (a, b, _), n in hist.items():
        before[a+b] += n
    assert before == {j: 8*k for j, k in
                      [(0, 1), (1, 5), (2, 16), (3, 9), (4, 15), (5, 9), (6, 1), (9, 1)]}
    assert sum(hist.values()) == 456
    assert sum(f for t, f in hist.items() if min(t)) == 153
    print("Width 28, positive shortest paths by gains",
          sorted((t, f) for t, f in hist.items() if min(t)))


def main():
    groups = source["points"]()
    rank2, rank3 = spaces(groups)
    paley = {source["bits"](x) for x in source["H"][5:]}
    for rank, hits, size in [(2, rank2, 9), (3, rank3, 23)]:
        conflicts = []
        unique = set()
        for u, j, quotient in hits:
            keys = [v for v in groups if v == u or project(u, j, v) in quotient]
            rows = frozenset(x for v in keys for x in groups[v])
            assert len(source["basis"](keys)) == rank and len(rows) == size
            unique.add(rows)
            count = sum(not source["perpendicular"](x, y) for x, y in combinations(rows, 2))
            conflicts.append(count)
            if rank == 3 and not count:
                assert rows == paley
                flags(groups, keys)
        assert len(unique) == len(hits)
        if rank == 2:
            assert len(hits) == 5 and conflicts.count(0) == 4
        else:
            assert sorted(conflicts) == [0, 205]
        print("Width 28, rank", rank, "maximum", size,
              "nonorthogonal pairs at each maximum", sorted(conflicts))


if __name__ == "__main__":
    main()
