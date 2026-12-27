"""Recover the fixed five-line example from its residue code, with no row masks."""

from collections import Counter, defaultdict
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

core = run_path(str(Path(__file__).with_name("search28.py")))
candidates, count_lines, neighbour, dot, sign, replay = (
    core[k] for k in ("candidates", "count_lines", "neighbour", "dot", "sign", "replay")
)

# Nonpivot half of the reduced row echelon form of the printed block R.
BLOCK = """15523504204145
51021642065522
23020544306561
05252110642652
33212403324061
15516154050062
62662054433403
30042211033251
33135365220100
53245616342214
13231426250221
01244362202242
14016631116533
55254451116162"""
B = tuple(
    tuple(int(i == j) for j in range(14)) + tuple(map(int, s))
    for i, s in enumerate(BLOCK.splitlines())
)


def normalize(v):
    c = pow(next(x for x in v if x), -1, 7)
    return tuple((x * c) % 7 for x in v)


def image(x, D):
    y = sign(x)
    return normalize(tuple(dot(z, y) % 7 for z in D))


def buckets(lines, D):
    P = defaultdict(list)
    for x in candidates(lines):
        P[image(x, D)].append(x)
    return P


def pair_planes(P):
    pairs = [(u, a, b) for u, ls in P.items() for a, b in combinations(ls, 2)]
    assert len(pairs) == 1617
    for (u, a, b), (v, c, d) in combinations(pairs, 2):
        seed = (a, b, c, d)
        if u == v or not all((x ^ y).bit_count() == 14 for x in (a, b) for y in (c, d)):
            continue
        pool = set(seed)
        points = [u, v] + [
            normalize(tuple((x + t * y) % 7 for x, y in zip(u, v))) for t in range(1, 7)
        ]
        for t in points:
            for z in P.get(t, ()):
                if all((x ^ z).bit_count() == 14 for x in seed):
                    pool.add(z)
        assert len(pool) <= 9
        if len(pool) == 9:
            yield frozenset(pool)


def scaled_example(stages):
    """Test the shared factor 7 at n=5292, m=1323=7*189."""
    util = run_path(str(Path(__file__).with_name("lift.py")))
    outer, phi, mask = (util[k] for k in ("outer", "phi", "mask"))
    X, Y = outer["designs"]("0010234")
    selected = outer["pivots"](zip(*Y), 3)
    assert len(X) == 196 and len(selected) == 98
    for p in (3, 7):
        assert len(outer["pivots"]([Y[k] for k in selected], p)) == len(selected)

    # Compare the actual products against even lifts of a basis of C_28.
    def even_lift(r):
        z = [v + 7 * (v % 2) for v in r]
        assert sum(z) % 14 == 0
        z[0] -= sum(z)
        return z

    i, j = selected[:2]
    witnesses = [phi(X, Y, i, even_lift(r)) for r in B]
    for k, stage in enumerate(stages):
        images = []
        for x in stage:
            if x == 0:
                continue
            f = sign(x)
            y = phi(X, Y, i, f)
            z = phi(X, Y, j, f)
            coords = [dot(w, y) % 1323 for w in witnesses]
            assert all(dot(w, z) == 0 for w in witnesses)
            assert coords == [189 * (dot(r, f) % 7) for r in B]
            images.append([v // 189 for v in coords])
        assert len(outer["pivots"](images, 7)) == k
    # Pack the finite parts into 27-bit blocks for the full Gram check.
    finite = (1 << 27) - 1

    def lift_mask(i, x):
        assert not x & 1
        tail = x >> 1
        return sum(
            ((tail if y < 0 else tail ^ finite) if y else (finite if t < 0 else 0))
            << (27 * h)
            for h, (t, y) in enumerate(zip(X[i], Y[i]))
        )

    assert all(lift_mask(i, x) == mask(phi(X, Y, i, sign(x))) for x in stages[-1])
    delta = lift_mask(0, stages[0][1])
    lines = set()
    for i in range(len(X)):
        initial = stages[0] if i in selected else stages[-1]
        lines.update(lift_mask(i, x) ^ delta for x in initial if x)
    assert 0 in lines and len(lines) == 5292 - 98 * 23
    for i in selected:
        for A, D in pairwise(stages):
            before = len(lines)
            lines.update(lift_mask(i, x) ^ delta for x in set(D) - set(A))
            assert len(lines) - before == len(D) - len(A)
    assert len(lines) == 5292
    assert all((u ^ v).bit_count() == 2646 for u, v in combinations(lines, 2))
    print(
        "Order 5292, 98 positions, 3038 initial rows. Local image ranks 0 1 2 3 after scaling by 189. All 13999986 pairs orthogonal."
    )


def recover():
    assert all(dot(x, y) % 7 == 0 for x in B for y in B)
    C = count_lines(B)
    assert len(C) == 5
    P = buckets(C, B)
    assert Counter(map(len, P.values())) == {1: 129841, 2: 1593, 3: 8}
    choices = list(pair_planes(P))
    assert len(choices) == 10 and len(set(choices)) == 4
    profiles = []
    results = []
    for group in sorted(set(choices), key=sorted):
        x = min(
            v
            for v in group
            if len(P[image(v, B)]) == 2 and set(P[image(v, B)]) <= group
        )
        D = neighbour(B, sign(x))
        A = count_lines(D)
        assert len(A) == 7
        y = min(v for v in group if image(v, B) != image(x, B))
        E = neighbour(D, sign(y))
        T = count_lines(E)
        assert set(T) == set(C) | group
        Q = buckets(T, E)
        profiles.append(sorted(map(len, Q.values())))
        for batch in Q.values():
            if len(batch) == 14:
                z = min(batch)
                F = neighbour(E, sign(z))
                final = count_lines(F)
                replay([(None, B, C), (x, D, A), (y, E, T), (z, F, final)])
                results.append((C, A, T, final))
    assert profiles == [[], [6], [2], [2, 2, 2, 2, 2, 6, 6, 14]]
    assert len(results) == 1
    print("Ten witnesses, four sets of nine. Next batch sizes", profiles)
    print("Recovered counts 5 7 14 28, final index 343.")
    return results[0]


if __name__ == "__main__":
    scaled_example(recover())
