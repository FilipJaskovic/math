"""Count every neighbour of positive gain at width 20, then every greedy continuation."""

from collections import Counter, defaultdict
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Use Python without -O.")

P = 5
OLD = (0, (1 << 20) - (1 << 10))
TRIPLES = (1, 4, 7)


def projective(s):
    if not any(s):
        return ()
    c = pow(next(t for t in s if t), -1, P)
    return tuple(a * c % P for a in s)


def tag(row):
    x, y = row[:10], row[10:]
    u = tuple(2 * a - b for a, b in zip(x, y))
    v = tuple(-a + 2 * b for a, b in zip(x, y))
    du = [u[i] - u[j] for j in TRIPLES for i in (j + 1, j + 2)]
    dv = [sum(v[j : j + 3]) - sum(v[1:4]) for j in TRIPLES[1:]]
    return projective([(s % P) for s in du + dv + [sum(u), sum(v)]])


def row(mask):
    return tuple(1 - 2 * ((mask >> i) & 1) for i in range(20))


def orth(x, y):
    return (x ^ y).bit_count() == 10


def neighbours():
    keep = defaultdict(list)
    lose = defaultdict(list)
    old = []
    for neg in combinations(range(1, 20), 10):
        x = sum(1 << j for j in neg)
        k = tag(row(x))
        if not k:
            old.append(x)
            continue
        target = keep if orth(x, OLD[1]) else lose
        target[k].append(x)
    assert old == [OLD[1]] and not tag(row(0))
    assert not keep.keys() & lose.keys()
    assert Counter(map(len, keep.values())) == {
        1: 17298,
        2: 6336,
        3: 324,
        4: 162,
        6: 27,
    }
    assert Counter(map(len, lose.values())) == {1: 48502, 2: 5076, 3: 513, 4: 108}
    assert all(
        orth(x, y)
        for groups in (keep, lose)
        for g in groups.values()
        for x, y in combinations(g, 2)
    )
    print(
        "All 92378 normalized balanced signs. First batches up to 6 if retaining, 4 if losing."
    )
    return keep


def main():
    keep = neighbours()
    # The 27 transversals give different projective directions.
    expected = set()
    for T in product(*(range(j, j + 3) for j in TRIPLES)):
        a = [int(j in T) for j in range(10)]
        w = [(a[i] - a[j]) % P for j in TRIPLES for i in (j + 1, j + 2)]
        expected.add(projective(w + [0] * 4))
    assert len(expected) == 27
    assert {v for v, L in keep.items() if len(L) == 6} == expected
    lift = [-2, 0, 0, 0, 0, 0, 0, -1, -2, 0, -1, 0, 0, 0, 0, 0, 0, 2, 0, -1]
    assert not tag(lift) and sum(lift) == -5 and sum(x * x for x in lift) == 15
    assert (-lift[7] + 2 * lift[17]) % P == 0
    assert all(
        bool(tag(tuple(int(j in C) for j in range(20))))
        for C in combinations(range(20), 5)
    )
    endpoints = Counter()
    for w in expected:
        first = keep[w]
        i = next(i for i, x in enumerate(w) if x)
        groups = defaultdict(list)
        for k, batch in keep.items():
            for x in batch:
                if all(orth(x, b) for b in first):
                    direction = projective([(a - k[i] * b) % P for a, b in zip(k, w)])
                    assert direction
                    groups[direction].append(x)
        assert Counter(map(len, groups.values())) == {12: 16}
        for second in groups.values():
            lines = frozenset((*OLD, *first, *second))
            assert len(lines) == 20 and all(
                orth(a, b) for a, b in combinations(lines, 2)
            )
            endpoints[lines] += 1
    assert sum(endpoints.values()) == 432 and len(endpoints) == 360
    print(
        "27 best first moves, each with 16 positive continuations. 432 paths, 360 full row sets."
    )


if __name__ == "__main__":
    main()
