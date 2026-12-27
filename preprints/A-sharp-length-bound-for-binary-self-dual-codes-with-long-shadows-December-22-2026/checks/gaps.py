#!/usr/bin/env python3
"""Build the five exceptional code types and find all farthest syndromes."""

from collections import Counter
from itertools import combinations


def dot(x, y):
    return (x & y).bit_count() % 2


def bits(points):
    return sum(1 << i for i in points)


def independent(words):
    rows = {}
    basis = []
    for x in words:
        y = x
        while y:
            p = y.bit_length()
            if p not in rows:
                rows[p] = y
                basis.append(x)
                break
            y ^= rows[p]
    return basis


def syndrome(rows, x):
    return bits(i for i, v in enumerate(rows) if dot(v, x))


def shells(rows, n):
    """Breadth-first search with one bit per syndrome, including at rank 21."""
    columns = {syndrome(rows, 1 << i) for i in range(n)}
    assert 0 not in columns
    full = (1 << (1 << len(rows))) - 1
    # In a bit set indexed by y, adding a column z permutes y to y xor z.
    # A set bit i of z swaps the two halves of each block of 2^(i+1) bits.
    masks = [(d, full // ((1 << d)+1)) for d in [1 << i for i in range(len(rows))]]
    swaps = [[(d, m) for d, m in masks if d & z] for z in sorted(columns)]
    shadow = bits(i for i, v in enumerate(rows) if v.bit_count() % 4 == 2)
    seen = layer = 1
    counts, s = [1], (0 if not shadow else None)
    while seen != full:
        reached = 0
        for perm in swaps:
            shifted = layer
            for d, m in perm:
                shifted = ((shifted & m) << d) | ((shifted >> d) & m)
            reached |= shifted
        layer = reached & ~seen
        assert layer
        seen |= layer
        if layer >> shadow & 1:
            s = len(counts)
        counts.append(layer.bit_count())
    assert s is not None
    return counts, s


def check(rows, n, gap, count, shadow, label):
    assert len(independent(rows)) == len(rows)
    assert all(not dot(a, b) for a in rows for b in rows)
    # Gray order changes one basis vector at a time.
    weights, shifted = Counter(), Counter()
    x = 0
    d = n
    for i in range(1, 1 << len(rows)):
        x ^= rows[(i & -i).bit_length()-1]
        d = min(d, x.bit_count())
        if gap == 8 and 2*len(rows) == n:
            weights[x.bit_count()] += 1
            shifted[(x ^ ((1 << shadow)-1)).bit_count()] += 1
    assert d >= 4
    sizes, s = shells(rows, n)
    q = n-2*len(rows)
    assert 7*n-22*(len(sizes)-1)-3*q == gap
    assert sizes[-1] == count and s == shadow
    if weights:
        assert all(dot(v, (1 << shadow)-1) == v.bit_count()//2 % 2 for v in rows)
        shifted[shadow] += 1
        assert min(shifted) == shadow
        assert (d, weights[d], shifted[shadow]) == {20: (4, 5, 160), 42: (6, 112, 53760)}[n]
        print(label, "minimum, count, shortest shadow count", d, weights[d], shifted[s])
    if label:
        print(label, "syndrome counts by distance", sizes)


def twenty():
    # The first six bits are three target pairs.
    labels = [1, 2, 3, 4, 5, 6, 7, 1, 2, 3, 8, 9, 10, 11]
    rows = [bits(6+i for i, x in enumerate(labels) if x >> j & 1) for j in range(4)]
    pairs = [3 << (2*i) for i in range(3)]
    for i in range(3):
        rows.append(bits([6+i, 13+i]) | pairs[i])
        rows.append(bits([6+i, 9, 10+i, 2*i]) | pairs[(i+1) % 3])
    check(rows, 20, 8, 1, 6, "X20")


def hamming():
    linear = [bits(i-1 for i in range(1, 16) if i >> j & 1) for j in range(4)]
    pairs = [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]
    quad = [linear[i] & linear[j] for i, j in pairs]
    # Choose the first hyperbolic basis in lexicographic order.
    remaining = [x for x in range(128) if x.bit_count() == 4]
    target = []
    while remaining:
        a = remaining[0]
        b = next(x for x in remaining if dot(x, a))
        target.extend([a, b])
        remaining = [x for x in remaining if not (dot(x, a) or dot(x, b))]
    assert len(target) == 6
    model = {0: 0}
    for x, y in zip([32767] + linear + quad, [127, 0, 0, 0, 0] + target):
        model.update({u ^ x: v ^ y for u, v in model.items()})
    assert len(model) == 2048 and len(set(model.values())) == 128
    assert all(x.bit_count() >= y.bit_count() and (x.bit_count()-y.bit_count()) % 4 == 0
               for x, y in model.items())
    return model, linear


def forty_two():
    model, linear = hamming()
    # Find any circuit with unit image, then put the unit in the last position.
    f = next(x for x, y in model.items() if x.bit_count() == 5 and y.bit_count() == 1)
    swap = model[f] ^ 64
    model = {x: y ^ (swap if dot(y, swap) else 0) for x, y in model.items()}
    assert model[f] == 64
    # Shorten at the final coordinate of the first Hamming block.
    a = linear[0] ^ (1 << 14)
    left = {x: y for x, y in model.items() if x < 1 << 14}
    right = {x: y for x, y in model.items() if not dot(x, f)}
    assert len(left) == len(right) == 1024
    assert set(left.values()) == set(range(128)) and set(right.values()) == set(range(64))
    assert all((x ^ a).bit_count()+1 >= y.bit_count() for x, y in left.items())
    assert all((x ^ f).bit_count() >= y.bit_count()+1 for x, y in right.items())

    triples = [y for x, y in left.items() if x.bit_count() == 3]
    assert len(triples) == 28
    removed = [y for y in range(128) if y.bit_count() == 3 and y not in triples]
    assert all((x & y).bit_count() == 1 for x, y in combinations(removed, 2))
    hits = Counter(sum(dot(u, t) for t in triples) for u in range(1, 128))
    assert hits == {12: 63, 16: 63, 28: 1}
    assert sorted(y for x, y in right.items() if x.bit_count() == 3) == [
        y for y in range(64) if y.bit_count() == 3]
    print("Nonzero functionals by incidence on the 28 triples", sorted(hits.items()))
    rows = [(x << 13) | left[x] for x in independent(left)]
    rows += [(x << 27) | (right[x] << 7) for x in independent(right)]
    rows.append((a << 13) | (f << 27))
    check(rows, 42, 8, 1, 13, "X42")


def excluded_array():
    # Build the rank-five array directly in the U, F, z coordinates.
    offsets = (0, 4, 16, 20, 24, 28)
    labels = [x ^ t for x in range(1, 4) for t in offsets] + [4, 4, 8, 12]
    assert len(labels) == 22
    base = [bits(i for i, x in enumerate(labels) if dot(x, 1 << j)) for j in range(5)]
    assert len(independent(base)) == 5
    assert all(not dot(a, b) for a in base for b in base)
    # Eliminate five independent columns to build a basis for the dual.
    pivots = {}
    kernel = []
    for i, x in enumerate(labels):
        y = 1 << i
        while x:
            p = x.bit_length()
            if p not in pivots:
                pivots[p] = x, y
                break
            u, v = pivots[p]
            x ^= u
            y ^= v
        else:
            kernel.append(y)
    assert len(kernel) == 17
    assert all(not dot(a, b) for a in base for b in kernel)
    triples = [bits([i, j, k]) for i, j, k in combinations(range(22), 3)
               if labels[i] ^ labels[j] ^ labels[k] == 0]
    assert len(triples) == 60
    reps = independent(base + kernel)[5:]
    assert len(reps) == 12
    images = [syndrome(triples, y) for y in reps]
    assert len(independent(images)) == 12
    counts, mask = Counter(), 0
    for i in range(1, 1 << 12):
        mask ^= images[(i & -i).bit_length()-1]
        counts[mask.bit_count()] += 1
    assert min(counts) == 16 and counts[16] == 15
    assert 12*min(counts) > 3*len(triples)
    print("Rank-five array, minimum incidence on 4095 nonzero forms", min(counts))


def golay_modifications():
    model, _ = hamming()
    base = [(x << 7) | model[x] for x in independent(model)]
    for i in range(22):
        repeated = [v | ((v >> i & 1)*3 << 22) for v in base]
        check(repeated, 24, 8, 1, 6, "")
        pivot = next(v for v in base if v >> i & 1)
        shortened = [v ^ (pivot if v >> i & 1 else 0) for v in base if v != pivot]
        shortened = [((v >> (i+1)) << i) | (v & ((1 << i)-1)) for v in shortened]
        check(shortened, 21, 12, 1, 6, "")
    print("One shortening and one tripling checked separately at all 22 Golay positions")


def repeated():
    check([63], 6, 8, 1, 1, "P6")
    for p in range(2, 14):
        rows = [15 << (4*i) for i in range(p)]
        rows.append(sum(12 << (4*i) for i in range(p)))
        check(rows, 4*p, 6, 3 if p == 2 else 2, 2*(p % 2), "")
    print("J_p checked for p from 2 through 13")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to run assertions.")
    twenty()
    forty_two()
    excluded_array()
    golay_modifications()
    repeated()
