#!/usr/bin/env python3
"""The incidence gap, small caps and the estimates in the distance proof."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations
from math import comb


def excess(points, r):
    # Evaluate the unsigned transform directly for the small cap test.
    return -min(sum((-1) ** (x & y).bit_count() for x in points)
                for y in range(1 << r))


def orthogonal():
    """Count all ordered orthogonal bases, by total triple incidence."""
    def inc(x):
        j = x.bit_count()
        return j * comb(7-j, 2) + comb(j, 3)

    @lru_cache(maxsize=None)
    def extend(rows, n):
        if not n:
            return Counter({0: 1})
        out = Counter()
        for x in rows:
            keep = tuple(y for y in rows if (x & y).bit_count() % 2 == 0)
            for s, count in extend(keep, n-1).items():
                out[s + inc(x)] += count
        return out

    counts = extend(tuple(x for x in range(128) if x.bit_count() % 2), 7)
    assert counts == {105: 40320, 121: 35 * 40320}
    print("Orthogonal 7 by 7 matrices by total triple incidence", sorted(counts.items()))


def cap_budget():
    laws = {}
    for d in range(1, 10):
        choices = (2, 3, 3, 3) if d == 4 else (min(3, d-1),)
        cost = 2**d-1 + 16 * Fraction(sum(choices), len(choices))
        assert cost >= 20*d-21 + 2*(d == 1)
        if d >= 2:
            laws[d] = tuple(Fraction(sum(comb(m, i) for m in choices),
                                     (2**(d-1)-1) * len(choices))
                            for i in range(1, 4))
    assert laws[4] == tuple(Fraction(x, 28) for x in (11, 10, 3))

    def positive(dims):
        weights = [Fraction(1)]
        for d in dims:
            sums = [Fraction(0)] * (len(weights) + 3)
            for i, x in enumerate(weights):
                for j, y in enumerate(laws[d], 1):
                    sums[i+j] += x*y
            weights = sums
        return sum(weights[4::2], Fraction(0)) / 2**len(dims)

    # Above d=5 each nonempty expansion probability decreases. At t>=4
    # the lift probability alone suffices.
    best = [max(positive(ds) for ds in product(range(2, 6), repeat=t))
            for t in (1, 2, 3)]
    assert best[1] == Fraction(25, 448)
    assert max(best) < Fraction(1, 16)
    print("Cap proof, maximal positive contributions for 1, 2, 3 blocks",
          ", ".join(map(str, best)))


def xor_all(values):
    total = 0
    for v in values:
        total ^= v
    return total


def small_caps():
    # A spanning cap may be normalized to contain the coordinate vectors.
    counts = []
    for r in range(1, 6):
        a = {1 << i: 1 for i in range(r)}
        pool = [x for x in range(1, 1 << r) if x.bit_count() >= 3]

        def search(i):
            if i == len(pool):
                # Every minimally dependent set has at most r+1 members.
                # A cap has no shorter dependency than four.
                girth = next((k for k in range(4, r+2)
                              if any(xor_all(c) == 0 for c in combinations(a, k))), None)
                forced = r if girth is None else girth - girth % 2 - 2
                e = excess(a, r)
                assert len(a) + 37*e >= 20*r + 2*forced
                assert len(a) == 1 or e*e > len(a)
                return 1
            count = search(i+1)
            x = pool[i]
            if not any((x ^ y) in a for y in a):
                a[x] = 1
                count += search(i+1)
                del a[x]
            return count

        counts.append(search(0))
    print("Spanning caps containing the coordinate basis, ranks 1 to 5", counts)


def five_cycle():
    # Build the code itself and use the coset syndrome graph to find all
    # minima independently of the shadow calculation in the text.
    def encode(i, block):
        return block << (4*i)

    rows = [encode(i, 15) for i in range(5)]
    rows += [encode(i, 5) ^ encode((i-1) % 5, 6) ^ encode((i+1) % 5, 6)
             for i in range(5)]
    words = [0]
    for v in rows:
        words += [x ^ v for x in words]
    assert len(set(words)) == 1024
    assert min(x.bit_count() for x in words if x) == 4

    def syndrome(x):
        return sum(((x & v).bit_count() % 2) << j for j, v in enumerate(rows))

    assert all(syndrome(x) == 0 for x in words)
    shadow = sum((x.bit_count()//2 % 2) << j for j, x in enumerate(rows))
    columns = [syndrome(1 << i) for i in range(20)]
    queue, dist = [0], {0: 0}
    for x in queue:
        for y in columns:
            if x ^ y not in dist:
                queue.append(x ^ y)
                dist[x ^ y] = dist[x]+1
    assert len(dist) == 1024 and max(dist.values()) == dist[shadow] == 6
    assert 7*20-22*dist[shadow] == 8
    print("Five-cycle code, coset minima", sorted(Counter(dist.values()).items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to run assertions.")
    orthogonal()
    five_cycle()
    cap_budget()
    small_caps()
