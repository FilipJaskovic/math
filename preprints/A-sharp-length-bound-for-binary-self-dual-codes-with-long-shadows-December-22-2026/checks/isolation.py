#!/usr/bin/env python3
"""Check the first gaps for independent flats and for code lengths in Appendix F."""

from itertools import combinations
from math import comb


def flat_triples(r):
    # A spanning set may be given the coordinate basis. To bar a flat of
    # size three it must meet the four remaining vectors in each such span.
    basis = set(1 << i for i in range(r))
    rest = sorted(set(range(1, 1 << r)) - basis)
    masks = [(x ^ y, x ^ z, y ^ z, x ^ y ^ z) for x, y, z in combinations(basis, 3)]

    def survivors(size):
        for extra in combinations(rest, size-r):
            A = basis.union(extra)
            if any(not any(v in A for v in m) for m in masks):
                continue
            if any(x ^ y not in A and x ^ z not in A and y ^ z not in A
                   and x ^ y ^ z not in A for x, y, z in combinations(A, 3)):
                continue
            yield A

    F = (2 + r % 2)*2**(r//2) - 2
    assert not any(survivors(F+1))
    # For r=5, e=2 every surviving first enlargement has three labels
    # any pair of which is a flat, precluding two colors.
    count = 0
    for A in survivors(F+2):
        if r == 5:
            assert any(x ^ y not in A and x ^ z not in A and y ^ z not in A
                       for x, y, z in combinations(A, 3))
        count += 1
    assert count > 0
    print("Flat bound two, rank", r, "excluded", comb(len(rest), F+1-r),
          "candidates at gap one, survivors at gap two", count)
    return count


def spectrum(a, r):
    v = [a.get(x, 0) for x in range(1 << r)]
    for bit in range(r):
        for i in range(1 << r):
            j = i ^ (1 << bit)
            if i < j:
                v[i], v[j] = v[i]+v[j], v[i]-v[j]
    return v


def singleton_lifts(d):
    # At negative minimum three, removing the uniquely exceptional
    # sign must leave a character.
    points = range(1, 1 << d)
    count = 0
    for m in range(1 << len(points)):
        a = {x: 1-2*(m >> (x-1) & 1) for x in points}
        if min(spectrum(a, d)) == -3:
            assert sum(sum(c != (-1)**((u & x).bit_count()) for x, c in a.items()) == 1
                       for u in range(1 << d)) == (3 if d == 2 else 1)
            count += 1
    assert count == (4 if d == 2 else 56)
    print("Exceptional lifts in dimension", d, count)


def meeting(t):
    r = 2*t+1
    F = 3*(1 << t)-2
    for opposite in (False, True):
        # The two spaces share the low bit. Opposite characters cancel
        # the shared point, equal signs give multiplicity two there.
        a = dict.fromkeys(range(1, 2 << t), 1)
        for x in range(1, 2 << t):
            y = (x & 1) | ((x >> 1) << (t+1))
            a[y] = a.get(y, 0) + (-1 if opposite and x & 1 else 1)
        if opposite:
            assert a.pop(1) == 0
        assert min(spectrum(a, r)) == -2
        assert len(a)-F == (1 << t)-1-opposite
        assert sum(abs(c) for c in a.values())-F == (1 << t)-2*opposite
    distinct = {x: 1 for x in range(1, 1 << (t-1))}
    distinct.update({x << (t-1): 1 for x in range(1, 1 << (t+2))})
    assert min(spectrum(distinct, r)) == -2
    assert len(distinct)-F == 3*(1 << (t-1))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to run assertions.")
    assert flat_triples(4) > 0
    assert flat_triples(5) == 40
    for d in (2, 3):
        singleton_lifts(d)
    for t in range(2, 8):
        meeting(t)
    print("Shared-line and distinct-column examples for t = 2 through 7")
