#!/usr/bin/env python3
"""Exhaust all labeled self-orthogonal binary codes through length nine."""

from collections import Counter
from math import prod


def bases(n):
    # Reduced echelon bases, from least to most significant pivot.
    options = [[] for _ in range(n)]
    for v in range(1, 1 << n):
        if not v.bit_count() % 2:
            options[(v & -v).bit_length()-1].append(v)

    def visit(rows, used, start):
        yield rows
        for i in range(start, n):
            if used >> i & 1:
                continue
            for v in options[i]:
                if all((v & x).bit_count() % 2 == 0 for x in rows):
                    yield from visit(rows + (v,), used | v, i+1)

    return visit((), 0, 0)


def expected(n, h):
    # The even words modulo the radical form a symplectic space.
    def symp(r, k):
        if not 0 <= k <= r:
            return 0
        return (prod(2**(2*r-i) - 2**i for i in range(k))
                // prod(2**k - 2**i for i in range(k)))

    if not n:
        return int(h == 0)
    if n % 2:
        return symp(n//2, h)
    # Either the code contains 1, or its projection has 2^h lifts.
    return symp(n//2-1, h-1) + 2**h * symp(n//2-1, h)


def test_code(n, rows):
    h = len(rows)
    q = n-2*h
    columns = [sum(((v >> i) & 1) << j for j, v in enumerate(rows)) for i in range(n)]
    shadow = sum((v.bit_count()//2 % 2) << j for j, v in enumerate(rows))
    queue, dist = [0], {0: 0}
    for x in queue:
        for y in columns:
            if x ^ y not in dist:
                queue.append(x ^ y)
                dist[x ^ y] = dist[x]+1
    assert len(dist) == 1 << h
    # In a reduced echelon basis a weight-two codeword is a row. Its
    # two positions vanish on all other rows by orthogonality.
    removed = 2 * sum(v.bit_count() == 2 for v in rows)
    cap = 11*n - 4*(n-removed) - 3*q
    radius = max(dist.values())
    assert 22*radius <= cap
    # The only possible equality factors this short are disjoint
    # repetition blocks on two and four positions.
    union = 0
    for v in rows:
        union |= v
    blocks = (union == 2**n-1 and sum(v.bit_count() for v in rows) == n
              and all(v.bit_count() in (2, 4) for v in rows))
    assert (22*radius == cap) == blocks
    assert (22*dist[shadow] == cap) == (removed == n)
    if blocks:
        assert [x for x in queue if dist[x] == radius] == [(1 << h)-1]
    inactive = columns.count(0)
    active = n-removed-inactive
    defect = q-inactive
    slack = cap-4*inactive-22*radius
    assert slack >= 12*(active % 2)
    if active % 2:
        assert slack > 12  # A shortened Golay block needs 21 positions.
    if defect:
        assert cap-4*inactive-22*dist[shadow] >= 8
    if 0 < slack <= 8:
        # After removing repetitions and inactive positions, only J_2 and
        # the length-six repetition code fit below length ten.
        frequencies = sorted(Counter(v for v in columns if v).values())
        remaining = frequencies[removed//2:]
        farthest = sum(w == radius for w in dist.values())
        if slack == 6:
            assert (active, defect, farthest, remaining) == (8, 2, 3, [2]*4)
            assert dist[shadow] == removed//2
        else:
            assert (slack, active, defect, farthest, remaining) == (8, 6, 4, 1, [6])
            assert dist[shadow] == radius
    if q == 0 and not removed:
        assert all(7*n-22*w == 0 or 7*n-22*w >= 8 for w in dist.values())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to run assertions.")
    counts = []
    for n in range(10):
        actual = Counter()
        for basis in bases(n):
            test_code(n, basis)
            actual[len(basis)] += 1
        assert actual == {h: expected(n, h) for h in range(n//2+1)}
        counts.append(sum(actual.values()))
    print("All labeled self-orthogonal codes by length, 0 to 9", counts)
