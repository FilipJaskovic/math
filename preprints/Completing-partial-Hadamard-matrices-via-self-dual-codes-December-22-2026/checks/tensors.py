"""Tensor counts, and sign lines in a six-dimensional space at an odd prime."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O.")


def width28():
    source = run_path(str(Path(__file__).with_name("gains.py")))
    triples = [a for a in source["points"]().values() if len(a) == 3]
    assert len(triples) == 8
    for a, b in combinations(triples, 2):
        assert any(not source["perpendicular"](x, y) for x in a for y in b)

    def cap(r):
        return 2**(r-1) if r else 0

    cases = []
    for B in range(3, 11):
        for n in range(3, B+1):
            for j in range(n+1):
                for k in range(j+1):
                    if n+j+k+3-(j >= 2)-(k >= 2) > B:
                        continue
                    bound = 2*cap(n)+7*cap(j)+14*cap(k)+min(n, cap(n)-cap(j))
                    if bound > 23*(B//3)+(0, 3, 9)[B % 3]:
                        cases.append((B, n, j, k, bound))
    assert cases == [(9, 6, 0, 0, 70), (10, 3, 3, 3, 92), (10, 4, 3, 2, 76),
                     (10, 5, 2, 2, 79), (10, 6, 1, 0, 77), (10, 6, 2, 0, 84),
                     (10, 7, 0, 0, 135)]
    print("28 incompatible pairs of triples. Remaining tensor cases", cases)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cube(p):
    # Fix the first pivot positive. Negation acts on both inputs and forms.
    signs = [(1,)+x for x in product((1, -1), repeat=5)]
    tests = {}
    for c in product((-1, 0, 1), repeat=6):
        if c.count(0) >= 5 or next(t for t in c if t) < 0:
            continue
        tests[c] = sum(1 << i for i, x in enumerate(signs)
                       if dot(c, x) % p in (1, p-1))
    assert len(tests) == 358
    # Intersect acceptance sets. On each intersection count *all* forms
    # valid everywhere, including ones not used to make the intersection.
    full = (1 << 32)-1
    seen, queue = {full}, [full]
    constraints = {s for s in tests.values() if s.bit_count() >= 18}
    maxima = {}
    for mask in queue:
        valid = [c for c, s in tests.items() if not mask & ~s]
        k = mask.bit_count()
        maxima[k] = max(maxima.get(k, 0), 6+len(valid))
        assert len(valid) <= (3 if k == 18 else 2)
        if k >= 19 and len(valid) == 2:
            a, b = valid
            assert dot(a, a) == dot(b, b) == 3 and abs(dot(a, b)) == 2
            assert all(abs(dot(c, x)) == 1 for c in valid
                       for i, x in enumerate(signs) if mask >> i & 1)
        for t in constraints:
            s = mask & t
            if s.bit_count() >= 18 and s not in seen:
                seen.add(s)
                queue.append(s)
    assert maxima[18] == 9 and maxima[20] == 8
    assert len(queue) == (4569 if p == 3 else 4417)
    print("Prime", p, "intersections", len(queue), "maximal types by size", sorted(maxima.items()))


def costs():
    for prime, threshold, local, powers in ((7, 14, 10, 3**7), (7, 18, 10, 3**13),
                                             (5, 11, 6, 3**7), (5, 19, 6, 19**7)):
        assert prime**(threshold-local-1) < powers <= prime**(threshold-local)
    print("Numerical cutoffs at widths 28 and 20", (14, 18), (11, 19))


if __name__ == "__main__":
    width28()
    for prime in (3, 5, 7, 11):  # Absolute sums are at most six.
        cube(prime)
    costs()
