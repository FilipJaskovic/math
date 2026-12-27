#!/usr/bin/env python3
"""Root counts, two gluings and all short classes in the auxiliary lattices."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, isqrt


def blichfeldt_power(n):
    # Rational upper bound for b_n^n from the half-integer gamma recurrence.
    pi = Fraction(314, 100)
    if n % 2:
        t = (n+3)//2
        gamma2 = pi * Fraction(factorial(2*t), 4**t * factorial(t))**2
    else:
        gamma2 = factorial(n//2+1)**2
    return (2/pi)**n * gamma2


def candidates():
    assert all(blichfeldt_power(n)**2 < 3**n for n in range(1, 6))
    assert all(blichfeldt_power(n) < 2**n for n in range(1, 8))
    assert 16*blichfeldt_power(6) < 3**6
    types = [(r, r+1, "A") for r in range(1, 20)]
    types += [(r, 2*r-2, "D") for r in range(4, 20)]
    types += [(6, 12, "E"), (7, 18, "E"), (8, 30, "E")]

    def fill(total, h, start=0):
        if not total:
            yield ()
        for i in range(start, len(types)):
            r, value, letter = types[i]
            if h == value and r <= total:
                for rest in fill(total-r, h, i):
                    yield (letter+str(r),) + rest

    table = {}
    for j in range(8, 20):
        systems = list(fill(j, 2*(23-j)))
        if j in (16, 18, 19):
            size = 1 if j == 16 else 2
            excess = size * 2**(24-j)
            h = (excess + 32*(23-j))//16
            if j == 16:
                systems += list(fill(j, h))
            else:
                h_line = h-excess*(j-16)//16
                assert h_line in (0, 2)
                systems += [items + (("A1",) if h_line else ()) for items in fill(j-1, h)]
        if systems:
            assert not any("D4" in system for system in systems)
            table[j] = max(map(len, systems))
    assert table == {8: 1, 12: 1, 14: 2, 15: 1, 16: 2, 17: 2, 18: 3, 19: 3}

    # Try all dimensions and both types of discriminant forms independently.
    def additions(a):
        if not a:
            return [0]
        return [a, a+2] if a % 2 == 0 else [a]

    allowed = set()
    for m in range(7, 14):
        for q in range(m+1):
            p = m-q
            for d, e in product(additions(q), additions(p)):
                if m+d <= 21 and m > d+1:
                    continue
                j = m+e
                assert j <= 19
                if j not in table or (e == p+2 and p == 2):
                    continue
                if e > table[j]:
                    continue
                assert e == p
                allowed.add((m, q))
    assert allowed == {(7, 6), (8, 8), (11, 10), (12, 10), (12, 12), (13, 12)}
    print("Possible (rank, discriminant exponent) of the nonzero perpendicular", sorted(allowed))


def representatives(n, limit):
    """Enumerate D_n^+ up to squared length limit, scaling coordinates by two."""
    def visit(prefix, budget, odd):
        if len(prefix) == n:
            if sum(prefix) % 4 == 0:
                yield prefix
            return
        largest = isqrt(budget-(n-len(prefix)-1)*odd)
        largest -= (largest-odd) % 2
        for z in range(-largest, largest+1, 2):
            yield from visit(prefix + (z,), budget-z*z, odd)

    for parity in (0, 1):
        yield from visit((), 4*limit, parity)


def key(z):
    # For points z/2 and w/2 the difference belongs to 2D_n^+ iff
    # z-w has every entry 0 or every entry 2 mod 4, and sum 0 mod 8.
    r = tuple(a % 4 for a in z)
    return min(r, tuple(a ^ 2 for a in r)), sum(z) % 8


def norm4(z):
    return sum(a*a for a in z)


def short_classes():
    for n in [8, 12]:
        minima = {}
        roots = 0
        for z in representatives(n, n//2):
            a = norm4(z)
            roots += a == 8
            k = key(z)
            minima[k] = min(minima.get(k, a), a)
        assert roots == 2*n*(23-n)
        assert len(minima) == 1 << n and max(minima.values()) == 2*n
        print("Rank", n, "classes by minimum norm",
              sorted(Counter(a//4 for a in minima.values()).items()))

    # Project E8 to M = E7 perpendicular to e1-e2. For points of the
    # perpendicular, congruence modulo 2M is exactly congruence modulo 2E8.
    halves = [{}, {}]
    roots = 0
    for z in representatives(8, 6):
        if z[0] == z[1]:
            y, i = z, 0
            roots += norm4(y) == 8
        elif (z[0]-z[1]) % 4 == 2 and norm4(z) <= 16:
            y, i = ((z[0]+z[1])//2,)*2 + z[2:], 1
        else:
            continue
        old = halves[i].get(key(y))
        if old is None or norm4(y) < norm4(old):
            halves[i][key(y)] = y
    assert roots == 126 and [len(d) for d in halves] == [128, 128]
    r = tuple(2*a for a in next(iter(halves[1].values())))
    minima = {}
    for half in halves:
        twin = {k: key(tuple(a+b for a, b in zip(z, r))) for k, z in half.items()}
        assert all(twin[k] != k and twin[twin[k]] == k for k in half)
        for x, y in product(half, repeat=2):
            k = min((x, y), (twin[x], twin[y]))
            a = norm4(half[x]) + norm4(half[y])
            minima[k] = min(minima.get(k, a), a)
    assert len(minima) == 1 << 14 and max(minima.values()) == 28
    assert all(a % 4 == 0 for a in minima.values())
    print("Rank 14 classes by minimum norm",
          sorted(Counter(a//4 for a in minima.values()).items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to run assertions.")
    candidates()
    short_classes()
