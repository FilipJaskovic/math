"""Maximum deficit. Small certificates and the subgroup orders of the Walsh family."""

from fractions import Fraction
from itertools import combinations
from math import comb, gcd

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def slopes(groups):
    return [tuple((i & x).bit_count() % 2 for x in groups)
            for i in range(1, max(groups)+1)]


def check_four():
    groups = tuple(map(int, "7300553472462161"))
    assert all(groups.count(i) == 2 for i in range(8))
    Q = [(1, 1, 1, 2), (-1, 1, -2, 1), (-1, 2, 1, -1), (-2, -1, 1, 1)]
    H = [(0,)*j + tuple(int(i == k) for k in range(4)) + Q[i] + (0,)*(8-j)
         for j in (0, 8) for i in range(4)]
    assert all(dot(x, y) % 8 == 0 for x in H for y in H)

    def syndrome(x):
        return tuple(dot(x, y) % 4 for y in H)

    # E = (P + H) intersect P-perp. H is the kernel of the syndrome.
    rows = [(1,)*16, tuple(2*int(x == 0) for x in groups)] + slopes(groups)
    assert all(dot(x, x) % 8 == 0 and all(dot(x, y) % 4 == 0 for y in rows)
               for x in rows)
    candidates = []
    for A in combinations([i for i, t in enumerate(groups) if t], 8):
        x = tuple(int(i in A) for i in range(16))
        candidates.append((x, syndrome(x)))
    counts = []
    image = {(0,)*8}
    for size, v in enumerate(rows, 1):
        col = syndrome(v)
        image = {tuple((a+j*b) % 4 for a, b in zip(s, col, strict=True))
                 for s in image for j in range(4)}
        if size in (2, 3, 4, 9):
            counts.append(1+sum(s in image and all(dot(x, y) % 4 == 0 for y in rows[:size])
                                for x, s in candidates))
    assert counts == [1, 2, 4, 8]
    print("m=4: oriented candidates", len(candidates), "row counts", *counts)


def order(rows, q):
    """Image size modulo a prime power, by unit pivots and division."""
    if not rows or not rows[0] or q == 1:
        return 1
    for i, row in enumerate(rows):
        for j, a in enumerate(row):
            if gcd(a, q) == 1:
                b = pow(a, -1, q)
                rest = [[(x-y*b*z[j]) % q for k, (x, y) in enumerate(zip(z, row)) if k != j]
                        for r, z in enumerate(rows) if r != i]
                return q*order(rest, q)
    p = next(p for p in range(2, q+1) if q % p == 0)
    return order([[x//p for x in row] for row in rows], q//p)


def check_six():
    groups = tuple(i//3 for i in range(24))
    P = [(1,)*24, tuple(2*int(x == 0) for x in groups)] + slopes(groups)
    binary = "fc0900 e07ab8 003018 1c2e10 687e38 440fc0 027fc6 028005"
    ternary = ("120111201120111222000222", "000012120021000000000000",
               "000000000000120000120120", "000000000000000120120210")
    D2 = [(1,)*24] + [tuple((int(s, 16) >> i) & 1 for i in range(24))
                      for s in binary.split()]
    D3 = [(1,)*24] + [tuple(map(int, s)) for s in ternary]
    for p, D, d in ((2, D2, 9), (3, D3, 5)):
        assert all(dot(x, y) % p == 0 for x in P+D for y in P+D)
        assert [order(A, p) for A in (D, P, D+P)] == [p**d, p**(13-d), p**12]
    assert all(sum(a % 2 for a in x) % 4 == 0 for x in P+D2)

    # Only the last 21 bits can be one. Match opposite syndromes and total weight 12.
    columns = list(zip(*D2[1:], *D3[1:]))
    moduli = (2,)*8 + (3,)*4

    def subsets(positions, sign):
        table = [(0, (0,)*12)]
        for i in positions:
            table += [(mask | (1 << i), tuple((x+sign*y) % p for x, y, p in
                                               zip(s, columns[i], moduli, strict=True)))
                      for mask, s in table]
        return table

    left = {}
    for x, s in subsets(range(3, 12), 1):
        left.setdefault((x.bit_count(), s), []).append(x)
    hits = {x | y for y, s in subsets(range(12, 24), -1)
            for x in left.get((12-y.bit_count(), s), [])}
    assert hits == {sum(a << i for i, a in enumerate(v)) for v in P[2:]}
    print("m=6: binary and ternary ranks 9 and 5, balanced hits", len(hits), "of", comb(21, 12))


def subgroup_orders():
    count = 0
    for m, factors in ((5, [5]), (6, [2, 3]), (8, [8]), (9, [9]), (10, [2, 5]),
                       (12, [4, 3]), (16, [16]), (30, [2, 3, 5])):
        h = 4 if m % 2 else 8
        b = 4*m//h
        V = slopes(range(h))
        for mask in range(1 << (h-1)):
            chosen = [x for i, x in enumerate(V) if mask >> i & 1]
            P = [(1,)*h, (m//b,) + (0,)*(h-1)] + chosen
            size = 1
            for q in factors:
                size *= order(P, q)
            factor = 1 if h == 4 else order(chosen, 2)
            assert size == m*b*b**min(len(chosen), h-2)*factor
            count += 1
    print("Walsh subgroup orders:", count, "subsets at eight moduli")


def probabilities():
    for m in (5, 8):
        h = 4 if m == 5 else 8
        first = sum(Fraction(1, t**(2*m-h-1)) for t in range(2, m+1) if m % t == 0)
        second = Fraction(comb(4*m-4*m//h, 2*m)*m**(h-1), m**(2*m-2)*(1 if h == 4 else 16))
        assert first+second < 1
    assert Fraction(2**21, 7**9) < Fraction(1, 16)
    assert Fraction(2**35, 16*10**11) < Fraction(1, 16)


if __name__ == "__main__":
    check_four()
    check_six()
    subgroup_orders()
    probabilities()
