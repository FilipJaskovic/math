"""Binary deletion, square-root choices and the two linear gap estimates."""

from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")


def supports(labels):
    return {
        sum(((a & g).bit_count() % 2) << i for i, g in enumerate(labels))
        for a in range(8)
    }


def deletion(labels):
    words = supports(labels)
    e = 0
    for v in words:
        short = sum(x & ~v == 0 for x in words)
        assert short & (short - 1) == 0
        e = max(e, v.bit_count() - 2 * (short.bit_length() - 1))
    # A parity-check matrix, in systematic form by Gaussian elimination.
    pivots = {}
    for w in words:
        while w and w.bit_length() in pivots:
            w ^= pivots[w.bit_length()]
        if w:
            pivots[w.bit_length()] = w
    for j in sorted(pivots):
        for k in pivots:
            if k != j and pivots[k] >> (j - 1) & 1:
                pivots[k] ^= pivots[j]
    columns = [v ^ (1 << (j - 1)) for j, v in pivots.items()]
    removed = 0
    for col in columns:
        if (col & ~removed).bit_count() >= 2:
            removed |= col
    assert removed.bit_count() <= 4 * e
    remaining = [g for j, g in enumerate(labels) if not (removed >> j & 1)]
    small = supports(remaining)
    for v in small:
        if v.bit_count() > 2:
            assert any(x and x != v and x & ~v == 0 for x in small)


def binary():
    count = 0
    for n in range(1, 8):
        for labels in combinations_with_replacement(range(1, 8), n):
            deletion(labels)
            count += 1
    print("Gap: binary deletion on", count, "multisets")


def sign(x, mask):
    return (-1)**((x & mask).bit_count())


def circuits():
    # Weight distributions on an even-product sign vector.
    four = None
    for n, counts in [(4, (10, 7)), (5, (4, 13)), (6, (0, 15, 2))]:
        dist = {
            v: F(k, 17 * comb(n, w))
            for w, k in zip(range(2, n + 1, 2), counts)
            for v in range(1 << n) if v.bit_count() == w
        }
        assert sum(dist.values()) == 1
        if n == 4:
            four = dist
        for u in range(1, (1 << n) - 1):
            mu = sum(p * sign(u, v) for v, p in dist.items())
            if u.bit_count() in (1, n - 1):
                assert mu == F(-7, 17)
            elif n == 4:
                assert mu == F(11, 51)
            else:
                assert -F(5, 12) <= mu < F(3, 17)
    assert four
    for n in range(7, 129):
        p, q = (5, 12) if n % 2 else (7, 17)
        den = q**n + (-p)**n
        for j in range(1, n):
            num = (-p)**j * q**(n - j) + (-p)**(n - j) * q**j
            assert -5 * den <= 12 * num and 17 * num < 3 * den
            if j == 1:
                assert 17 * num <= -7 * den
    # Probability of the simultaneous conditions for a marked pair.
    for h in (3, 5, 6):
        assert sum(p for v, p in four.items() if sign(h, v) == 1) == F(31, 51)
        for z in range(16):
            p = sum(p for v, p in four.items() if sign(h, v) == sign(z, v) == 1)
            assert p >= F(5, 51)
    print("Gap: exact circuit means through length 128 and 48 simultaneous sign tests")


def roots():
    # Encode a root by (-1)^bit times 1 or i, depending on the square.
    # After removing those fixed phases the product condition prescribes parity.
    checked = 0
    for n in range(4, 11, 2):
        all_bits = (1 << n) - 1
        for imaginary in range(0, n + 1, 2):
            real = (1 << (n - imaginary)) - 1
            for parity in (0, 1):
                choices = [x for x in range(1 << n) if x.bit_count() % 2 == parity]
                best = max((x & real).bit_count() for x in choices)
                tilted = [x for x in choices if (x & real).bit_count() == best]
                # Uniform part has zero expectation on all proper subproducts.
                for s in range(1, all_bits):
                    val = F(sum(sign(s, x) for x in tilted), 5 * len(tilted))
                    assert abs(val) <= F(1, 5)
                    if s.bit_count() == 1 and s & real:
                        assert val <= -F(1, 10)
                    checked += 1
    print("Gap: conditional square-root moments on", checked, "proper subproducts")


def positive_table():
    # (D, number of single edges, T, W) at multiplicity one.
    rows = set()
    for d in range(1, 21):
        for singles in range(d % 2, d + 1, 2):
            for t in range(3*d + 1):
                w = -28 + 15*d - 6*t
                if w > 0 and 2*t >= d*(d-2) + singles:
                    rows.add((d, singles, t, w))
    assert rows == {
        (2, 0, 0, 2), (3, 1, 2, 5), (4, 0, 4, 8), (4, 0, 5, 2), (4, 2, 5, 2)
    }
    for d, singles, t, w in rows:
        if d > 2:
            assert d*(d-2) + singles > t
        for ell in (1, 2):
            assert -28 + 15*d - 6*(ell*(d-ell)+5-ell) < 0
            if (ell == 1 and singles) or (ell == 2 and singles < d):
                assert w <= ell + 2*t
                if w > 5:
                    assert ell == 2
    return rows


def constants():
    a = F(3, 8)
    p = (1-2*a)/3
    assert p == F(1, 12)
    distribution = {(x, y): (1-2*p)/4 if x and y else p/2
                    for x, y in product(range(3), repeat=2) if x or y}
    assert sum(distribution.values()) == 1 and min(distribution.values()) > 0
    for i, j in distribution:
        masses = [sum(v for (x, y), v in distribution.items() if (i*x+j*y) % 3 == r)
                  for r in range(3)]
        assert masses[1] == masses[2]
        assert masses[0] - masses[1] == (F(1, 8) if i and j else -a)
    unit = F(33, 4096)
    assert 2*(a + a**4) == 98*unit
    assert 2*(a*a - a**4) == 30*unit
    assert 2*(a**3 + a**4) == 18*unit
    assert 4*(a*a - F(1, 8)) == F(1, 16) > 4*unit
    assert (70*unit, 2*a**4, 36*unit) == (F(2310, 4096), F(162, 4096), F(1188, 4096))
    assert 70*unit/4 - 2*a**4 == F(1662, 16384) > F(10, 99)
    assert 36*unit == F(4752, 16384) < F(30, 99)
    assert 70*unit*3/8 == F(3465, 16384) < F(1, 4)
    # Check the endpoints and slopes in the higher-multiplicity estimates.
    assert 98 > 16*5 and 98 > 17*5
    for m in (2, 3):
        start = 70-98*m
        assert start + 16*(5*m-2) <= 2 and start + 15*(5*m-2) < 0
        assert start + 16*(5*m-3) < 0
        assert start + 14*(5*m-1) <= 0
        assert start + 45*m - 5*m < 0


def residual(points, bit, add, signed, bases):
    # For every simple sublist, remove any maximal packing of signed triples.
    # A packing is recorded just by its union. Try every basis of the residue.
    full = (1 << len(points)) - 1
    triples = set()
    spans = {(0, 0, 0)}
    for g in points:
        spans.add((bit(g), 0, 0))
    for g, h in combinations(points, 2):
        one = bit(g) | bit(h)
        two = sum(bit(add(g, x)) for x in signed(h))
        spans.add((one, two, 0))
        for x in signed(h):
            triples.add(one | bit(add(g, x)))
    for one, two, _ in bases:
        spans.add((one, two, full ^ one ^ two))
    assert len(triples) == 52 and len(spans) == 1 + 13 + 78 + 234
    unions = {0}
    for triple in triples:
        unions |= {u | triple for u in unions if not u & triple}
    cases = 0
    for one, two, three in spans:
        subset = three
        while True:
            left = one | subset
            if not any(left & b == b for b in triples):
                y = left.bit_count()
                for u in unions:
                    if left & u:
                        continue
                    mask = left | u
                    c = (u & (one | two | three)).bit_count()
                    excess = max(0, y + c - 4*one.bit_count())
                    # The expected contribution times 32. Outside the span it is zero.
                    total = 16*one.bit_count() - 4*(mask & two).bit_count() + (mask & three).bit_count()
                    assert 16*total >= 61*y + c - 65*excess
                    assert 51*total >= 192*y - 272*excess + int(y > 0)
                    cases += 1
            if not subset:
                break
            subset = (subset - 1) & three
    print("Gap: maximal triple unions with a basis of the remaining span", cases)


def ternary_exchange():
    def point(v):
        return max(v, tuple(-x % 3 for x in v))

    def add(*vs):
        return tuple(sum(t) % 3 for t in zip(*vs))

    def signed(v):
        return (v, tuple(-x % 3 for x in v))

    points = [v for v in product(range(3), repeat=3) if any(v) and v == point(v)]
    assert len(points) == 13
    bits = {v: 1 << i for i, v in enumerate(points)}

    def bit(v):
        return bits[point(v)]

    full = (1 << 13) - 1
    bases, tetra = [], set()
    for triple in combinations(points, 3):
        one = sum(map(bit, triple))
        pairs = {}
        for v, w in combinations(triple, 2):
            pairs[v, w] = sum(bit(add(v, u)) for u in signed(w))
        two = 0
        for pair in pairs.values():
            two |= pair
        if two.bit_count() != 6 or one & two:
            continue
        centers = []
        for i, a in enumerate(triple):
            b, c = [v for v in triple if v != a]
            star = two ^ pairs[b, c]
            witnesses = []
            for x, y in product(signed(b), signed(c)):
                face = one | bit(add(a, x)) | bit(add(a, y)) | bit(add(a, x, y))
                assert face.bit_count() == 6
                witnesses.append(face)
                tetra.add(face)
            centers.append((bit(a), star, witnesses))
        bases.append((one, two, centers))
    assert len(bases) == len(tetra) == 234
    assert all(sum(not u & v for v in tetra) == 3 for u in tetra)
    residual(points, bit, add, signed, bases)
    table = positive_table()
    tested = [0, 0]
    ties = low = 0
    for mask in range(1 << 13):
        present = any(f & mask == f for f in tetra)
        # One possible extra copy of a fixed line, by transitivity.
        for extra in range(1 + (mask & 1)):
            def count(s):
                return (s & mask).bit_count() + (s & extra)

            choices = [(count(two) - 4*count(one), one, two, centers)
                       for one, two, centers in bases if one & mask == one]
            if not choices:
                continue
            best = min(row[0] for row in choices)
            tested[extra] += 1
            for value, one, two, centers in choices:
                if value != best:
                    continue
                ties += 1
                n1, n2, n3 = count(one), count(two), count(full ^ one ^ two)
                total, paired = 0, False
                for axis, star, witnesses in centers:
                    m, d = count(axis), count(star)
                    w = 70 - 98*m + 15*d - 6*n3
                    if w > 0:
                        assert m == 1 and (star & mask).bit_count() == d
                        edges = [(direction, (star & other & mask).bit_count())
                                 for direction, other, _ in centers if direction != axis]
                        u = sum(ell == 1 for _, ell in edges)
                        assert (d, u, n3, w) in table
                        if n3:
                            low += 1
                            assert any(f & mask == f for f in witnesses)
                        else:
                            paired |= any(ell == 2 and count(v) == 1 for v, ell in edges)
                    total += w
                assert total == 210 - 98*n1 + 30*n2 - 18*n3
                assert total <= 36*int(present) + 4*int(paired)
    print("Gap: ternary rank-three lists, simple and with one repeated direction", tested)
    print("Gap:", len(tetra), "tetrahedra,", ties, "minimizing bases,", low, "positive nonleaves")


def embedding():
    rows = [(1, 1, 0, -1, 0, 0), (0, 0, 1, 1, 0, -1), (0, -1, 0, 0, -1, 1)]
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1)]

    def gram(matrix):
        return [[sum(x*y for x, y in zip(v, w)) for w in matrix] for v in matrix]

    assert gram(rows) == gram(signs) == [[4*(i == j)-1 for j in range(3)] for i in range(3)]
    (a, b, c), (d, e, f), (g, h, i) = gram(rows)
    assert a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g) == 16
    assert [(v[0], v[2], -v[4]) for v in rows] == [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def estimates():
    target = F(5, 17)
    exceptional = F(31, 102)
    tilt = F(5, 8)
    assert exceptional - F(31, 51) / 60 < target
    assert F(31, 51) * (1 - F(5, 12)) / 2 >= F(5, 51)
    assert exceptional - F(5, 51) * tilt / 6 < target
    assert 1 - 3 * exceptional * (1 + tilt / 3) >= -F(2, 17)
    assert (1 + F(11, 51)**2) / 4 + tilt**2 / 18 < target
    assert exceptional + tilt / 6 < 2 * target
    assert (1 + max(tilt**2 / 3, F(2, 15))) / 2 < 2 * target
    assert F(5, 12)**2 < F(3, 17)
    a = F(3, 8)
    assert F(31, 51) * (1 + 2 * a * a) / 3 < target
    assert (1 + 2 * a * a) / 9 < target
    # In the residual span count also the removed positions lying in it.
    b = F(1, 4)
    coeff = 2*(b + b**4)
    assert b < a
    assert coeff/4 - 2*b**4 == F(61, 512) > F(2, 17)
    assert coeff/4 - 2*b*b == F(1, 512)
    assert 3*coeff/8 == F(195, 1024) < F(1, 4)
    constants()
    for gain, factor in [(F(2, 17), 6), (F(10, 99), F(104, 15))]:
        assert gain <= F(2, 17)
        assert -1 + 4 * (2 * F(2, 17) + F(16, 17)) + F(1, 4) < 4
        assert 1 + 2 / gain == 3 * factor
        assert 2 + 8 / gain < 12 * factor and 3 < 27 * factor and 15 * factor > 1
    print("Gap: order-four marginals, two character biases and both linear inequalities")


if __name__ == "__main__":
    binary()
    circuits()
    roots()
    ternary_exchange()
    embedding()
    estimates()
