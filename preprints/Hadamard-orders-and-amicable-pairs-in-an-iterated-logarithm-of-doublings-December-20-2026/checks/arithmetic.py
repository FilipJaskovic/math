"""Finite arithmetic checks. They do not sample the asymptotic product laws.

For digit matching the inputs are arbitrary representatives in their residue
classes with the maximum permitted excess. For coefficient selection, trial
values test the congruence and gcd mechanism independently of the sieve.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, gcd, lcm, prod
from random import Random


def margins():
    tiny = Fraction(1, 10**60)
    beta = Fraction(1, 10**56)
    nu, delta = Fraction(1, 10**16), Fraction(1, 10**11)
    kappa, xi = Fraction(1, 10**7), Fraction(1, 10**6)
    assert 132 * tiny < nu
    assert 61 * tiny < beta < Fraction(1, 2 * 10**42)
    assert 10 * nu * (4 / xi + 3) < Fraction(1, 100)
    assert tiny / 4 + Fraction(24, 10**100) / kappa < tiny
    assert 8 / kappa / 10**40 < nu
    assert 2 * (2 * nu + Fraction(2, 10**40)) / kappa < Fraction(1, 1000)
    assert 5 * delta / kappa < Fraction(1, 2)
    assert delta / 2 > 5 * nu + Fraction(1, 2 * 10**15)
    assert (1 - 30 * tiny) * (1 + 100 * tiny) > 1 + 69 * tiny
    assert 804 * kappa < Fraction(1, 1000)
    assert Fraction(8**400 * 3**16, factorial(400)) * 2 < Fraction(1, 10**14)
    assert delta / 2 - Fraction(1, 10**28) > Fraction(1, 10**12)
    assert Fraction(1, 8) - Fraction(3, 100) >= Fraction(9, 100)
    print("Checked the exponent margins and sieve truncation error.")


def sieve_bounds():
    # Smaller truncations make the sign inequalities nontrivial on small examples.
    def truncated(n, k):
        return sum((-1)**j * comb(n, j) for j in range(k + 1))

    for counts in product(range(10), repeat=4):
        orders = (2, 4, 6, 8)
        upper = [truncated(n, k) for n, k in zip(counts, orders)]
        correction = sum(
            comb(n, k) * prod(upper[:i] + upper[i+1:])
            for i, (n, k) in enumerate(zip(counts, orders))
        )
        assert prod(upper) - correction <= int(not any(counts)) <= prod(upper)
    print("Checked 10,000 grouped sieve bounds")


def allocations():
    alphabet = (3, 5, 9, 15, 21, 25, 35, 45)
    tested = 0
    for q in (1, 9, 25, 27, 45, 75, 105, 225, 675, 11025, 3**7 * 5**5):
        sizes = Counter()
        for ys in product(alphabet, repeat=4):
            left = q
            ds = []
            for y in ys:
                d = gcd(left, y)
                ds.append(d)
                left //= d
            assert prod(ds) == gcd(prod(ys), q)
            sizes[tuple(ds)] += 1
            tested += 1
        for ds, observed in sizes.items():
            expected, left = 1, q
            for d in ds:
                expected *= sum(gcd(left, y) == d for y in alphabet)
                left //= d
            assert observed == expected
    print(f"Checked {tested} allocations of factors of composite draws")


def local_shifts():
    count = 0
    for p in (3, 5, 7, 11, 13):
        for q in (p, p**2, p**3):
            for r in range(1, 10):
                c = 1 << (r + 1)
                for w, scale in ((1, c), (1, 6*c), (3, c), (5, c)):
                    if scale % p:
                        residues = {(w + scale*u) % q for u in range(q) if u % p}
                        assert residues == {x for x in range(q) if (x-w) % p}
                    else:
                        assert p == 3 and w == 1
                    count += 1
            if p == 3:
                for scale in (4, 8, 16):
                    outputs = [{(1 + s*x) % p for x in (1, 2)} - {0}
                               for s in (scale, 6*scale)]
                    assert outputs == [{2}, {1}]
    for a in range(2, 20):
        q = 1 << a
        units = {1}
        x = 5 % q
        while x != 1:
            assert x not in units
            units.add(x)
            x = x * 5 % q
        assert len(units) == q // 4
        assert units | {3*x % q for x in units} == set(range(1, q, 2))
    print(f"Checked {count} odd prime-power cases and the generators through modulus 2^19")


def logstar(n):
    j = 0
    while n > 2:
        j += 1
        n = (n - 1).bit_length()
    return j


def valuation(n):
    assert n > 0
    return (n & -n).bit_length() - 1


def match(target, digits, second, rng):
    assert digits >= 1 and target % 2
    j, value, excess, steps = 1, 1, 0, 0
    while j < digits:
        end = min(digits, j + (1 << (j - 1)) if second else 2 * j)
        modulus = 1 << end
        quotient = target * pow(value, -1, modulus) % modulus
        if quotient != 1:
            i = valuation(quotient - 1)
            d = end - i
            assert j <= i < end
            u = (quotient - 1) >> i
            if second:
                z, e = match(u, d, False, rng)
            else:
                z = u + (rng.getrandbits(2 * d) << d)
                e = d - 1
            assert z % (1 << d) == u and 0 <= e <= i - 1
            # Raise the supplied length by doubling and insert around 1.
            factor = 2 * ((z << e) << (i - 1 - e)) + 1
            value *= factor
            excess += 1
        assert (value - target) % modulus == 0
        j = end
        steps += 1
    assert excess <= steps <= (logstar(digits) + 3 if second else (digits - 1).bit_length())
    assert value.bit_length() <= (10**10 if second else 10**9) * digits
    return value, excess


def low_coefficient(m, k, rng):
    # Allow a larger k in finite tests so the proof's size inequality already holds.
    h = k // 4
    a = m % (1 << h)
    if (m - a) % (1 << k) == 0:
        return a
    v = valuation(m - a)
    z, e = match((m-a) >> v, k-v, True, rng)
    assert e <= v-1 and z.bit_length() <= 10**10 * (k-v)
    return a + (2 * (z << e) << (v-1-e))


def correction(m, r, rng):
    k = max(40, logstar(r) + 8)
    base = low_coefficient(m, k, rng)
    assert base % (1 << k) == m % (1 << k)
    quotient = m * pow(base, -1, 1 << r) % (1 << r)
    if quotient == 1:
        return base, base
    i = valuation(quotient-1)
    t, e = match((quotient - 1) >> i, r-i, True, rng)
    assert e+1 <= i-1
    y = rng.getrandbits(r) | 1
    while True:
        part = 1 + (t << i) * (1 + (y << r))
        if gcd(part, m) == 1 and gcd(y, 1 + (t << i)) == 1:
            return base, base * part
        y += 2


def check_lengths():
    rng = Random(987)
    for r in range(42, 513):
        m = rng.getrandbits(128 * r) | 1 | (1 << (128 * r))
        base, b = correction(m, r, rng)
        assert 0 < b < m and (m-b) % (1 << r) == 0
        n = (m-b) >> r
        assert gcd(b, n) == gcd(b, m) == gcd(base, m)
        c = 1 if n & 1 else 2
        y1, y3 = rng.getrandbits(r) | 1, rng.getrandbits(r) | 1
        y2 = n - b*y1 - c*y3
        assert y2 > 0 and y2 & 1
        length = 2 * (2*b) * (1 + (y1 << r))
        length += 2 * (y2 << (r+1))
        length += 2 * ((c*y3) << (r+1))
        assert length == 4*m
    print("Checked 471 two-stage coefficient corrections and final insertions")


def local_factors():
    count = 0
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        # For two fixed units, the second summand is determined. Count its failures.
        for b in range(p):
            if p == 2 and b == 0:
                continue
            for c in (1, 2):
                excluded = Counter((b * x + c * z) % p for x in range(1, p) for z in range(1, p))
                for n in range(p):
                    solutions = (p - 1)**2 - excluded[n]
                    observed = Fraction(p * solutions, (p - 1)**3)
                    if p == 2:
                        expected = 2 if n % 2 == c % 2 else 0
                    else:
                        ramanujan = p - 1 if n == 0 else -1
                        expected = (1 + Fraction(ramanujan, (p - 1)**2) if b == 0
                                    else 1 - Fraction(ramanujan, (p - 1)**3))
                        assert expected >= 1 - Fraction(1, (p - 1)**2)
                    assert observed == expected
                    count += 1
    print(f"Checked {count} local density factors by counting unit triples")


def phase_split():
    cases = 0
    for q in range(1, 125):
        for b in (1, 15, 49):
            g = gcd(q, b)
            q1 = q // g
            for c in (1, 2):
                k = gcd(q, c)
                q2 = q // k
                for w in (1, 3, q, 45):
                    d1 = gcd(w, q1)
                    m1 = q1 // d1
                    for u in (1, 5, 9, q, 14):
                        d2 = gcd(u, q2)
                        m2 = q2 // d2
                        j = gcd(m2, 2)
                        q3 = m2 // j
                        for v in (1, 7, q, 21, 24):
                            d3 = gcd(v, q3)
                            m3 = q3 // d3
                            x, y, z = w // d1, u // d2, v // d3
                            a1, a2, a3 = b // g, c // k, 2 * c // k // j
                            assert gcd(a1 * x, m1) == gcd(a2 * y, m2) == 1
                            assert gcd(a3 * y * z, m3) == 1 and m2 % m3 == 0
                            assert (a1 * x * (q // m1) + a2 * y * (q // m2)
                                    + a3 * y * z * (q // m3)) == b*w + c*u*(1+2*v)
                            assert d2 * lcm(m2, m3) <= q
                            # In the linear case the second denominator starts at q,
                            # and the third one at q / gcd(c, q).
                            du, dv = gcd(u, q), gcd(v, q2)
                            mu, mv = q // du, q2 // dv
                            assert gcd(u // du, mu) == gcd(a2 * (v // dv), mv) == 1
                            assert (a1 * x * (q // m1) + (u // du) * (q // mu)
                                    + a2 * (v // dv) * (q // mv)) == b*w + u + c*v
                            assert q % lcm(mu, mv) == 0
                            cases += 2
    print(f"Checked {cases:,} rational phase reductions, including nonunits")


def unit_averages():
    # A histogram equality checks every additive frequency simultaneously.
    for q in range(1, 121):
        units = [u for u in range(q) if gcd(q, u) == 1]
        for c in (1, 2):
            left = Counter(c*u*(1+2*v) % q for u in units for v in units)
            right = Counter((c*u+2*c*v) % q for u in units for v in units)
            assert left == right

    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        units = range(1, p)
        for b in (1, 3, 15, 77):
            for c in (1, 2):
                counts = Counter((b*w+c*u*(1+2*v)) % p
                                 for w in units for u in units for v in units)
                for n in range(p):
                    density = Fraction(p*counts[n], (p-1)**3)
                    ramanujan = p-1 if n == 0 else -1
                    if p == 2:
                        expected = 2 * (n == (1+c) % 2)
                    elif b % p:
                        expected = 1 - Fraction(ramanujan, (p-1)**3)
                    else:
                        expected = 1 + Fraction(ramanujan, (p-1)**2)
                    assert density == expected
    print("Checked unit averages through modulus 120 and Euler factors through 23")


def matching():
    rng = Random(6142026)
    count = 0
    for d in [*range(1, 257), 512, 1024, 4096, 16384, 65536]:
        for u in [1, (1 << d) - 1, rng.getrandbits(d) | 1]:
            for second in (False, True):
                z, e = match(u, d, second, rng)
                assert (u - z) % (1 << d) == 0
                assert e <= (logstar(d) + 3 if second else (d - 1).bit_length())
                count += 1
    print(f"Checked {count:,} residue products through 65,536 bits.")


def counting_heights():
    # The largest admissible smaller cost maximizes the required tower height.
    cases = 0
    for d, r in product((1, 2), (1, 2, 5, 23, 100)):
        j = 128 + 2*r
        for h in (j, j+1, 2*j, 4*j, 4*j+1, 8*j):
            for w in range(d*(h-1)+1, d*h+1):
                k = h-r-1
                for u in range(1, w-1):
                    v = min(u, w-u-1)
                    a, b = (u+d-1)//d, (v+d-1)//d
                    assert b <= a < h and a+b <= h
                    if a < j-r:
                        assert b <= a <= k
                    elif a < j:
                        t = r-(j-a)
                        jt = 128+2*t
                        assert 0 <= t < r and jt <= a
                        assert a-t == j-r and b+jt-t-1 <= k
                    else:
                        assert h > j and k-b >= j-r-1
                        assert (w-u)*w >= 2*u  # exponent reserved for the smaller list
                        assert h <= 4*j or 4*(h-j-b) >= h
                    cases += 1
    print(f"Checked {cases:,} boundary splits for the counting estimates.")


def check():
    margins()
    sieve_bounds()
    allocations()
    local_shifts()
    matching()
    check_lengths()
    phase_split()
    local_factors()
    unit_averages()
    counting_heights()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    check()
