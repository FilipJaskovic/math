"""Exact convolution, grouping and local density tests for Sections 4 and 5."""

from fractions import Fraction as F
from itertools import product
from math import comb, gcd, isqrt, prod

from check_seeds import check


def heath_brown(limit):
    """Exponentiate formal log identities, so only integer products are needed."""
    cut = isqrt(limit)
    mu = [1]*(cut+1)
    prime_power = [1]*(limit+1)
    prime = [True]*(limit+1)
    for p in range(2, limit+1):
        if not prime[p]:
            continue
        for n in range(2*p, limit+1, p):
            prime[n] = False
        for n in range(p, cut+1, p):
            mu[n] *= -1
        for n in range(p*p, cut+1, p*p):
            mu[n] = 0
        value = p
        while value <= limit:
            prime_power[value] = p
            value *= p

    # Coefficients of 2 mu_0 - mu_0 * mu_0 * 1 in the convolution with log.
    coeff = [0]*(limit+1)
    for d in range(1, cut+1):
        coeff[d] += 2*mu[d]
        for e in range(1, cut+1):
            for n in range(d*e, limit+1, d*e):
                coeff[n] -= mu[d]*mu[e]
    numerator = [1]*(limit+1)
    denominator = [1]*(limit+1)
    for d in range(1, limit+1):
        target = numerator if coeff[d] > 0 else denominator
        for r in range(1, limit//d+1):
            target[d*r] *= r**abs(coeff[d])
    for n in range(1, limit+1):
        check(numerator[n] == prime_power[n]*denominator[n], "two-term identity")


def splits(total, count):
    if count == 1:
        yield (total,)
        return
    for part in range(total+1):
        for rest in splits(total-part, count-1):
            yield (part,)+rest


def groups():
    # Model dyadic scale x=2. Include boxes with shorter and longer
    # products than the central scale. This is a test of the split only.
    counts = [0, 0, 0]
    for h in (1, 2):
        m = 4*2**h
        # The first factor of weight one has been replaced by an integral.
        weights = [1]+[2**a for a in reversed(range(h)) for _ in range(4)]+[1]*12
        sums = {0}
        for d in weights:
            sums |= {s+d for s in sums}
        check(sums == set(range(m+10)), "attainable sums")
        T = 2**(2*m+6)
        Z = 2**(3*m+6)
        for exponent in range(3*m+3, 3*m+8):
            for size in (2, 4):
                for values in splits(exponent, size):
                    lengths = [2**a for a in values]
                    full = prod(lengths)
                    if max(lengths) > T:
                        check(max(lengths)**2 > 2*Z, "long factor cannot be truncated")
                        counts[0] += 1
                        continue
                    first = next((y for y in lengths if full <= y*T), None)
                    if first is None:
                        counts[1] += 1
                        first = 1
                        for y in lengths:
                            first *= y
                            if full <= first*T:
                                break
                    else:
                        counts[2] += 1
                    second = full//first
                    check(first*second == full and max(first, second) <= T, "initial groups")
                    needed = (T//first).bit_length()-1
                    check(needed in sums and first*2**needed == T, "first group")
                    check(second*2**(sum(weights)-needed) >= T, "second group")
    check(all(counts), "long, prefix and single-factor cases all exercised")
    return sum(counts)


def series():
    # Compare complete residue counts for prime powers to the local bound,
    # including the difference formula for the Ramanujan sums.
    for p in (2, 3, 5):
        for k in (2, 3, 4):
            prev = F(1)
            for e in range(1, 4 if p <= 3 else 3):
                q = p**e
                pi = F(sum(prod(t) % q == 0 for t in product(range(q), repeat=k-1)), q**(k-1))
                check(pi <= prev and pi <= F(comb(k-2+e, e), q), "local majorant")
                if e == 1:
                    check(pi == 1-F(p-1, p)**(k-1), "first prime term")
                prev = pi
                for m in (1, p, q, 2*q):
                    # Sum primitive roots as the full sum minus the p-multiples.
                    residues = [m*a % q for a in range(q) if gcd(a, q) == 1]
                    value = residues.count(0)-residues.count(q//p)
                    check(value == q*(m % q == 0)-(q//p)*(m % (q//p) == 0),
                          "Ramanujan sum")
    # Local factor monotonicity and multiplicativity of the divisibility density.
    for k in (2, 3, 4):
        def density(q):
            return F(sum(prod(t) % q == 0 for t in product(range(q), repeat=k-1)), q**(k-1))
        check(density(12) == density(3)*density(4), "local product")


def main():
    series()
    for limit in (63, 64, 4095, 4096):
        heath_brown(limit)
    print(f"Two-term convolution through 4,096 and {groups():,} product splits passed")


if __name__ == "__main__":
    main()
