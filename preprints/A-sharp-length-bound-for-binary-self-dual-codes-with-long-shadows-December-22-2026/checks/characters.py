#!/usr/bin/env python3
"""Character sums, signed elimination and the support inequality in Lemma 3.1."""

from random import Random


def span(basis):
    words = [0]
    for row in basis:
        words += [x ^ row for x in words]
    assert len(set(words)) == len(words)
    return words


def independent_basis(points):
    reduced = {}
    basis = []
    for x in points:
        y = x
        while y:
            b = y.bit_length()
            if b not in reduced:
                reduced[b] = y
                basis.append(x)
                break
            y ^= reduced[b]
    return basis


def excess(coeffs, r=None):
    if r is None:
        r = max(coeffs, default=0).bit_length()
    # All signed sums at once, by the Walsh transform.
    a = [coeffs.get(x, 0) for x in range(1 << r)]
    for j in range(r):
        k = 1 << j
        for i in range(0, 1 << r, 2 * k):
            for x in range(i, i + k):
                a[x], a[x + k] = a[x] + a[x + k], a[x] - a[x + k]
    return -min(a)


def restrict(coeffs):
    # Check the commutation/rank-drop argument directly on weighted systems.
    if not coeffs:
        return []
    r = len(independent_basis(coeffs))

    def difference(v):
        sign = 1 if coeffs[v] > 0 else -1
        domain = set(coeffs) | {x ^ v for x in coeffs}
        return {
            x: d
            for x in domain
            if (d := coeffs.get(x, 0) - sign * coeffs.get(x ^ v, 0))
        }

    diffs = {v: difference(v) for v in coeffs}
    dims = {v: len(independent_basis(diffs[v])) for v in coeffs}
    v = max(dims, key=dims.get)
    d = 1 + r - dims[v]
    H = set(span(independent_basis(diffs[v])))
    outside = set(coeffs) - H
    assert len(outside) >= (1 << d) - 2
    for w in outside:
        assert dims[w] == dims[v]
        K = set(span(independent_basis(diffs[w])))
        assert v not in K and H | {x ^ w for x in H} == K | {x ^ v for x in K}
    mask = v & -v
    child = {x: c for x, c in diffs[v].items() if x and not x & mask}
    assert len(independent_basis(child)) == r - d
    assert len(child) + (1 << d) - 1 <= len(coeffs)
    # The restricted Walsh polynomial is evaluated on characters of a complement.
    assert excess(child) + abs(coeffs[v]) <= excess(coeffs)
    return [d] + restrict(child)


def balanced_minimum(r, t):
    # Minimum size of a union of t independent punctured spaces of total rank r.
    q, b = divmod(r, t)
    return (t + b) * (1 << q) - t


def gram_rank(coeffs, r):
    # Over F2 the columns of M are the sums of the columns having a one in
    # a given coordinate, with the original integer multiplicities.
    columns = [0] * r
    for u, a in coeffs.items():
        if a % 2:
            for j in range(r):
                if u >> j & 1:
                    columns[j] ^= u
    return len(independent_basis(columns))


def block_sizes(coeffs, r):
    """Recognize character-signed punctured summands in a normalized basis."""
    if any(v != 1 for v in coeffs.values()):
        return []
    parts = [1 << i for i in range(r)]
    for x in coeffs:
        part = sum(u for u in parts if x & u)
        parts = [u for u in parts if not x & u] + [part]
    sizes = [u.bit_count() for u in parts]
    return sizes if sum(2**d-1 for d in sizes) == len(coeffs) else []


def full_equality(coeffs, r, e, sizes):
    if e >= r:
        return len(coeffs) == r
    if r >= 2*e:
        return len(sizes) == e and max(sizes) - min(sizes) <= 1
    # Satisfy the basis equations. Every extra prescription must fail,
    # and distinct fundamental circuits may not share a basis point.
    used = 0
    for x, sign in coeffs.items():
        if x.bit_count() > 1:
            if x & used or sign != (-1) ** x.bit_count():
                return False
            used |= x
    return len(coeffs) == 2*r-e


def all_small():
    # Up to a change of basis and a character twist every spanning signed
    # support has the coordinate vectors with coefficient +1.
    total = 0
    for r in range(1, 5):
        support = {1 << i: 1 for i in range(r)}
        other = [x for x in range(1, 1 << r) if x not in support]

        def visit(i):
            if i == len(other):
                e = excess(support, r)
                excess_cost = len(support) - balanced_minimum(r, e)
                g = gram_rank(support, r)
                gram_cost = len(support) + 17*e - 8*r - 2*g
                m, odd = divmod(g, 2)
                sizes = block_sizes(support, r)
                assert m + odd <= e and len(support) + 2*e + m >= 3*r
                assert not excess_cost or r < 2*e or excess_cost >= 2**(r//e-1)
                for s in (3, 4, 5):
                    a = 1 << s
                    rhs = a*r + ((s-3)*a+4)*m + ((s-2)*a+2)*odd
                    cost = len(support) + ((s-1)*a+1)*e - rhs
                    assert cost >= 0
                    exact = (len(sizes) == e and sizes.count(1) == odd
                             and sizes.count(2) == m and set(sizes) <= {1, 2, s, s+1})
                    assert (cost == 0) == exact
                assert e > 0 and min(excess_cost, gram_cost) >= 0
                assert (excess_cost == 0) == full_equality(support, r, e, sizes)
                assert (gram_cost == 0) == (bool(sizes) and min(sizes) >= 2)
                return 1
            x = other[i]
            count = visit(i + 1)
            for s in (1, -1):
                support[x] = s
                count += visit(i + 1)
            del support[x]
            return count

        total += visit(0)
    assert total == 177232
    print("Balanced and Gram bounds including equality at slopes 8, 16, 32 through rank four", total)


def more_checks():
    rng = Random(20261216)
    for r in range(1, 10):
        for _ in range(20):
            points = rng.sample(range(1, 1 << r), min(4 * r, (1 << r) - 1))
            f = {x: rng.choice((-3, -2, -1, 1, 2, 3)) for x in points}
            ds = restrict(f)
            e, g = excess(f, r), gram_rank(f, r)
            assert len(f) + 17*e >= 8*sum(ds) + 2*g + 8*(g % 2)
            assert len(f) + 2*e + g//2 >= 3*sum(ds)
            assert sum(ds) == len(independent_basis(f))
            assert len(ds) <= excess(f, r) and sum((1 << i) - 1 for i in ds) <= len(f)
    for k in (1, 2, 3):
        a = {x << (4 * i): 1 for i in range(k) for x in range(1, 16)}
        assert excess(a, 4 * k) == k and restrict(a) == [4] * k
    print("180 signed integer systems and the first three simplex sums passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to run assertions.")
    all_small()
    more_checks()
