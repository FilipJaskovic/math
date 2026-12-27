#!/usr/bin/env python3
"""Check the exact signed support formula in Appendix E over the integers."""

from fractions import Fraction
from itertools import product


def rank(vectors):
    basis = {}
    for y in vectors:
        while y:
            i = y.bit_length()
            if i not in basis:
                basis[i] = y
                break
            y ^= basis[i]
    return len(basis)


def parameters(a, r):
    gram = [0] * r
    values = [0] * (1 << r)
    for v, c in a.items():
        assert v and c
        values[v] = c
        if c % 2:
            for j in range(r):
                if v >> j & 1:
                    gram[j] ^= v
    for i in range(r):
        for x in range(1 << r):
            if not x >> i & 1:
                y = x ^ (1 << i)
                values[x], values[y] = values[x] + values[y], values[x] - values[y]
    return -min(values), rank(gram)


def minimum(r, E, g):
    m, odd = divmod(g, 2)
    R = r - g
    e = E - m - odd
    opposite = (E - g) % 2
    if e < 0 or (not e and R) or (r < 3 and g <= 1 and opposite):
        return None
    if R >= 3 * e:
        t, b = divmod(R, e) if e else (0, 0)
        return 3 * m + odd + ((e + b) << t) - e
    if R > e:
        z, eps = divmod(R - e, 2)
        return 3*r - 2*E - m + eps + (max(0, e-z-eps-m) + 1)//2
    u, v = (4-g, 3) if opposite and g <= 1 else (opposite, opposite)
    return r + max(u, r-E, (2*r-g-E+v)//2)


def simplex(n, weight=1):
    return {i: weight for i in range(1, 1 << n)}


I, T, H = map(simplex, (1, 2, 3))
Q = {1: 1, 2: 1, 4: 1, 7: -1}
even, double = simplex(1, 2), simplex(2, 2)
deleted = {x: 1 for x in range(1, 7)}


def join(block, common):
    # The second three-space shares a point or a plane. Its character
    # changes sign at the first basis vector of the common space.
    a = dict(block)
    shift = max(block).bit_length() - common
    mask = (1 << common) - 1
    for x in H:
        y = (x & mask) | ((x & ~mask) << shift)
        a[y] = a.get(y, 0) + (-1)**(x & 1)
        if not a[y]:
            del a[y]
    return a


def large_minimum(r, E, g):
    if not r:
        return [], E
    if E <= g:
        return [T]*(g-E) + [Q]*(r-g) + [I]*(2*E+g-2*r), 0
    if (E-g) % 2:
        if g >= 2:
            block, d, b, j = T, 2, 1, 2
        else:
            block, d, b, j = (deleted if g else H), 3, 1+g, g
        tail, inc = large_minimum(r-d, E-b, g-j)
        return [block] + tail, inc
    if E >= 2*r-g:
        return [I]*g + [even]*(r-g), E-(2*r-g)
    c = (2*r-g-E)//2
    x = max(0, r-E)
    return [Q]*x + [double]*(c-x) + [I]*(g-2*x) + [even]*(E-r+x), 0


def construct(r, E, g):
    m, odd = divmod(g, 2)
    R, e = r-g, E-m-odd
    if R >= 3*e:
        return ([T]*m + [I]*odd
                + [simplex((R+i)//e) for i in range(e)])
    if R <= e:
        blocks, inc = large_minimum(r, E, g)
        assert inc >= 0 and not inc % 2
        if inc:
            blocks[0] = dict(blocks[0])
            blocks[0][1] += inc
        return blocks
    z, y = divmod(R-e, 2)
    nQ = min(m, e-y-z)
    pairs, x = divmod(e-y-z-nQ, 2)
    blocks = [H]*z + [Q]*nQ + [T]*(m-nQ) + [I]*odd + [double]*pairs
    if x and y:
        blocks.append(simplex(3, 2))
    elif x:
        blocks.remove(H)
        blocks.append(join(H, 2))
    elif y:
        block = blocks.pop()
        if block == I:
            blocks.append(deleted)
        elif block == double:
            blocks += [H, even]
        else:
            blocks.append(join(block, 1))
    return blocks


def test_constructions():
    seen = set()
    total = excluded = 0
    for r in range(1, 12):
        for E in range(1, 2*r+9):
            for g in range(r+1):
                N = minimum(r, E, g)
                if N is None:
                    excluded += 1
                    continue
                system = {}
                shift = 0
                for block in construct(r, E, g):
                    system.update({v << shift: value for v, value in block.items()})
                    shift += max(block).bit_length()
                assert shift == r == rank(system)
                assert parameters(system, r) == (E, g), (r, E, g)
                assert len(system) == N, (r, E, g)
                total += 1
                seen.add((r, E, g))
    assert len(seen) == total
    print("Explicit minimizing arrays, rank at most 11", total, "excluded triples", excluded)


def blocks_at_equality(a, r):
    # The coordinate vectors have positive coefficients. Fundamental
    # circuits merge precisely the positions of each connected component.
    masks = [1 << i for i in range(r)]
    for v in a:
        masks = [w for w in masks if not w & v] + [sum(w for w in masks if w & v)]
    kinds = []
    for mask in masks:
        part = {x: w for x, w in a.items() if x & mask}
        indices = [i for i in range(r) if mask >> i & 1]
        normal = {sum(((x >> i) & 1) << j for j, i in enumerate(indices)): w
                  for x, w in part.items()}
        for name, block in (("I", I), ("T", T), ("H", H), ("Q", Q), ("D", double)):
            if normal == block:
                kinds.append(name)
                break
        else:
            return False, False
    return (kinds.count("I") <= 1 and "D" not in kinds,
            kinds.count("I") <= 1 and "T" not in kinds)


def exhaust():
    n = eq1 = eq2 = 0
    for r in range(1, 5):
        d = 3 if r <= 3 else 1
        tail = [x for x in range(1, 1 << r) if x & (x-1)]
        for base in product(range(1, d+1), repeat=r):
            fixed = {1 << i: w for i, w in enumerate(base)}
            for values in product(range(-d, d+1), repeat=len(tail)):
                a = fixed | {x: w for x, w in zip(tail, values) if w}
                E, g = parameters(a, r)
                m, odd = divmod(g, 2)
                assert 1 <= minimum(r, E, g) <= len(a)
                h = len(a) + 2*E + m - 3*r
                b = 4*len(a) + 5*E + 7*m + 2*odd - 11*r
                assert h >= 0 and b >= 0 and b != 1
                assert (h == 0, b == 0) == blocks_at_equality(a, r)
                n += 1
                eq1 += h == 0
                eq2 += b == 0
    print("Normalized signed arrays", n, "equality on the two lines", eq1, eq2)


def rational_checks():
    # Coefficients of r, g and j in the bias argument, before subtracting 3 delta/2.
    for k, x in [(6, Fraction(3, 4)), (7, Fraction(4, 5))]:
        t = x**k
        A = (10*x-10*t)/(2-t)-3
        B = 5*t/(2-t)-Fraction(1, 2)
        C = 4-5*t/(2-t)
        if k == 6:
            assert (7463*A, 14926*B, 7463*C) == (1041, -173, 26207)
            assert A + B > 0 and C > Fraction(5, 2)
        else:
            assert 100*A > 29 and 100*B > 8
    possible = [(r, m, E) for r in (7, 8) for m in range(4) for E in range(1, 2*r, 2)
                if 5*E-3*r-m-2 == 1]
    assert possible == [(7, 1, 5)] and 15*6 > 11*8
    print("Both rational bias bounds and the remaining impossible parameters checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Remove -O to run assertions.")
    rational_checks()
    test_constructions()
    exhaust()
