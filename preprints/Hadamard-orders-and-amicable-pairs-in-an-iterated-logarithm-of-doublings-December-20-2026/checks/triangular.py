"""Check the recursive selector at orders 2, 32 and 512 using exact arithmetic."""

import re
from itertools import product
from math import gcd

from transfer import (
    TABLES, add, eye, frame, mul, quotient, scale, seed, signs, support, tensor, transpose,
)


def table():
    rows = (TABLES / "gauge.txt").read_text(encoding="ascii").splitlines()
    assert len(rows) == 8
    f = [None] * 16
    for i, line in enumerate(rows):
        j, a, l, b = line.split()
        assert int(j) == i and int(l) == i+8 and len(a) == len(b) == 16
        f[i], f[i+8] = (["N-.+P".index(v) - 2 for v in row] for row in (a, b))
    g = f.copy()
    for i, j in enumerate((10, 13, 15, 8, 9, 14, 12, 11)):
        g[i], g[j] = g[j], g[i]
    return f, g


def compare_lean(matrices):
    source = (TABLES.parents[3] / "lean" / "FJ" / "Combinatorics" / "HadamardOrders" / "Outer.lean").read_text(encoding="utf-8")
    entries = re.findall(r"def (\w+) := packed\s+#v\[([^]]+)\]", source)
    assert len(entries) == len(matrices) == 20
    assert {name for name, _ in entries} == set(matrices)
    for name, data in entries:
        rows = list(map(int, data.split(",")))
        assert len(rows) == 16 and all(0 <= n < 8**16 for n in rows)
        assert [[((n >> (3*j)) % 8) - 2 for j in range(16)] for n in rows] == matrices[name]
    print("All 5,120 entries of the twenty order-16 tables agree with Lean.")


def turn(a, f, g, q):
    # U = F/sqrt(q), V = G/sqrt(q).  Handles q=2 and q=8.
    b = quotient(mul(mul(f, a), transpose(g)), q)
    d = {2: 2, 8: 4}[q]
    c = quotient(mul(f, a), d)
    e = quotient(mul(a, transpose(g)), d)
    assert support(a) == support(b) == add(support(c), support(e))
    assert all(abs(x) <= 1 for row in a for x in row)
    return (a, e, c, b)


def conj(f, a, scale_factor):
    return quotient(mul(mul(f, a), transpose(f)), scale_factor)


def encode(a):
    """Encode a ternary row by the masks of its nonzero and negative entries."""
    assert all(v in (-1, 0, 1) for row in a for v in row)
    return [(sum(bool(v) << j for j, v in enumerate(row)),
             sum((v < 0) << j for j, v in enumerate(row))) for row in a]


def fast(a, b):
    """Multiply pre-encoded rows by pre-encoded columns."""
    return [[(s & t).bit_count() - 2*((u ^ v) & s & t).bit_count() for t, v in b]
            for s, u in a]


def joined(k, p, q, first, second):
    h = add(tensor(k, eye(32)), add(tensor(p, first[0]), tensor(q, second[0])))
    t = add(tensor(p, first[1]), tensor(q, second[1]))
    assert transpose(h) == scale(-1, h) and transpose(t) == t
    signs(h, hollow=True)
    signs(t)
    a, b = encode(h), encode(t)
    assert fast(a, a) == scale(511, eye(512))
    assert fast(b, b) == scale(512, eye(512))
    assert fast(a, b) == fast(b, a)
    return a, b


def gram(pair, other):
    return tuple(mul(a, transpose(b)) for a, b in zip(pair, other))


def normalize(pair):
    """Canonical integer factors of a tensor, with the first factor primitive."""
    a, b = pair
    z = next((v for row in a for v in row if v), 0)
    if not z or not any(v for row in b for v in row):
        return None
    z = (1 if z > 0 else -1)*gcd(*(v for row in a for v in row))
    return quotient(a, z), scale(z, b)


def check():
    k, c, r, m, p, q = seed()
    f, g = table()
    data = {}
    for i, d in zip("₀₁", (f, g), strict=True):
        assert mul(d, transpose(d)) == scale(8, eye(16))
        for t in (r, m):
            frame(conj(d, k, 8), conj(d, t, 8))
        data["W"+i] = d
        for name, a in zip("kpr", (k, p, q), strict=True):
            data[name+i] = conj(d, a, 8)
    outside = (p, c, transpose(c), q)
    rotated = [turn(a, f, g, 8) for a in outside]
    for (i, j), group in zip(product("₀₁", repeat=2), rotated, strict=True):
        for name, a in zip(("col", "row", "diag"), group[1:], strict=True):
            data[name+i+j] = a
    compare_lean(data)
    print("Both conjugations and all four order-16 support identities passed.")

    j = [[0, 1], [-1, 0]]
    h = [[1, 1], [1, -1]]
    x = [[0, 1], [1, 0]]
    v = mul(x, h)
    inside = turn(h, h, v, 2)
    assert inside == (h, x, eye(2), mul(h, x))
    frame(j, h)
    assert mul(h, j) == scale(-1, mul(j, h))
    assert mul(h, transpose(h)) == scale(2, eye(2))
    assert mul(v, transpose(v)) == scale(2, eye(2))

    def lifted(d):
        jj, hh = conj(d, j, 2), conj(d, h, 2)
        frame(jj, hh)
        a = add(tensor(k, eye(2)), add(tensor(p, j), tensor(q, jj)))
        b = add(tensor(p, h), tensor(q, hh))
        frame(a, b)
        return a, b

    left, sym = lifted(h)
    right, rev = lifted(v)
    masks = [tensor(a, b) for a, b in zip(outside, inside, strict=True)]
    for a in masks:
        assert mul(left, a) == scale(-1, mul(a, right))
        assert mul(sym, a) == mul(a, rev)
    for i, j0, u, v0 in product(range(2), repeat=4):
        block = mul(masks[2*i+j0], transpose(masks[2*u+v0]))
        target = mul(masks[2*i], transpose(masks[2*u])) if j0 == v0 else scale(0, eye(32))
        assert block == target
    assert add(*(mul(masks[2*i], transpose(masks[2*i])) for i in range(2))) == scale(32, eye(32))
    for eps in range(2):
        assert add(support(masks[eps]), support(masks[3-eps])) == [[1]*32 for _ in range(32)]
    print("Both order-32 frames, eight intertwiners, sixteen products and both graphs passed.")

    # Compute the two 32-dimensional changes of basis as actual matrices.
    def changed(d, pair):
        w = tensor(d, eye(2))
        transformed = tuple(conj(w, a, 8) for a in pair)
        frame(*transformed)
        return joined(k, p, q, pair, transformed)

    hl, tl = changed(f, (left, sym))
    hr, tr = changed(g, (right, rev))
    print("Both order-512 frames passed.")

    factors = {}
    for i, j in product(range(2), repeat=2):
        group = turn(masks[2*i+j], tensor(f, eye(2)), tensor(g, eye(2)), 8)
        for a, b in product(range(2), repeat=2):
            inner = group[2*a+b]
            assert inner == tensor(rotated[2*i+j][2*a+b], inside[2*i+j])
            factors[i, a, j, b] = outside[2*a+b], inner

    # The encoded rows of hr are columns of -hr. This gives the required minus sign.
    supports = {}
    for key, pair in factors.items():
        a = tensor(*pair)
        rows, cols = encode(a), encode(transpose(a))
        assert fast(hl, cols) == fast(rows, hr)
        assert fast(tl, cols) == fast(rows, tr)
        supports[key] = [s for s, _ in rows]
    print("All 32 order-512 intertwining equations passed.")

    for i, s, j, t, l, w, v, r in product(range(2), repeat=8):
        result = normalize(gram(factors[i, s, j, t], factors[l, w, v, r]))
        if (j, t) == (v, r):
            assert result == normalize(gram(factors[i, s, 0, 0], factors[l, w, 0, 0]))
        else:
            assert result is None
    diagonal = scale(0, eye(512))
    for i, s in product(range(2), repeat=2):
        pair = factors[i, s, 0, 0]
        diagonal = add(diagonal, tensor(*gram(pair, pair)))
    assert diagonal == scale(512, eye(512))
    print("All 256 ordered products and the diagonal Gram sum passed.")

    for a, b, c0 in product(range(2), repeat=3):
        slots = [supports[i, s, i ^ a, s ^ (b, c0)[i]] for i, s in product(range(2), repeat=2)]
        for row in zip(*slots, strict=True):
            used = 0
            for mask in row:
                assert not (used & mask)
                used |= mask
            assert used == (1 << 512) - 1
    print("Each triangular graph selects one sign at all 262,144 positions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    check()
