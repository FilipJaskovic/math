"""Read the printed 16-square seed. Verify the encoder and the skew Gram exactly."""

from collections import Counter
from functools import cache
from itertools import product
from math import prod
from pathlib import Path

from check_packets import BASE, insert, multiply, repeat, verify_packet
from check_seeds import check, dot, walsh


def seed():
    path = Path(__file__).resolve().parents[1] / "build" / "sections" / "cyclic.tex"
    raw = path.read_text(encoding="utf-8").split(r"\begin{verbatim}")[1].split(r"\end{verbatim}")[0]
    lines = [row.split() for row in raw.strip().splitlines()]
    check(lines[0] == ["K", "C", "R", "M"] and len(lines) == 17, "four seed matrices")
    table = {"+": 1, "-": -1, "0": 0}
    entries = [tuple(tuple(table[ch] for ch in row) for row in block)
               for block in zip(*lines[1:], strict=True)]
    check(all(len(row) == 16 for block in entries for row in block), "seed dimension")
    return entries


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def scale(a, k):
    return tuple(tuple(k*x for x in row) for row in a)


def add(a, b, sign=1):
    return tuple(tuple(x+sign*y for x, y in zip(ra, rb, strict=True))
                 for ra, rb in zip(a, b, strict=True))


def divide(a, k):
    check(all(x % k == 0 for row in a for x in row), "exact tensor scaling")
    return tuple(tuple(x//k for x in row) for row in a)


@cache
def tr(a):
    return tuple(zip(*a, strict=True))


@cache
def mul(a, b):
    return tuple(tuple(dot(row, col) for col in tr(b)) for row in a)


@cache
def inner(a, b):
    return sum(dot(x, y) for x, y in zip(a, b, strict=True))


K, C, R, M = seed()
I = identity(16)
ZERO = scale(I, 0)
P, Q = divide(add(R, M), 2), divide(add(R, M, -1), 2)
X, J = divide(add(C, tr(C)), 2), divide(add(C, tr(C), -1), 2)

# R^{tensor 3} D_{ab}/sqrt(2) as three integer matrices per mask.
MASKS = {(0, 0): (P, X, R), (0, 1): (C, J, X),
         (1, 0): (scale(tr(C), -1), J, J), (1, 1): (Q, X, scale(M, -1))}


def encoder():
    check(all(abs(K[i][j]) == (i != j) for i, j in product(range(16), repeat=2)), "skew signs")
    check(all(abs(x) == 1 for m in (C, R, M) for row in m for x in row), "full signs")
    check(tr(K) == scale(K, -1) and mul(K, K) == scale(I, -15), "K")
    for a in (R, M):
        check(a == tr(a) and mul(a, a) == scale(I, 16), "symmetric involution")
    for a, b in ((K, R), (K, M), (K, C), (M, C)):
        check(add(mul(a, b), mul(b, a)) == ZERO, "anticommutation")
    for a in (C, M):
        check(mul(R, a) == mul(a, R), "commutation")
    check(mul(C, C) == ZERO, "C^2")
    check(add(mul(C, tr(C)), mul(tr(C), C)) == scale(I, 32), "C with transpose")
    check(add(mul(tr(C), C), mul(C, tr(C)), -1) == scale(mul(R, M), -2), "commutator")

    # x, j and e in the paper multiplied by 8 sqrt(2). Z, p and q multiplied by 16,32,32.
    x, j, e = mul(R, X), mul(R, J), divide(mul(R, C), 2)
    z = scale(mul(R, M), -1)
    p, q = add(scale(I, 16), z, -1), add(scale(I, 16), z)
    check(add(x, j) == scale(e, 2), "e=(x+j)/2")
    check(x == tr(x) and j == scale(tr(j), -1), "x and j adjoints")
    check(mul(x, x) == scale(I, 128) and mul(j, j) == scale(I, -128), "x and j squares")
    check(mul(x, j) == scale(z, 8) and mul(j, x) == scale(z, -8), "xj=-jx")
    check(mul(e, e) == ZERO and mul(e, tr(e)) == scale(p, 4)
          and mul(tr(e), e) == scale(q, 4), "matrix units")
    check(mul(mul(x, tr(j)), x) == scale(j, 128) and mul(z, x) == scale(j, -16),
          "factorization on the free two slots")
    for a in (x, j, e, p, q, z):
        check(all(mul(a, b) == mul(b, a) for b in (K, R)), "encoding commutant")
    check(mul(R, p) == scale(P, 32) and mul(R, q) == scale(Q, 32), "diagonal masks")
    check(mul(R, e) == scale(C, 8) and mul(R, tr(e)) == scale(tr(C), 8), "off-diagonal masks")
    check(mul(R, z) == scale(M, -16), "third tensor factor")

    # Compress equal entry patterns, retaining exact multiplicities for all 16^6 positions.
    counts = [Counter(tuple(f[t][i][j] for f in MASKS.values())
                      for i, j in product(range(16), repeat=2)) for t in range(3)]
    totals = [0]*4
    for a, b, c in product(*counts):
        values = [i*j*k for i, j, k in zip(a, b, c)]
        check(sum(abs(x) for x in values) == 1, "unique signed mask")
        totals[next(i for i, x in enumerate(values) if x)] += counts[0][a]*counts[1][b]*counts[2][c]
    check(totals == [16**6//4]*4, "all four masks cover a quarter each")
    print(f"  Seed and {sum(totals):,} tensor positions checked from the TeX table")


def signs(packet):
    width = len(packet[0])
    rows = range(width)
    out = []
    for coefficient in packet:
        block = []
        for i in rows:
            vals = []
            for j in rows:
                vals.append(sum(entry*walsh(source//2, j//2)
                                for source, entry in coefficient[i].items() if source % 2 == j % 2))
            block.append(tuple(vals))
        out.append(tuple(block))
    check(all(abs(x) == 1 for m in out for row in m for x in row), "dense signs")
    for k in range(len(out)):
        for side in (False, True):
            total = scale(identity(width), 0)
            for x, y in zip(out[k:], out):
                total = add(total, mul(tr(x), y) if side else mul(x, tr(y)))
            check(total == scale(identity(width), width*len(out)*(k == 0)), "both Laurent Grams")
    return out


def series_norm(terms):
    # Squared Frobenius norm computed on tensor factors.
    active = [(term, val) for term, val in terms.items() if val and ZERO not in term]
    return sum(x*y*prod(inner(a, b) for a, b in zip(left, right, strict=True))
               for left, x in active for right, y in active)


def skew_gram(blocks):
    """Check every Laurent coefficient of L^2+(G*nu-1)I by direct expansion."""
    nu = 2*len(blocks)+1
    width = len(blocks[0])
    bits = width.bit_length()-1
    degree = 3*bits+1
    terms = {0: [((I,)*i + (K,) + (R,)*(degree-i-1), 1) for i in range(degree)]}
    masks = {(i, j): sum((MASKS[(i >> k) & 1, (j >> k) & 1]
                          for k in reversed(range(bits))), ())
             for i, j in product(range(width), repeat=2)}
    for t, u in enumerate(blocks, 1):
        terms[t] = [(f+(C,), u[i][j]) for (i, j), f in masks.items()]
        terms[-t] = [(tuple(tr(a) for a in f), -z) for f, z in terms[t]]
    square = {t: Counter() for t in range(1-nu, nu)}
    for t, left in terms.items():
        for u, right in terms.items():
            for (A, x), (B, y) in product(left, right):
                square[t+u][tuple(mul(a, b) for a, b in zip(A, B))] += x*y
    square[0][(I,)*degree] += 16**degree*nu-1
    check(all(series_norm(terms) == 0 for terms in square.values()), "exact skew Laurent norm")
    print(f"  All skew Gram coefficients for implicit order {16**degree*nu:,}")


def small_skew():
    # The same K+z C-z^{-1} C^T identity with a single scalar coefficient.
    def entry(a, b):
        i, s = divmod(a, 3)
        j, t = divmod(b, 3)
        return (K[i][j], C[i][j], -C[j][i])[(s-t) % 3]

    mat = tuple(tuple(entry(i, j) for j in range(48)) for i in range(48))
    check(tr(mat) == scale(mat, -1) and mul(mat, tr(mat)) == scale(identity(48), 47),
          "order 48 cyclic example")
    return mat


def main():
    encoder()
    pair = multiply(BASE, BASE)
    for packet in (BASE, pair, multiply(pair, BASE), repeat(BASE), insert(BASE, BASE), insert(pair, pair)):
        verify_packet(packet)
        blocks = signs(packet)
        if len(blocks[0]) <= 4:
            skew_gram(blocks)
    small_skew()
    print("Cyclic skew encoder passed")


if __name__ == "__main__":
    main()
