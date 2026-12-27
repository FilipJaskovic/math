"""Symmetric insertion. Test the masks, the Laurent Gram and the cyclic evaluation."""

from itertools import product
from random import Random

from packets import (ONE, check_hadamard, copies, grow, insert, multiply,
                     negative_mask, pair_up, scramble, verify, width)
from transfer import add, eye, mul, scale, tensor, transpose

BITS = list(product(range(2), repeat=4))
KEYS = list(product(range(2), repeat=3))


def select(x, y):
    r, b, c, d = x
    s, _, g, k = y
    if r == 0:
        return (0, c, 1 ^ d ^ g), (-1)**(b + s + d*(1+k))
    return (1, 1 ^ k ^ c, g), (-1)**(1 + b + k*(1+d))


def constant(x, y):
    r, b, c, d = x
    s, f, g, k = y
    return (1 - 2*((c, d) == (g, k))) * (-1)**(r if r == s else b+f)


D = [[constant(x, y) for y in BITS] for x in BITS]
LABELS = [[select(x, y) for y in BITS] for x in BITS]


def masks():
    m = {key: [[s if idx == key else 0 for idx, s in row] for row in LABELS]
         for key in KEYS}
    z = scale(0, eye(16))
    total = z
    assert transpose(D) == D and mul(D, D) == scale(16, eye(16))
    for (t, i, j), a in m.items():
        assert mul(D, a) == scale(-1, mul(m[1-t, i, j], D))
        assert sum(abs(v) for row in a for v in row) == 32
        if i == j:
            total = add(total, add(mul(a, transpose(a)), mul(transpose(a), a)))
        for (u, k, l), b in m.items():
            left = mul(m[t, i, 0], transpose(m[t, k, 0])) if t == u and j == l else z
            right = mul(transpose(m[t, 0, j]), m[t, 0, l]) if t == u and i == k else z
            assert mul(a, b) == z
            assert mul(a, transpose(b)) == left
            assert mul(transpose(a), b) == right
    assert total == scale(16, eye(16))
    print("Checked the eight masks, all exchanges, 192 ordered products and the norm.")


def walsh(q):
    return [[(-1)**(x & y).bit_count() for y in range(q)] for x in range(q)]


def symmetric12():
    # A symmetric conference matrix from the nonzero squares modulo five.
    c = [[0 if x == y else 1 if 5 in (x, y) or (x-y) % 5 in (1, 4) else -1
          for y in range(6)] for x in range(6)]
    assert mul(c, c) == scale(5, eye(6))
    return add(tensor(eye(6), [[-1, 1], [1, 1]]), tensor(c, walsh(2)))


def expand(coef, s):
    q = len(s)
    blocks = {(i, j): scale(0, eye(q)) for i, j in product(range(2), repeat=2)}
    for x, y, a in coef:
        blocks[x % 2, y % 2][x//2][y//2] = a
    z = {(t, i, j): mul(s, blocks[i, j]) if t else mul(blocks[i, j], s)
         for t, i, j in KEYS}
    return [[sign*value for key, sign in row for value in z[key][x]]
            for row in LABELS for x in range(q)]


def example(packet, s):
    verify(packet, dense=False)
    h, w, q = len(packet), width(packet), len(s)
    assert w == 2*q
    assert s == transpose(s) and mul(s, s) == scale(q, eye(q))
    pos = [expand(coef, s) for coef in packet]
    poly = [transpose(x) for x in reversed(pos)] + [tensor(D, s)] + pos
    assert all(abs(v) == 1 for a in poly for row in a for v in row)
    assert all(a == transpose(b) for a, b in zip(poly, reversed(poly)))

    # The distances between row segments give the aperiodic dot products.
    n, m = 2*h+1, 8*w
    rows = [[negative_mask(row) for row in a] for a in poly]
    for lag in range(n):
        pairs = list(zip(rows[lag:], rows))
        for i, j in product(range(m), repeat=2):
            distance = sum((a[i] ^ b[j]).bit_count() for a, b in pairs)
            assert m*(n-lag)-2*distance == m*n*(lag == 0 and i == j)
    cyclic = [sum(rows[(j-i+h) % n][x] << (j*m) for j in range(n))
              for i in range(n) for x in range(m)]
    check_hadamard(cyclic)
    print(f"  All Laurent lags and all row pairs passed at symmetric order {m*n:,}.")


def check():
    masks()
    rng = Random(151)
    example(ONE, walsh(1))
    example(insert(ONE, ONE), walsh(4))
    example(grow(pair_up(ONE)), walsh(4))
    a = scramble(copies(ONE, 24), rng)
    b = scramble(copies(ONE, 24), rng)
    example(multiply(a, multiply(b, a)), symmetric12())


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    check()
