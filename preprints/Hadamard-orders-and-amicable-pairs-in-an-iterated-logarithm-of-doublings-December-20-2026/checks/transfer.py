"""Exact seed, support and Gram checks for the block transfer. Python 3.10+."""

import re
from itertools import combinations, product
from pathlib import Path

TABLES = Path(__file__).resolve().parents[1] / "build" / "sections"


def read_table(file, labels):
    header, *rows = (TABLES / file).read_text(encoding="ascii").splitlines()
    assert header.split() == list(labels)
    assert len(rows) == 16 and all(len(row.split()) == len(labels) for row in rows)
    values = {"+": 1, "-": -1, "0": 0}
    columns = zip(*(row.split() for row in rows), strict=True)
    data = [[[values[c] for c in row] for row in column] for column in columns]
    assert all(len(row) == 16 for a in data for row in a)
    return data


def transpose(a):
    return [list(row) for row in zip(*a, strict=True)]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def add(a, b):
    return [[x + y for x, y in zip(r, s, strict=True)]
            for r, s in zip(a, b, strict=True)]


def mul(a, b):
    cols = transpose(b)
    return [[sum(x * y for x, y in zip(row, col, strict=True))
             for col in cols] for row in a]


def tensor(a, b):
    return [[x * y for x in r for y in s] for r in a for s in b]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def support(a):
    return [[abs(x) for x in r] for r in a]


def seed():
    k, c, r, m = read_table("seed.txt", "KCRM")
    unit, ones = eye(16), [[1]*16 for _ in range(16)]
    zero = scale(0, unit)
    assert add(unit, support(k)) == ones and transpose(k) == scale(-1, k)
    assert mul(k, k) == scale(-15, unit)
    assert support(r) == support(m) == support(c) == ones
    for u in (r, m):
        assert u == transpose(u) and mul(u, u) == scale(16, unit)
    ct = transpose(c)
    assert mul(c, c) == zero
    assert add(mul(c, ct), mul(ct, c)) == scale(32, unit)
    for u, v in [(k, r), (k, m), (k, c), (m, c)]:
        assert mul(u, v) == scale(-1, mul(v, u))
    for u in (c, m):
        assert mul(r, u) == mul(u, r)
    p, q = ([[z//2 for z in row] for row in add(r, scale(s, m))] for s in (1, -1))
    assert add(support(p), support(q)) == ones
    assert scale(2, mul(p, p)) == mul(c, ct)
    assert scale(2, mul(q, q)) == mul(ct, c)
    assert mul(p, q) == mul(p, ct) == mul(ct, q) == zero
    assert mul(p, c) == mul(c, q) and mul(q, c) == mul(c, p) == zero
    return k, c, r, m, p, q


def quotient(a, d):
    assert all(x % d == 0 for row in a for x in row)
    return [[x // d for x in row] for row in a]


def entrywise(a, b):
    return [[x*y for x, y in zip(ra, rb, strict=True)] for ra, rb in zip(a, b, strict=True)]


def read_bit():
    rows = (TABLES / "bit.txt").read_text(encoding="ascii").splitlines()
    assert len(rows) == 8
    v = [None] * 16
    for i, row in enumerate(rows):
        j, a, l, b = row.split()
        assert int(j) == i and int(l) == i+8 and len(a) == len(b) == 16
        v[i], v[i+8] = a, b
    values = {"+": 1, "-": -1, "0": 0}
    return [[values[x] for x in row] for row in v]


def frame(h, t):
    n = len(h)
    signs(h, hollow=True)
    signs(t)
    assert transpose(h) == scale(-1, h) and transpose(t) == t
    assert mul(h, h) == scale(1-n, eye(n)) and mul(t, t) == scale(n, eye(n))
    assert mul(h, t) == scale(-1, mul(t, h))


def one_bit(k, c, r, m):
    w, j, b = [[1, 1], [1, -1]], [[0, 1], [-1, 0]], [[-1, 1], [1, 1]]
    v = read_bit()
    index = list(product(range(16), range(2)))
    a = [[v[i][l] * (-1)**((i//8)*y + (i//8+l//8)*x) for l, y in index] for i, x in index]
    hl, tl = add(tensor(k, eye(2)), tensor(m, j)), tensor(m, w)
    frame(hl, tl)
    identity = eye(32)
    assert mul(a, transpose(a)) == scale(16, identity)
    hr = quotient(mul(mul(transpose(a), hl), a), -16)
    tr = quotient(mul(mul(transpose(a), tl), a), 16)
    frame(hr, tr)
    z = quotient(tensor(mul(r, m), eye(2)), 8)
    x = quotient(tensor(mul(r, add(c, transpose(c))), b), 16)
    # z and x are twice L_0 and X respectively.
    for u in (z, x):
        assert u == transpose(u) and mul(u, u) == scale(4, identity)
        assert all(mul(u, g) == mul(g, u) for g in (hl, tl))
    assert mul(z, x) == scale(-1, mul(x, z))
    za, xa = quotient(mul(z, a), 2), quotient(mul(x, a), 2)
    zxa = quotient(mul(z, xa), 2)
    assert support(a) == support(za) and support(xa) == support(zxa)
    assert add(support(a), support(xa)) == [[1]*32 for _ in range(32)]
    for u in (entrywise(a, za), entrywise(xa, zxa)):
        assert u == transpose(u)
    d = [[quotient(add(a, za), 2), quotient(add(xa, zxa), 2)],
         [quotient(add(xa, scale(-1, zxa)), 2), quotient(add(a, scale(-1, za)), 2)]]
    for i, l in product(range(32), repeat=2):
        assert sum(abs(u[i][l]) for row in d for u in row) == 1
    for row in d:
        for u in row:
            assert support(u) == support(transpose(u))
            assert mul(hl, u) == scale(-1, mul(u, hr)) and mul(tl, u) == mul(u, tr)
    for i, j, l, t in product(range(2), repeat=4):
        gram = mul(d[i][j], transpose(d[l][t]))
        assert gram == (mul(d[i][0], transpose(d[l][0])) if j == t else scale(0, identity))
    assert add(*(mul(u[0], transpose(u[0])) for u in d)) == scale(16, identity)
    print("Both frames and all 16 order-32 selector products passed.")
    return hl, tl, hr, tr, d


def signs(a, hollow=False):
    assert all(len(row) == len(a) for row in a)
    assert all(abs(x) == 1-int(hollow and i == j)
               for i, row in enumerate(a) for j, x in enumerate(row))


def check_pair(l, s):
    n = len(l)
    signs(l, hollow=True)
    signs(s)
    h = add(l, eye(n))
    assert transpose(l) == scale(-1, l) and transpose(s) == s
    assert mul(h, transpose(h)) == mul(s, s) == scale(n, eye(n))
    assert mul(h, s) == mul(s, transpose(h))


def double(l, s):
    w, j = [[1, 1], [1, -1]], [[0, 1], [-1, 0]]
    return add(tensor(l, w), tensor(eye(len(l)), j)), tensor(s, w)


def check_binary(h):
    words = []
    for j in range(h.bit_length()):
        if not (h >> j) & 1:
            continue
        u = w = [1]
        for _ in range(j-1):
            u, w = u+w, u+[-x for x in w]
        words.extend((u, w) if j else (u,))
    assert len(words) == 2*h.bit_count() - h%2
    assert sum(map(len, words)) == h
    for shift in range(1, h):
        assert sum(x*y for word in words for x, y in zip(word, word[shift:])) == 0


def compare_masks(seed_data, bit_data):
    """Match all seed entries and all expanded matrices to the Lean data."""
    lean = TABLES.parents[3] / "lean" / "FJ" / "Combinatorics" / "HadamardOrders"
    for module, matrices in (("Seed", seed_data), ("Bit", bit_data)):
        source = (lean / (module + ".lean")).read_text(encoding="utf-8")
        vectors = [list(map(int, row.split(","))) for row in re.findall(r"#v\[([^]]+)\]", source)]
        n = len(matrices[0])
        assert all(len(v) == n for v in vectors)
        for t, matrix in enumerate(matrices):
            pos = vectors.pop(0)
            neg = vectors.pop(0) if module == "Bit" else [(1 << n)-1-row for row in pos]
            assert all(0 <= p < 1 << n and 0 <= q < 1 << n and p & q == 0
                       for p, q in zip(pos, neg, strict=True))
            for i, j in product(range(n), repeat=2):
                value = ((pos[i] >> j) & 1) - ((neg[i] >> j) & 1)
                hollow = module == "Seed" and t == 0 and i == j
                assert matrix[i][j] == (0 if hollow else value)
        assert not vectors
    print("All 9,216 seed and expanded entries agree with Lean.")


def mixed(k, c, p, q, hl, tl, hr, tr, d, cycle):
    """Check all entries and row pairs at order 1536 by bit counting."""
    reverse = transpose(cycle)
    blocks = [[cycle, reverse], [cycle, scale(-1, reverse)]]
    w = [[x for col in row for x in col[i]] for row in blocks for i in range(3)]
    assert mul(w, transpose(w)) == scale(2, eye(6))
    u = scale(0, eye(96))
    for i, j in product(range(2), repeat=2):
        u = add(u, tensor(d[i][j], blocks[i][j]))
    assert mul(u, transpose(u)) == scale(32, eye(96))
    g = add(tensor(k, eye(32)), add(tensor(p, hl), tensor(q, hr)))
    n = add(tensor(p, tl), tensor(q, scale(-1, tr)))
    rows = []
    order = 1536
    for i in range(order):
        a, b = 0, 0
        for j in range(order):
            z = c[i//96][j//96]*u[i%96][j%96]
            zt = c[j//96][i//96]*u[j%96][i%96]
            same = i % 3 == j % 3
            assert abs(z) + abs(zt) == int(not same)
            h = int(i == j) + g[i//3][j//3]*same + z - zt
            s = n[i//3][j//3]*same + z + zt
            assert abs(h) == abs(s) == 1
            if j < i:
                assert (h < 0) != bool((rows[j][0] >> i) & 1)
                assert (s < 0) == bool((rows[j][1] >> i) & 1)
            if j == i:
                assert h == 1
            a |= (h < 0) << j
            b |= (s < 0) << j
        rows.append((a, b))
    for (a, b), (x, y) in combinations(rows, 2):
        assert (a ^ x).bit_count() == (b ^ y).bit_count() == order // 2
        assert (a ^ y).bit_count() == (b ^ x).bit_count()
    print("The full order-1,536 pair passed with mixed block orientations.")


def check():
    k, c, r, m, p, q = seed()
    hl, tl, hr, tr, d = one_bit(k, c, r, m)
    compare_masks([k, c, r, m], [hl, tl, hr, tr, *d[0], *d[1]])
    cycle = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    mixed(k, c, p, q, hl, tl, hr, tr, d, cycle)
    x = tensor(c, cycle)
    y = transpose(x)
    skew = add(tensor(k, eye(3)), add(x, scale(-1, y)))
    sym = add(tensor(m, eye(3)), add(x, y))
    check_pair([[0]], [[1]])
    check_pair(skew, sym)
    check_pair(*double(skew, sym))
    print("Amicable pairs passed at orders 1, 48 and 96.")
    for h in range(256):
        check_binary(h)
    print("Binary complementary words passed for 0 <= h <= 255.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    check()
