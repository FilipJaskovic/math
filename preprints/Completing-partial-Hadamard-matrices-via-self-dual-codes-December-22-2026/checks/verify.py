"""Exact verification of the 23-by-28 substitution, with a direct code test.

The digits represent entries shifted by two. Coordinate labels in the
rank-23 block are the integers 1,...,23 in little-endian binary order.
"""

from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

TABLE = """1211322112211225133222314123
1021322243302341122212321232
1121111422224213322123342022
2032313230133222232122212304
0134122211413312212231213332
2340124322102212221421222223
2242311103422122221314221213
2213331130102212321324132233
2333322131222122321231511021
4123122222313022152221122132
2221311221233134312310121342
3112131233322323420311213202
3232300432220211222222214232
1202122321331111233412421323
3120131122233221213343202133
1221112111231341340232233232
3121323112311211524121232222
1311323223224111331113203331
3211312222322403131242220321
0122332234231012221241132223
2222343411331322221112111033
2032341302022222232322322320
2332130123122312232011321334"""


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def paley():
    """Normalized matrix in F_3[t]/(t^3-t+1), in lexicographic order."""
    points = list(product(range(3), repeat=3))
    squares = {
        (
            (a * a - 2 * b * c) % 3,
            (2 * a * b + 2 * b * c - c * c) % 3,
            (b * b + 2 * a * c + c * c) % 3,
        )
        for a, b, c in points[1:]
    }
    assert len(squares) == 13
    H = [(1,) * 28]
    for x in points:
        H.append(
            (1,)
            + tuple(
                1 if tuple((a - b) % 3 for a, b in zip(x, y)) in squares else -1
                for y in points
            )
        )
    assert all(
        dot(x, y) == 28 * (i == j) for i, x in enumerate(H) for j, y in enumerate(H)
    )
    return H


def test_replacement(H, R):
    assert len(R) == 23 and all(len(r) == 28 for r in R)
    F = list(zip(*H[5:]))
    T = list(zip(*R))
    assert all(dot(u, v) == dot(x, y) for x, u in zip(F, T) for y, v in zip(F, T))
    assert all(
        dot(x, y) == 28 * (i == j)
        for i, x in enumerate(H[:5] + R)
        for j, y in enumerate(H[:5] + R)
    )
    # Work in twice the standard coordinates for the five extra generators.
    W = tuple(int(i < 8) + 2 * (i in (8, 16)) for i in range(1, 24))
    generators = [
        tuple((i >> j & 1) - 2 * (i == special) for i in range(1, 24))
        for j, special in enumerate((1, 3, 7, 16, 8))
    ]
    sums = [[0] * 23]
    for g in generators:
        sums += [[x + y for x, y in zip(row, g)] for row in sums]
    masks = {tuple(z % 2 for z in row): row for row in sums}
    assert len(masks) == 32
    # r-W must be a sum of doubled generators plus twice a kernel vector.
    for r in T:
        delta = [x - y for x, y in zip(r, W)]
        lift = masks[tuple(a % 2 for a in delta)]
        syndrome = 0
        for i, (x, y) in enumerate(zip(delta, lift), 1):
            assert (x - y) % 2 == 0
            if (x - y) // 2 % 2:
                syndrome ^= i
        assert syndrome == 0
    assert len(set(F) | {tuple(-a for a in x) for x in F}) == 56
    print("28 characteristic columns, 784 ordered Gram entries")
    return W


def systematic(H):
    A = [list(x) for x in H]
    pivots = []
    for i in range(28):
        j = len(pivots)
        u = next((k for k in range(j, 28) if A[k][i] % 7), None)
        if u is None:
            continue
        A[j], A[u] = A[u], A[j]
        inverse = pow(A[j][i], -1, 7)
        A[j] = [a * inverse % 7 for a in A[j]]
        for k in range(28):
            if k != j:
                t = A[k][i]
                A[k] = [(x - t * y) % 7 for x, y in zip(A[k], A[j])]
        pivots.append(i)
    assert len(pivots) == 14
    assert not any(a % 7 for row in A[14:] for a in row)
    return A[:14], pivots


def direct_code(H, R, W):
    D = H[:5] + R
    A, pivots = systematic(D)
    assert all(dot(x, y) % 7 == 0 for x in A for y in A)
    choices = []
    others = [i for i in range(28) if i not in pivots]
    cols = [tuple(row[i] for row in A) for i in others]
    for signs in product((-1, 1), repeat=14):
        y = [(dot(signs, c) + 3) % 7 - 3 for c in cols]
        if all(abs(a) == 1 for a in y):
            word = [0] * 28
            for i, t in zip(pivots + others, list(signs) + y):
                word[i] = t
            if sum(word) in (0, -28, 28):
                choices.append(tuple(word))
    assert set(choices) == set(H[:5]) | {tuple(-z for z in row) for row in H[:5]}
    # An explicit odd-sum word of squared length 35.
    for e in (1, -1):
        a = [dot((e, 1, 1, 1, 1) + W, c) for c in zip(*D)]
        if all(x % 4 == 0 for x in a):
            a = tuple(x // 4 for x in a)
            assert all(dot(a, row) % 7 == 0 for row in A)
            assert abs(sum(a)) == 7 and dot(a, a) == 35
            break
    else:
        raise AssertionError("no divisible lift")
    print(
        "Length 28, dimension",
        len(A),
        "counted sign lines",
        len(choices) // 2,
        "odd witness",
        dot(a, a),
    )


def recursive_step(H, R):
    # S is the skew part of a skew Hadamard matrix of order 28.
    S = [
        [x * (1 if i == 0 else -1) - int(i == j) for j, x in enumerate(row)]
        for i, row in enumerate(H)
    ]
    assert all(
        S[i][j] == -S[j][i] and dot(S[i], S[j]) == 27 * (i == j)
        for i in range(28)
        for j in range(28)
    )
    core = [s[1:] for s in S[1:]]
    assert all(not sum(r) for r in core)
    one = [[1] * 27 for _ in range(27)]
    other = [[x + int(i == j) for j, x in enumerate(row)] for i, row in enumerate(core)]
    assert all(
        dot(x, y) + 27 * dot(u, v) == 28 * 27 * (i == j) and dot(x, v) == dot(u, y)
        for i, (x, u) in enumerate(zip(one, other))
        for j, (y, v) in enumerate(zip(one, other))
    )
    assert other == [[-a for a in row[1:]] for row in H[1:]]
    # The four signed blocks of side 27 preserve cross products
    # on their last 23 positions even when independently substituted.
    blocks = [
        (one, [list(row[:1]) * 27 for row in R]),
        (other, [[-a for a in row[1:]] for row in R]),
    ]
    for X, U in blocks:
        for Y, V in blocks:
            assert all(
                dot(x, y) == dot(u, v)
                for x, u in zip(zip(*X[4:]), zip(*U))
                for y, v in zip(zip(*Y[4:]), zip(*V))
            )
    print("Order 756 recursion and all four block pairings")


if __name__ == "__main__":
    H = paley()
    R = [tuple(int(c) - 2 for c in row) for row in TABLE.splitlines()]
    W = test_replacement(H, R)
    direct_code(H, R, W)
    recursive_step(H, R)
