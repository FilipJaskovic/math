"""Orthogonal designs and rank certificates for the changes of order."""

if not __debug__:
    raise SystemExit("Use Python without -O.")

WORDS = ("0", "012", "00126", "0010234", "000115124")
TABLE = ((1, 2, 3, 4), (-2, 1, -4, 3), (-3, 4, 1, -2), (-4, -3, 2, 1))


def gs(T):
    """Signed variable indices for the Goethals-Seidel array."""
    a = len(T)
    L = [tuple((1 if j < 4 else -1) * x for x in TABLE[j % 4]) for j in T]

    def get(row, col):
        i, h = divmod(row, a)
        j, k = divmod(col, a)
        f = TABLE[i][j]
        loc = k - h if i == j else (-k - h if min(i, j) == 0 else k + h)
        return L[loc % a][abs(f) - 1] * (1 if f > 0 else -1)

    return [[get(i, j) for j in range(4 * a)] for i in range(4 * a)]


def designs(word, p=7):
    T = list(map(int, word))
    G = gs(T)
    a = len(T)
    for k in range(1, a):
        assert (
            sum(
                (1 if x == y else -1)
                for x, y in zip(T, T[k:] + T[:k])
                if x % 4 == y % 4
            )
            == 0
        )
    for i, r in enumerate(G):
        for j, s in enumerate(G[: i + 1]):
            coeff = {}
            for x, y in zip(r, s):
                term = tuple(sorted((abs(x), abs(y))))
                coeff[term] = coeff.get(term, 0) + (1 if x * y > 0 else -1)
            assert {k: v for k, v in coeff.items() if v} == (
                {(k, k): a for k in range(1, 5)} if i == j else {}
            )
    N = 4 * p * a
    X = []
    Y = []
    assert p in (5, 7)
    if p == 5:
        Q = (0, 1, 1, -1, -1)
        B = [(1, -1, 1, 1, -1)] + [(1, -1, -1, -1, -1)] * 2
    else:
        Q = (0, 1, 1, 1, -1, -1, -1)
        B = [(1, -1, 1, -1, -1, 1, -1),
             (1, -1, -1, 1, 1, -1, -1),
             (1, -1, -1, -1, -1, -1, -1)]
    for i in range(N):
        g, b = divmod(i, p)
        x = []
        y = []
        for j in range(N):
            h, k = divmod(j, p)
            f = G[g][h]
            s = 1 if f > 0 else -1
            x.append(s * int(b == k and abs(f) == 1))
            y.append(s * (Q[(k-b) % p] if abs(f) == 1 else B[abs(f)-2][(b+k) % p]))
        X.append(x)
        Y.append(y)
    return X, Y


def dot(x, y):
    return sum(u * v for u, v in zip(x, y))


def pivots(matrix, p):
    R = [list(row) for row in matrix]
    cols = []
    for j in range(len(R[0])):
        k = len(cols)
        i = next((i for i in range(k, len(R)) if R[i][j] % p), None)
        if i is None:
            continue
        R[i], R[k] = R[k], R[i]
        t = pow(R[k][j], -1, p)
        R[k] = [x * t % p for x in R[k]]
        for i in range(k + 1, len(R)):
            f = R[i][j] % p
            if f:
                R[i] = [(x - f * y) % p for x, y in zip(R[i], R[k])]
        cols.append(j)
    return cols


def gram(X, Y, u, q=27):
    n = (q + 1) * u
    assert len(X) == len(Y) == n
    for i in range(n):
        assert len(X[i]) == len(Y[i]) == n
        assert all(abs(x) + abs(y) == 1 for x, y in zip(X[i], Y[i]))
        for j in range(i + 1):
            assert dot(X[i], X[j]) == u * (i == j)
            assert dot(Y[i], Y[j]) == u * q * (i == j)
            assert dot(X[i], Y[j]) + dot(X[j], Y[i]) == 0


def nineteen():
    q = 19
    squares = {i * i % q for i in range(1, q)}
    Q = [
        [0 if i == j else (1 if (i - j) % q in squares else -1) for j in range(q)]
        for i in range(q)
    ]
    Y = [[0] + [1] * q] + [[-1] + row for row in Q]
    X = [[int(i == j) for j in range(20)] for i in range(20)]
    gram(X, Y, 1, q)
    assert len(pivots(Y, q)) == 10
    assert len(pivots(Q + [[1] * q], q)) == 10
    # Subtract the first column to project the row space modulo constants.
    assert len(pivots([[v - row[0] for v in row[1:]] for row in Q], q)) == 9
    return X, Y, Q


if __name__ == "__main__":
    for w in WORDS:
        X, Y = designs(w)
        gram(X, Y, len(w))
        gram(*designs(w, 5), len(w), 19)
    print("Both local widths pass at all five listed multipliers.")
    u, v = [1], [1]
    for k in range(1, 7):
        u, v = u + v, u + [-x for x in v]
        T = [int(x != y) + 4*(x < 0) for x, y in zip(u, v)] + [2]
        assert all(sum(x*y for x, y in zip(u, u[j:])) +
                   sum(x*y for x, y in zip(v, v[j:])) == 0 for j in range(1, len(u)))
        for j in range(1, len(T)):
            assert sum(1 if x == y else -1 for x, y in zip(T, T[j:] + T[:j])
                       if x % 4 == y % 4) == 0
        h = 2*len(T)
        minor = [[int(abs(z) == 1) for z in r[h:]] for r in gs(T)[:h]]
        assert all(sum(r) == 1 for r in minor) and all(sum(c) == 1 for c in zip(*minor))
    print("Complementary words and permutation minors for a = 2^k+1, 1 <= k <= 6.")
    nineteen()
    print("Order 20. Outer rank 10 and projected core rank 9 modulo 19.")
