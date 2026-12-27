"""Exact models of the finer restrictions and the propagation of summand errors."""

from collections import Counter
from itertools import product
from random import Random

from check_additive import verify_hadamard
from check_binary import mul, trace
from check_packets import BASE, multiply
from check_reuse import schedule, z
from check_seeds import check, dot, walsh


def error_copies():
    # Three transverse products of lines on F_2^2 x F_5^2. The matrices
    # b L_i - J represent the mean-zero projections after division by b^2.
    b = 10
    points = list(product(range(2), range(2), range(5), range(5)))
    labels = [[(h, (v-i*u) % 5) for i, h in enumerate((x, y, x ^ y))]
              for x, y, u, v in points]
    q = [[[b*(r[i] == c[i])-1 for c in labels] for r in labels] for i in range(3)]
    for i, j in product(range(3), repeat=2):
        check(all(sum(row) == 0 for row in q[i]), "removed constants")
        for r, row in enumerate(q[i]):
            check(all(dot(row, other) == (i == j)*b*b*row[c]
                      for c, other in enumerate(q[j])), "transverse projections")
    changes = [[2, -2, 0, 0], [0, 2, 2, -2], [-2, 0, 0, 2]]
    energy = sum(sum(a*a for a in delta) for delta in changes)
    projected = sum(sum(q[i][r][c]*changes[i][k] for i in range(3))**2
                    for r, c, k in product(range(b*b), range(b*b), range(4)))
    check(projected == b**4*(b-1)*energy, "exact b-1 copies")
    print("  Mean-zero projections and exact error count in order 100")


def unequal(extra):
    # A Walsh mixture on four groups. Use actual periodic cells of sizes
    # eight and sixteen, with two versions differing at the selected pairs.
    M, B = 4, 8
    groups = range(M)
    pi = [1, 3, 0, 2]
    choices = ([0, 2, 1, 3], [1, 0, 2, 3])
    cells = {}
    for d in groups:
        packet = multiply(BASE, BASE) if d < extra else BASE
        points = list(product(range(len(packet)), range(4), range(2)))
        H = [[walsh(i, choices[d in (1, 3)][j])*z(packet, u, k, v, l)
              for v, j, l in points] for u, i, k in points]
        verify_hadamard(H)
        cells[d] = H

    m = M*M*B
    n = m + M*extra*B
    matrix = [[0]*n for _ in range(n)]
    def ordinary(y, l, i):
        return (y*M+l)*B+i

    def axis(y, yp, i):
        d = y ^ yp
        if i < B:
            return [(ordinary(y, l, i), walsh(l, pi[d])) for l in groups]
        # An extra row sits at the column group, an extra column at the row group.
        return [(m + (d*M+l)*B + i-B, walsh(l, yp)) for l in groups]

    # The two unnormalized Walsh factors cancel the initial multiplier M.
    for y, yp in product(groups, repeat=2):
        for i, row in enumerate(cells[y ^ yp]):
            for j, value in enumerate(row):
                for (u, a), (v, b) in product(axis(y, yp, i), axis(yp, y, j)):
                    matrix[u][v] += a*b*value
    for i, row in enumerate(matrix):
        check(all(abs(x) == 1 for x in (row if i < m else row[:m])), "ordinary strips")
    check(sum(x*x for row in matrix[m:] for x in row[m:]) == M**3*extra*B**2,
          "extra square energy")
    # The sum of squared Gram deviations before filling must be invariant.
    gram = sum((dot(row, col)-n*(i == j))**2 for i, row in enumerate(matrix)
               for j, col in enumerate(matrix))
    check(gram == M*sum(len(h)*(M*M*len(h)-n)**2 for h in cells.values()),
          "cell scaling after both mixes")

    for i, j in product(range(m, n), repeat=2):
        matrix[i][j] = walsh(i, j)
    for i, j in product(range(n), repeat=2):
        y, u = divmod(i, B)
        yp, v = divmod(j, B)
        other = i ^ 2 if i < m and u in (0, 2) else i
        otherp = j ^ 2 if j < m and v in (0, 2) else j
        actual = matrix[i][j]-matrix[other][j]-matrix[i][otherp]+matrix[other][otherp]
        expected = 0
        if other != i and otherp != j:
            d = (y//M) ^ (yp//M)
            expected = 2*(d in (1, 3))*walsh((y % M) ^ (yp % M), pi[d])*(-1)**((u+v)//2)
        check(actual == expected, "four signed summands at unequal lengths")
    return matrix


def padded():
    A = unequal(2)
    D, m = 128, 2
    n = len(A)
    rng = Random(233)
    long = multiply(BASE, BASE)

    def complete(i, j):
        u, k = divmod(i, D)
        v, l = divmod(j, D)
        # Keep the Walsh and endpoint signs from time zero.
        packet = long if (k//32 ^ l//32) < 2 else BASE
        base = z(packet, 0, k % 2, 0, l % 2)
        return A[k][l]*base*z(packet, u, k % 2, v, l % 2)

    X0 = [[complete(i, j) for j in range(m*D)] for i in range(m*D)]
    check({X0[i][j]*X0[i+D][j] for i, j in product(range(D), repeat=2)} == {-1, 1},
          "both constant and alternating continuations occur")
    for block, X in ((A, X0), (list(zip(*A)), list(zip(*X0)))):
        # Restore exceptional rows first and columns away from those rows.
        for i, j in product(range(n), repeat=2):
            u = (block[i][j]-X[i][j]) if i >= D else 0
            v = (block[i][j]-X[i][j]) if j >= D and i < D else 0
            check(u*v == 0 and X[i][j]+u+v == block[i][j], "line corrections")
        perm = list(range(n))
        rng.shuffle(perm)
        perm.extend(range(n, m*D))
        route = schedule(perm)
        for i in range(n):
            key, t = i % D, i//D
            current = list(X[i][:n])
            for d, layer in route:
                pos = t*D+key
                change = d if pos in layer else -d if pos-d in layer else 0
                dt, target = divmod(key+change, D)
                if change:
                    for j in range(n):
                        v, l = divmod(j, D)
                        old = X[((t-v) % m)*D+key][l]
                        new = X[((t+dt-v) % m)*D+target][l]
                        current[j] += new-old
                key = target
                t += dt
                check(0 <= t < m, "time offset on padded indices")
            check(t*D+key == perm[i], "padded routing")
            check(current == list(X[perm[i]][:n]), "mixed periods in padded comparisons")
    for extra in (1, 3):
        unequal(extra)
    print("  Conditional arrays of orders 160, 192, 224 and padded routing")


def asymmetric():
    E = range(16)
    dual = [sum(trace(mul(x, 1 << i)) << i for i in range(4)) for x in E]
    for side in range(2):
        tests = [Counter() for _ in range(5)]
        for x, X, u, v in product(E, repeat=4):
            group = 2*u+(v >> 3)
            label = 2*dual[x]+(dual[X] >> 3)
            if (label if side else group) >= 27:
                continue
            for slope in range(3):
                tests[slope][x ^ mul(slope, X), v ^ mul(slope, u)] += 1
            tests[3][X, u, walsh(3, v), walsh(7, x ^ v)] += 1
            tests[4][u, v, walsh(5, dual[X]), walsh(13, x ^ dual[X])] += 1
        for counts in tests:
            check(sum(counts.values()) == 27*32*64, "asymmetric cardinality")
            check(all(0 < k <= 256 and not k % 2 for k in counts.values()), "whole pairs")

    # Retain row labels and column groups in full. Opposite indices are cut.
    M, n, R = 8, 3, 19
    for l, yp, i, j in product(range(M), range(M), range(R), range(R)):
        y, u = divmod(i, n)
        lp, v = divmod(j, n)
        signed = walsh(l ^ lp, y ^ yp)*walsh(l, y)*walsh(lp, yp)
        check(signed == walsh(l, yp)*walsh(y, lp), "one full tensor survives")
        width, time = M, n
        while width > 1:
            check(i == y*time+u and j == lp*time+v, "folded times")
            y, lower = divmod(y, 2)
            lp, lowerp = divmod(lp, 2)
            u, v = u+time*lower, v+time*lowerp
            width, time = width//2, 2*time
        check(u == i and v == j and time == M*n, "final time order")
    print("  Asymmetric binary restrictions, character tests and final tensor")


def main():
    error_copies()
    padded()
    asymmetric()
    print("Restriction checks passed")


if __name__ == "__main__":
    main()
