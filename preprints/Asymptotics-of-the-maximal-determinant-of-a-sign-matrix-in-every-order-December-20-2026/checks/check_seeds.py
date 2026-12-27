"""Exact Gram, deletion, and determinant checks. Run with Python 3.10+."""

from fractions import Fraction
from itertools import product
from math import comb, prod


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def determinant(a):
    """Fraction-free elimination, with an explicit exact division check."""
    m = [list(row) for row in a]
    sign, pivot = 1, 1
    for i in range(len(m) - 1):
        p = next((p for p in range(i, len(m)) if m[p][i]), None)
        if p is None:
            return 0
        if p != i:
            m[i], m[p] = m[p], m[i]
            sign *= -1
        for row in m[i + 1:]:
            for j in range(i + 1, len(m)):
                row[j], rem = divmod(m[i][i] * row[j] - row[i] * m[i][j], pivot)
                check(rem == 0, "non-integral elimination")
        pivot = m[i][i]
    return sign * m[-1][-1]


def walsh(i, j):
    return (-1) ** (i & j).bit_count()


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def fixed_seed(j):
    if j == 2:
        w = [[1, 1, -1, -1]] * 2 + [[1] * 4] * 2
        x = [[1, 1], [-1, -1], [1, -1], [-1, 1]]
        target = 4
    else:
        def entry(i, k):
            a, b = divmod(i, 4)
            c, d = divmod(k, 4)
            if a == c:
                return 1
            chi = 1 if (a - c) % 7 in (1, 2, 4) else -1
            return chi * (1 - 2 * (b == d))

        w = [[entry(i, k) for k in range(28)] for i in range(28)]
        x = [[walsh(i % 4, k) for k in (1, 2, 3)] for i in range(28)]
        target = Fraction(4 * 11**6, 7**7)
    return w, x, target


def fixed():
    for j in (2, 3):
        w, x, target = fixed_seed(j)
        a = len(w)
        borders = list(zip(*x))
        matrix = [[0] * j + list(row) for row in borders]
        matrix += [left + right for left, right in zip(x, w)]
        check(Fraction(determinant(matrix)**2, a ** (a + j)) == target, "seed determinant")
        for i, k in product(range(j), repeat=2):
            check(dot(borders[i], borders[k]) == a * (i == k), "frame")
        for rows in (w, list(zip(*w))):
            for i, row in enumerate(rows):
                check(prod(row) == 1, "fixed seed parity")
                check(all(dot(row, col) == 0 for col in borders), "kernel")
                for k, other in enumerate(rows):
                    if j == 3:
                        expected = 28 * (i == k) + 4 * (i // 4 == k // 4) - 4 * (i % 4 == k % 4)
                    else:
                        expected = 4 * (i // 2 == k // 2)
                    check(dot(row, other) == expected, "fixed seed Gram")


def skew_factor():
    # A regular factor of order 16 also tests borders larger than three.
    for q, b in ((3, 4), (7, 4), (11, 4), (3, 16)):
        n, border = b*q, b-1
        squares = {i*i % q for i in range(1, q)}
        def entry(i, j):
            a, x = divmod(i, b)
            c, y = divmod(j, b)
            if a == c:
                return 1
            r = (1-2*(x % 4 == y % 4))*(1 if b == 4 else 1-2*(x//4 == y//4))
            return r*(1 if (a-c) % q in squares else -1)
        w = [[entry(i, j) for j in range(n)] for i in range(n)]
        frame = [[walsh(i % b, k) for k in range(1, b)] for i in range(n)]
        m = [[0]*border+list(row) for row in zip(*frame)]
        m += [x+y for x, y in zip(frame, w, strict=True)]
        for rows in (m, list(zip(*m))):
            for i, x in enumerate(rows):
                for j, y in enumerate(rows):
                    correction = 0
                    if min(i, j) >= border:
                        correction = b*((i-border)//b == (j-border)//b)-1
                    check(dot(x, y) == n*(i == j)+correction, "full bordered Gram")
        check(Fraction(determinant(m)**2, n**len(m)) ==
              (1+Fraction(b, q))**(q-1)*Fraction(b, q), "regular factor determinant")
    print("  Skew cores of orders 3, 7 and 11 with regular factors of orders 4 and 16")


def skew(p):
    d = [[0]]
    while len(d) < p:
        def entry(i, j):
            a, b = divmod(i, 2)
            c, e = divmod(j, 2)
            return d[a][c] * walsh(b, e) + (a == c) * (e - b)

        u = range(2 * len(d))
        d = [[entry(i, j) for j in u] for i in u]
    multiplier = [row[-1] for row in d[:-1]] + [1]
    return [[d[i][j] * multiplier[i] * multiplier[j] for j in range(p)] for i in range(p)]


def design(c):
    p, q = len(c), len(c)-1
    a = [[c[i][j] - (i == j) for j in range(q)] for i in range(q)]
    f = a + [[1] * q]

    def cell(i, k):
        if k == 0:
            return -1 if i < q * q else 1
        half, location = divmod(k - 1, p * q)
        x, l = divmod(location, q)
        if i < q * q:
            j, y = divmod(i, q)
            return -a[l][y] if x == q else (l == j) + c[l][j] * a[x][y]
        b, y = divmod(i - q * q, p)
        return (b == x) + (1 - 2 * half) * c[b][x] * f[y][l]

    return cell


def barba(p, h, full=False):
    """Construct the two halves directly. Test all deleted lines even at large orders."""
    q = p - 1
    v = 2 * p * q + 1
    d = 2**h + 1
    c = skew(p)
    a = [[c[i][j] - (i == j) for j in range(q)] for i in range(q)]
    f = a + [[1] * q]
    for i, j in product(range(p), repeat=2):
        check(c[i][j] == -c[j][i] and dot(c[i], c[j]) == q * (i == j), "skew Gram")
        check(dot(f[i], f[j]) == p * (i == j) - 1, "F Gram")
    for i in range(0, q - 1, 2):
        check(all(a[i][x] * a[i+1][x] == a[-1][x] for x in range(q)), "row pair")
    for i in range(1, p - 3, 4):
        check(all(row[i] * row[i+2] == row[-2] for row in a), "column pair")

    def rowset(m):
        return list(range(m - 1)) + [p - 2]

    def colset(m):
        return list(range(1, 2 * m - 1, 2)) + [p - 3]

    u, t, t0 = rowset(d // 3), colset(3), colset(d - 2)
    for indices, size in ((u, d // 3), (t, 3), (t0, d - 2)):
        check(len(indices) == len(set(indices)) == size and max(indices) < q, "deletion size")
    for i in range(q):
        check(prod(a[j][i] for j in u) == 1, "row products")
        check(all(prod(a[i][j] for j in cols) == 1 for cols in (t, t0)), "column products")

    cell = design(c)
    cols = [1 + x * q + i for x in u for i in t]
    check(all(prod(cell(i, k) for k in cols) == -1 for i in range(v)), "whole column product")
    for j in (range(q) if full else (0, q // 2, q - 1)):
        rows = [j * q + y for y in t0] + [q * q + q * p + j, v - 1]
        check(all(prod(cell(i, k) for i in rows) == -1 for k in range(v)), "whole row product")
    if full:
        data = [[cell(i, k) for k in range(v)] for i in range(v)]
        check(all(abs(x) == 1 for row in data for x in row), "Barba signs")
        masks = []
        for orientation in (data, zip(*data)):
            packed = [int("".join("1" if x < 0 else "0" for x in row), 2) for row in orientation]
            masks.append(packed)
            for i, urow in enumerate(packed):
                check(urow.bit_count() == q * q, "Barba regularity")
                check(all((urow ^ vrow).bit_count() == (v - 1) // 2 for vrow in packed[:i]), "Gram")
        all_deletions(p, masks, rows, cols)
        keep_rows, keep_cols = sorted(set(range(v)) - set(rows)), sorted(set(range(v)) - set(cols))
        w = [[data[i][k] for k in keep_cols] for i in keep_rows]
        check(all(prod(line) == 1 for line in w + list(zip(*w))), "retained products")
    print(f"  Barba order {v}, deleted {d}, checks on all deleted lines" + (" and both Grams" if full else ""))


def all_deletions(p, masks, rows, cols):
    """Check all admissible cardinalities via disjoint positive quadruples."""
    q = p-1
    v = len(masks[0])
    full = (1 << v)-1
    u = {0, 1, p-2}
    row_groups = [[q*q+b*p+i+h for h in range(4)]
                  for b in range(q) for i in range(0, p, 4)]
    col_groups = [[1+half*p*q+x*q+i+h for half in range(2) for h in range(2)]
                  for x in range(p) if x not in u for i in range(0, q-1, 2)]
    check((p-3)*(2*p-4) >= q*p, "quadruple capacity")
    # Disjoint from the initial cuts, both lists supply qP/4 positive quadruples.
    def cr(x, i, half=0):
        return 1+half*p*q+x*q+i

    def br(i):
        return q*q+q*p+i

    # A row selection can use any top group j. Restart at j=0.
    triple = [1, 3, p-3]
    row9 = set(i % q for i in rows if i < q*q) | {br(0), br(p-1)}
    row5 = {(p-2)*q+i for i in triple} | {br(2), br(3)}
    row11 = row9 ^ {br(i) for i in range(4)}
    col9 = set(cols)
    col11 = col9 ^ {cr(0, i, half) for i in (0, 1) for half in (0, 1)}
    col12 = {cr(x, i) for x in u for i in (1, 3, 5, 7)}
    col14 = col12 ^ {cr(0, i, half) for i in (0, 1) for half in (0, 1)}
    check(col9 == {cr(x, i) for x in u for i in triple}, "column indexing")
    for start, second, dual, groups, vectors in zip(
            (row9, col9), (row11, col11), (row9 | row5, col14),
            (row_groups, col_groups), masks, strict=True):
        all_bits = 0
        for bitmask in vectors:
            all_bits ^= bitmask
        check(all_bits == full, "whole design product")
        sizes, used = set(), set()
        for block, length in ((start, 9), (second, 11), (dual, 14), (set(), 0)):
            bits = 0
            for i in block:
                bits ^= vectors[i]
            check(len(block) == length and bits == (full if length % 2 else 0), "base cut")
            used |= block
            sizes.update(length+4*t if length % 2 else v-length-4*t
                         for t in range(q*p//4+1))
        for group in groups[:q*p//4]:
            a, b, c, d = group
            check(vectors[a] ^ vectors[b] ^ vectors[c] ^ vectors[d] == 0,
                  "positive quadruple")
            check(len(set(group)) == 4 and used.isdisjoint(group), "disjoint additions")
            used.update(group)
        check(sizes == set(range(9, v+1, 2)) - {v-i for i in (2, 6, 10)},
              "every admissible odd size")


def envelope():
    def h(k, s):
        return (1 + 4*s/k)**(k-1) * (1 + (Fraction(4, k) - 1)*s)

    def coefficients(k):
        return [(1-Fraction(l, 4))*comb(k, l)*Fraction(4, k)**l for l in range(8)]

    for k in range(1, 8):
        t = coefficients(k)
        for s in map(Fraction, range(8)):
            check(sum(a*s**l for l, a in enumerate(t)) == h(k, s), "polynomial identity")
        if k < 7:
            diff = [a-b for a, b in zip(coefficients(k+1), t)]
            check(diff[2] > 0 and all((l-4)*d <= 0 for l, d in enumerate(diff)),
                  "monotonicity after division by s^4")
    for v, best in ((7, 5), (11, 5), (15, 6), (63, 6), (67, 7)):
        s = Fraction(v, v-3)
        check(all((h(i+1, s)-h(i, s))*(1 if i < best else -1) > 0
                  for i in range(1, 7)), "optimal support")
    check(h(7, Fraction(1)) == Fraction(4 * 11**6, 7**7), "seven-class value")

    # At 63 the real optimum uses six blocks. Test every integral partition
    # directly, keeping P = product(60+4x) and T = P sum x/(60+4x).
    scales = [60**(63-k) for k in range(64)]

    def integral(left, least, k, p, t):
        if not left:
            return (p-t)*scales[k]
        best = 0
        for x in range(least, left+1):
            a = 60+4*x
            best = max(best, integral(left-x, x, k+1, p*a, t*a+p*x))
        return best

    check(integral(63, 1, 0, 1, 0) == 60**56 * 96**6 * (96-63),
          "integral optimum at order 63")


def main():
    envelope()
    fixed()
    skew_factor()
    barba(16, 3, full=True)
    barba(32, 3, full=True)
    barba(128, 5)
    print("Upper bound and bordered seeds passed")


if __name__ == "__main__":
    main()
