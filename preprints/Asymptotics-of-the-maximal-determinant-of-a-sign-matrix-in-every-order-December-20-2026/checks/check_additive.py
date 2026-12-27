"""Build the Hadamard sums and check finite identities in the Barba gap proof."""

from fractions import Fraction as F
from itertools import product
from math import comb, prod

from check_seeds import check, design, determinant, fixed_seed, skew, walsh


def paley_28():
    # Coordinates on F_3[x]/(x^3-x-1). The polynomial has no root in F_3.
    field = list(product(range(3), repeat=3))
    squares = {((a*a+2*b*c) % 3, (2*a*b+2*b*c+c*c) % 3, (2*a*c+b*b+c*c) % 3)
               for a, b, c in field[1:]}
    check(len(squares) == 13, "quadratic residues")

    def sign(u, v):
        return 1 if u == v or tuple((x-y) % 3 for x, y in zip(u, v)) in squares else -1

    return [[sign(u, v) for v in field] + [1] for u in field] + [[-1]*27+[1]]


def verify_hadamard(m):
    n = len(m)
    check(all(len(row) == n and set(row) <= {-1, 1} for row in m), "sign square")
    packed = [sum(1 << j for j, bit in enumerate(r) if bit < 0) for r in m]
    for i, x in enumerate(packed):
        check(all((x ^ y).bit_count()*2 == n for y in packed[:i]), "summand Gram")


def balance(w, h):
    """Choose the two lists of row signs by conditional expectation."""
    n = len(w)
    rows = w + [[-x for x in row] for row in h]
    check(all(prod(col) == 1 for col in zip(*rows)), "matched column products")

    def bad(r, k, bound):
        # k negative terms already fixed. All 2n terms must have positive product.
        return sum(comb(r, u) for u in range(k % 2, r+1, 2)
                   if abs(2*n-2*(u+k)) > bound)

    t = next(v for v in range(0, 2*n+1, 4)
             if n*bad(2*n, 0, v) < 2**(2*n-1))
    costs = [0]*n
    choices = []
    for i, row in enumerate(rows):
        r = 2*n-i-1
        def extend(bit):
            counts = [k+(bit*x < 0) for k, x in zip(costs, row, strict=True)]
            return sum(bad(r, k, t) for k in counts), counts, bit
        penalty, costs, sign = (min(extend(-1), extend(1)) if r else extend(prod(choices)))
        check(penalty < (2**(r-1) if r else 1), "conditional expectation")
        choices.append(sign)
    check(prod(choices) == 1 and all(abs(2*n-2*k) <= t for k in costs), "two sign lists")
    return choices[:n], choices[n:], t


def place_pair(h, i, x, y):
    """A signed column permutation with rows i and n-1 prescribed."""
    n = len(h)
    buckets = [[j for j in range(n) if (h[i][j] == h[-1][j]) == equal]
               for equal in (False, True)]
    perm = [buckets[x[j] == y[j]].pop() for j in range(n)]
    signs = [x[j]*h[i][k] for j, k in enumerate(perm)]
    a = [[row[k]*signs[j] for j, k in enumerate(perm)] for row in h]
    check(a[i] == x and a[-1] == y, "orthogonal pair")
    b = [[-z for z in row] for row in a]
    b[i], b[-1] = b[-1], b[i]
    return a, b


def layers(h, i, row):
    check(all(not x % 4 for x in row), "integral row correction")
    terms = []
    for level in range(0, max(map(abs, row)), 4):
        z = [(x > level) - (x < -level) for x in row]
        for filler in (1, -1):
            signs = [x*(y or filler) for x, y in zip(h[i], z, strict=True)]
            p = [[x*s for x, s in zip(r, signs, strict=True)] for r in h]
            terms += [p, [[x if k == i else -x for x in r] for k, r in enumerate(p)]]
    return terms


def additive(w, h):
    n = len(w)
    odd = w[0][0] % 2
    sign = all(abs(x) == 1 for row in w for x in row)
    terms = [] if odd else [h]
    u = [[x-(0 if odd else h[i][j]) for j, x in enumerate(r)] for i, r in enumerate(w)]
    s = [[1 if x % 4 == 1 else -1 for x in r] for r in u]
    # Match the two line residues by signing the first column and first row.
    row_flip = (sum(s[0])-sum(h[0])) % 4
    col_flip = (sum(r[0] for r in s)-sum(r[0] for r in h)) % 4
    base = [[x*(1-row_flip*(j == 0))*(1-col_flip*(i == 0))
             for j, x in enumerate(r)] for i, r in enumerate(h)]
    a, b, t = balance(s, base)
    x = [[k*z for z in r] for k, r in zip(a, s, strict=True)]
    y = [[k*z for z in r] for k, r in zip(b, base, strict=True)]
    pieces = [y]
    for i in range(n-1):
        split = [[j for j in range(n) if (x[i][j] == y[i][j]) == equal]
                 for equal in (False, True)]
        check(all(len(q) % 2 == 0 for q in split), "row parity")
        flip = {j for q in split for j in q[:len(q)//2]}
        z = [v*(1-2*(j in flip)) for j, v in enumerate(x[i])]
        pieces.extend(place_pair(h, i, x[i], z))
        pieces.extend(place_pair(h, i, z, y[i]))
    last = [sum(x[i][j]-y[i][j] for i in range(n)) for j in range(n)]
    check(max(map(abs, last)) <= t, "balanced last row")
    pieces.extend(layers(h, n-1, last))
    check(len(pieces) <= 4*n-3+t <= 6*n-3, "sign summand count")
    for term in pieces:
        terms.append([[k*z for z in row] for k, row in zip(a, term, strict=True)])
    for i in range(n):
        terms.extend(layers(h, i, [u[i][j]-s[i][j] for j in range(n)]))
    check(len(terms) % 2 == odd and len(terms) <= 8*n-2+sum(max(map(abs, row)) for row in w),
          "integer summand count")
    if sign:
        check(len(terms) == len(pieces), "sign case needs no integer layer")
    result = [[0]*n for _ in range(n)]
    for term in terms:
        verify_hadamard(term)
        for i, row in enumerate(term):
            for j, z in enumerate(row):
                result[i][j] += z
    check(result == w, "additive identity")
    return terms


def gap():
    for p in (2, 4, 8):
        cell = design(skew(p))
        n, r = 2*p*(p-1), 2*p-1
        v = n+1
        a = [[cell(i, j) for j in range(v)] for i in range(v)]
        det = determinant(a)
        check(r*r == 2*v-1 and det*det == (2*v-1)*n**n, "Barba equality")
        check(all(sum(row) == r for row in a + list(zip(*a))), "regular margins")
        for bit in (1, -1):
            i, j = next((i, j) for i in range(v) for j in range(v) if a[i][j] == bit)
            a[i][j] *= -1
            check(F(determinant(a), det) == 1-F(2, n)+bit*F(2, n*r), "flip ratio")
            # Product signing is a simultaneous congruence normalization of both Grams.
            rows = list(map(prod, a))
            cols = list(map(prod, zip(*a)))
            w = [[x*rows[i]*cols[j] for j, x in enumerate(row)] for i, row in enumerate(a)]
            for matrix in (w, list(zip(*w))):
                check(len(set(map(prod, matrix))) == 1, "product signing")
            a[i][j] *= -1
        for i in range(1, min(5, v)):
            total = a[0][0]+a[0][i]
            a[0][0] *= -1
            a[0][i] *= -1
            check(F(determinant(a), det) == 1-F(4, n)+F(2*total, n*r), "same-row reversals")
            a[0][0] *= -1
            a[0][i] *= -1
        for d in (1, 2, min(4, v-1)):
            # Compare the full determinant after zeroing a corner to the small update.
            z = [[0 if max(i, j) < d else x for j, x in enumerate(row)]
                 for i, row in enumerate(a)]
            t = [[n*r*(i == j)-sum((r*a[k][i]-1)*a[k][j] for k in range(d))
                  for j in range(d)] for i in range(d)]
            check(determinant(z)*(n*r)**d == det*determinant(t), "corner identity")
    print("  One- and two-entry formulas and zero corners at orders 5, 25 and 113")


def main():
    for j, h in ((2, [[walsh(r, c) for c in range(4)] for r in range(4)]), (3, paley_28())):
        terms = additive(fixed_seed(j)[0], h)
        print(f"  W of order {len(h)} as a sum of {len(terms)} signed permutations")
    for i in (4, 8):
        # Exhaust the support sizes of even rows, with a matching row for parity.
        for weight in range(0, i+1, 2):
            a = [[1-2*(r < 2 and c < weight) for c in range(i)] for r in range(i)]
            additive(a, [[walsh(r, c) for c in range(i)] for r in range(i)])
        h = [[walsh(r, c) for c in range(i)] for r in range(i)]
        for parity, row, col in product(range(2), repeat=3):
            w = [[4*((r+2*c)%5-2)+2*((r+c)%2)+2*row*(c == 0)+2*col*(r == 0)+parity
                  for c in range(i)] for r in range(i)]
            additive(w, h)
    gap()
    print("Additive representation and gap checks passed")


if __name__ == "__main__":
    main()
