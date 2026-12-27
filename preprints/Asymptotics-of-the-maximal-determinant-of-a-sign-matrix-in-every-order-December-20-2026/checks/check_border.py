"""Integer models for the embedded old space, the discarded square and trace control."""

from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

from check_binary import singular_list
from check_seeds import check, design, determinant, dot, skew


def squared_norm(mat):
    return sum(dot(row, row) for row in mat)


def gram_cost(v, r, a):
    """Exact squared Frobenius cost before dividing the matrices by the retained scale."""
    k, ell = len(a), len(a[0])
    x = [sum(u) for u in a]
    h2 = sum(((ell-1)*(i == j)+1-dot(u, w))**2
             for i, u in enumerate(a) for j, w in enumerate(a))
    value = ((v-k)*(ell-1)**2 + 2*k*(ell-1)*(v-ell)
             + 2*sum((r-z)**2 for z in x) - h2)
    if k == ell:
        check(value == (v-k)*(3*k*k+1) + 4*k*k-2*k-4*r*sum(x)
              + 2*dot(x, x) - h2, "square corner coefficient")
    return value


def zero_corner(p, rows, cols):
    """Check the signed determinant change by reducing to the row dimension."""
    D, v, r = len(rows), 2*p*(p-1)+1, 2*p-1
    m = v-D
    cell = design(skew(p))
    corner = [[cell(i, j) for j in cols] for i in rows]
    # Reverse the order of the factors in the manuscript for this check.
    den = r*(v-1)
    small = [[den*(i == j)-r*dot(u, w)+sum(u) for j, w in enumerate(corner)]
             for i, u in enumerate(corner)]
    ratio = F(determinant(small), den**D)
    det2 = ratio**2 * (v-1)**(v-1)*r*r
    check(det2.denominator == 1, "integral squared determinant")
    area = D*len(cols)
    b = F(area*(r+1), den)
    t = F(area*r-sum(map(sum, corner)), den)
    check(b < 1 and ratio >= 1-b, "linear determinant bound")
    check(abs(ratio-(1-t)) <= b*b/(1-b), "quadratic determinant remainder")
    if t == b:
        check(ratio == 1-b, "sharp all-negative corner bound")
    if p <= 8:
        original = [[cell(i, j) for j in range(v)] for i in range(v)]
        direct = [[0 if i in rows and j in cols else x for j, x in enumerate(row)]
                  for i, row in enumerate(original)]
        check(determinant(direct) == ratio*determinant(original), "signed corner determinant")
        for data, indices, block in ((direct, rows, corner),
                                     (list(zip(*direct)), cols, list(zip(*corner)))):
            scale = v-len(block[0])
            cost = sum((dot(u, w)-scale*(i == j)-(i not in indices and j not in indices))**2
                       for i, u in enumerate(data) for j, w in enumerate(data))
            check(cost == gram_cost(v, r, block), "rectangular Gram energy")
        return

    # Each altered Gram entry loses exactly one inner product on the deleted coordinates.
    for selected, strips in ((rows, [[cell(i, j) for j in cols] for i in range(v)]),
                             (cols, [[cell(i, j) for i in rows] for j in range(v)])):
        check(all(prod(z) == -1 for z in strips), "whole-line products in corner test")
        # In units of mv for F_0 and m for the error at the surviving mean e.
        diag = v*(D-1)+D
        energy0 = m*diag**2 + m*(m-1)*D**2
        energy = m*(D-1)**2
        trace = m*diag
        total = m*diag + m*(m-1)*D
        for i in selected:
            for j in range(v):
                mult = 1 if j in selected else 2
                entry = (D-1)*(i == j)+1-dot(strips[i], strips[j])
                centered = v*entry-m
                energy0 += mult*centered**2
                energy += mult*entry**2
                trace += (i == j)*centered
                total += mult*centered
        check(energy == gram_cost(v, r, [strips[i] for i in selected]), "Gram identity")
        check(F(trace, m*v) == D-1, "seed trace after zeroing")
        sums2 = m*r**2 + sum((r-sum(strip))**2 for strip in zip(*(strips[i] for i in selected)))
        check(F(total, m*v*v) == F(sums2, m*v)-2, "mean compression from opposite sums")
        check(max(F(energy0, (m*v)**2), F(energy, m*m), abs(F(total, m*v*v))) < 6*F(D*D, m),
              "both Frobenius costs and the first variation at this order")
    # Bound exp(D-1) by rationals using a geometric tail.
    term = low = F(1)
    for k in range(1, 49):
        term *= F(D-1, k)
        low += term
    high = low+term*F(D-1, 49)/(1-F(D-1, 50))
    ratio = det2/(2*m**v)
    check(high*(1-3*F(D*D, m)) < ratio < low*(1+3*F(D*D, m)), "zeroed seed determinant")
    print(f"  Order {v:,}, zeroed {D} by {D} corner, both Gram errors and determinant")


def double_border():
    # Compare full integer determinants and both Gram errors directly before normalization.
    v = 25
    cell = design(skew(4))
    for D in (1, 5):
        m = v-D
        original = [[0 if max(i, j) < D else cell(i, j) for j in range(v)] for i in range(v)]
        doubled = [[original[i//2][j//2]*(-1 if i & j & 1 else 1)
                    for j in range(2*v)] for i in range(2*v)]
        check(determinant(doubled)**2 == (2**v*determinant(original)**2)**2, "tensor determinant")
        for data, expanded in ((original, doubled), (list(zip(*original)), list(zip(*doubled)))):
            error = [[dot(u, w)-m*(i == j)-(min(i, j) >= D)
                      for j, w in enumerate(data)] for i, u in enumerate(data)]
            for i, u in enumerate(expanded):
                for j, w in enumerate(expanded):
                    same_axis = (i-j) % 2 == 0
                    entry = dot(u, w)-2*m*(i == j)-2*(min(i, j) >= 2*D and same_axis)
                    check(entry == 2*same_axis*error[i//2][j//2], "two independent axes")


def model(axis, d, D, final, rng):
    # The four-element plane has three nonzero lines, each consisting of 0 and one point.
    # This permits a small exact lift with a singular restriction.
    b = 2
    _, summands, W = singular_list()
    T = 4//axis
    p = T+d
    retained = axis*T
    k = p*axis
    new_p = b*b*T+d
    n = new_p*axis
    old_order, new_order = k+D, n+D
    old = [[(W[i][j] if i < retained and j < retained else
             0 if i >= k and j >= k else rng.choice((-1, 1)))
            for j in range(old_order)] for i in range(old_order)]
    primary = b*b*retained
    old_label = [i % retained if i < primary else i-primary+retained for i in range(new_order)]
    groups = [[x for x in range(new_order) if old_label[x] == i] for i in range(old_order)]
    norms = [b if i < retained else 1 for i in range(old_order)]

    def physical(i, j):
        r, s = old_label[i], old_label[j]
        if max(i, j) < primary:
            diff = (i//retained) ^ (j//retained)
            return (summands[diff-1] if diff else W)[r][s]
        if min(i, j) < primary:
            return old[r][s]
        if not final and min(i, j) >= n:
            return 0
        return rng.choice((-1, 1))

    mat = [[physical(i, j) for j in range(new_order)] for i in range(new_order)]
    effective = [[b*old[i][j] if min(i, j) < retained else mat[groups[i][0]][groups[j][0]]
                  for j in range(old_order)] for i in range(old_order)]
    check(determinant(mat)**2 == determinant(effective)**2 * primary**(primary-retained),
          "determinant on old constants times orthogonal complement")

    # The old coordinates need not have the same ordering on the two sides.
    for left, before, now in ((mat, old, effective), (list(zip(*mat)), list(zip(*old)),
                                                      list(zip(*effective)))):
        check(squared_norm(left) == n*(n+2*D)+final*D*D, "whole trace")
        check(squared_norm(before) == k*(k+2*D), "old trace")
        for i, j in product(range(new_order), range(old_order)):
            r = old_label[i]
            check(sum(left[i][y] for y in groups[j])*norms[r] == now[r][j]*norms[j],
                  "constant-space action, both orientations")
        gram_diff = 0
        trace_diff = 0
        for i, j in product(range(new_order), repeat=2):
            r, s = old_label[i], old_label[j]
            factor = norms[r]*norms[s]
            # factor*(I-embedding*embedding^T)_(i,j)
            orth = factor*(i == j)-(r == s)
            actual = dot(left[i], left[j])*factor
            check(actual == dot(now[r], now[s])+primary*orth, "exact complementary Gram")
            error = F(actual, n)-F(dot(before[r], before[s]), k)-orth
            gram_diff += (error/factor)**2
            if i == j:
                trace_diff += error/factor
        projected = sum((F(dot(now[i], now[j]), n)-F(dot(before[i], before[j]), k))**2
                        for i, j in product(range(old_order), repeat=2))
        check(gram_diff == projected+(primary-retained)*(F(primary, n)-1)**2, "orthogonal sum cost")
        check(trace_diff == F(final*D*D, n), "trace of relative Gram change")
        diff = [[x-b*y for x, y in zip(u, v)] for u, v in zip(now, before)]
        compressed = sum(F(sum(diff[u][j] for u in range(i, k, axis))**2, p)
                         for i, j in product(range(axis), range(old_order)))
        check(compressed <= F(d, p)*squared_norm(diff), "left compression of corner")

    check((b*T+d)**2 >= T*T*F(new_p, p), "overlap lower bound")
    for i, j in product(range(axis), repeat=2):
        numerator = sum(F(1, norms[old_label[x]]) for x in range(j, n, axis)
                        if old_label[x] % axis == i)
        check(numerator == (i == j)*(b*T+d), "axis overlap on each pair")
    return int(determinant(mat) != 0)


def main():
    # The first column is negative on all top rows.
    zero_corner(4, list(range(9)), [0])
    zero_corner(4, [1, 2], list(range(10)))
    zero_corner(4, list(range(5)), [0, 3, 8, 24])
    zero_corner(4, [0, 3, 7], [2, 4, 10])
    zero_corner(8, [2, 8, 24, 50, 67], [5, 6, 9, 21, 100])
    p, q, j = 32, 31, 15
    rows = [j*q+y for y in (1, 3, 5, 7, 9, 11, p-3)] + [q*q+q*p+j, 2*p*q]
    cols = [1+x*q+i for x in (0, 1, p-2) for i in (1, 3, p-3)]
    zero_corner(p, rows, cols)
    rng = Random(1220)
    cases = [(a, d, D, final) for a in (1, 2, 4) for d in (0, 1, 3)
             for D in (1, 2, 3, 5) for final in (False, True)]
    count = sum(model(*case, rng) for case in cases)
    check(count > 0, "include nonzero determinant tests")
    print(f"Restoration, both orientations, corner and trace passed on {len(cases)} models"
          f" ({count} nonsingular)")


if __name__ == "__main__":
    main()
