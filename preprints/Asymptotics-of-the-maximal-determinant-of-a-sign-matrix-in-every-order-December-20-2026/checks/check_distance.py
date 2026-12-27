"""Exact finite tests for large changes, sample prediction and the common rectangle."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

from check_additive import verify_hadamard
from check_mixing import local_order, paley
from check_seeds import check, dot


def switched(a, b, signs):
    d, e = len(a), len(b)
    return [[a[u][p]*b[v][q]*signs[e*u+q]
             for q, p in product(range(e), range(d))]
            for u, v in product(range(d), range(e))]


def switches():
    left, right = local_order(2), paley(3)
    for signs in product([-1, 1], repeat=8):
        verify_hadamard(switched(left, right, signs))
    # More extra columns than the length of one switched column part.
    d, e, t = 4, 12, 39
    a, b = paley(d-1), paley(e-1)
    reference = switched(a, b, [1]*(d*e))
    for label in range(d*e):
        u, q = divmod(label, e)
        signs = [1-2*(l == label) for l in range(d*e)]
        current = switched(a, b, signs)
        verify_hadamard(current)
        changed = {(i, j) for i in range(d*e) for j in range(d*e)
                   if current[i][j] != reference[i][j]}
        check(changed == set(product(range(e*u, e*(u+1)), range(d*q, d*(q+1)))),
              "switching rectangle")
        exposed = e*(u+1) > t or d*(q+1) > t
        check(exposed == any(i >= t or j >= t for i, j in changed), "extra exposure")
    print("  All 256 switches of order 8 and all 48 single switches of order 48")


def common_rectangle():
    b, c, d, e, t = 2, 4, 4, 8, 27
    left, right = paley(d-1), paley(e-1)
    hb, hc = local_order(b), paley(c-1)
    cells = {(i, j): switched(left, right, [1-2*((l+i*j) % (2+i+j) == 1)
                                            for l in range(d*e)])
             for i, j in product(range(b), range(c))}
    rows = list(product(range(b), range(c), range(d*e)))
    cols = list(product(range(c), range(b), range(d*e)))
    h = [[hc[w][j]*cells[i, j][a][v]*hb[y][i] for j, y, v in cols]
         for i, w, a in rows]
    verify_hadamard(h)
    # Start with a direct sum of cells of varying sizes and mix only
    # their ordinary indices. Compare to the uniform order above.
    mixed = dict(cells)
    for key in cells:
        if key[0] == 0 or key[1] == 0:
            mixed[key] = paley(43)
    count = 0
    for r, (i, w, a) in enumerate(rows):
        if not i or a >= t:
            continue
        for s, (j, y, v) in enumerate(cols):
            if not j or v >= t:
                continue
            entry = sum(hc[w][k]*hb[y][l]*mixed[i, k][a][v]
                        for k in range(c) for l in range(b) if i == l and k == j)
            check(entry == h[r][s], "same indices and same local mixes")
            count += 1
    check(count == (b-1)*(c-1)*b*c*t**2, "common dimensions")
    print(f"  Order {len(h)} and all {count} common entries after the two mixes")


def transpose(a):
    return list(zip(*a, strict=True))


def multiply(a, b):
    cols = transpose(b)
    return [[dot(row, col) for col in cols] for row in a]


def add(*terms):
    return [[sum(x) for x in zip(*rows, strict=True)]
            for rows in zip(*terms, strict=True)]


def scale(k, a):
    return [[k*x for x in row] for row in a]


def error(a, n):
    return [[dot(x, y)-n*(i == j) for j, y in enumerate(a)] for i, x in enumerate(a)]


def norm2(a):
    return sum(dot(row, row) for row in a)


def prediction():
    # Keep the original row and column labels after deleting arbitrary lines.
    trials = 0
    for n in (8, 12, 20):
        h = local_order(n)
        a = [[x*(1-2*((i+3*j+2) % 11 == 0)) for j, x in enumerate(row)]
             for i, row in enumerate(h)]
        for source, cut, drop in product((a, transpose(a)), (0, 1, 3), (0, 1, 3)):
            rows = [i for i in range(n) if i not in range(1, 2*cut, 2)]
            cols = [j for j in range(n) if j not in range(0, 2*drop, 2)]
            r, s = len(rows), len(cols)
            full = [source[i] for i in rows]
            t = [[row[j] for j in cols] for row in full]
            z = [[row[j] for j in range(n) if j not in cols] for row in full]
            x = [[v+(3-i % 7)*((2*i+j+1) % 7 == 0) for j, v in enumerate(row)]
                 for i, row in enumerate(t)]
            f = add(x, scale(-1, t))
            g, gt, ct = error(full, n), error(t, n), error(transpose(t), n)
            check(norm2(ct)-norm2(gt) == (s-r)*n*n, "rectangular Gram norm difference")
            zz = [[dot(b, c) for c in z] for b in z]
            check(gt == add(g, scale(-1, zz)), "omitted columns")
            d = multiply(transpose(f), t)
            diag = [[int(i == j)*dot(row, row) for j in range(r)]
                    for i, row in enumerate(x)]
            delta = add(multiply(x, transpose(x)), scale(-1, diag))
            shift = [[u-n*(i == j) for j, u in enumerate(row)] for i, row in enumerate(diag)]
            check(add(scale(n, f), multiply(t, d)) == add(
                scale(-1, multiply(f, add(ct, d))),
                multiply(add(delta, scale(-1, g), shift, zz), t)), "prediction identity")
            for i, row in enumerate(x):
                check(s-dot(f[i], f[i]) <= dot(row, row) <= s+3*dot(f[i], f[i]), "row cost")
                v = dot(row, row)
                check(all((v-diag[i][i])**2 <= (v-j)**2 for j in range(-1, n+1)),
                      "best diagonal")
            if drop:
                xz = multiply(transpose(x), z)
                trace = drop*sum(diag[i][i] for i in range(r))
                check(norm2(xz) == trace+sum(dot(u, v) for u, v in zip(delta, zz, strict=True)),
                      "missing-column trace")
            # Intersect the original groups with the retained columns.
            groups = [[j for j, c in enumerate(cols) if c//3 == g] for g in range((n+2)//3)]
            selected = [k for g in groups[::2] for k in g]
            masks = [[int(j in selected)*v for j, v in enumerate(row)] for row in t]
            sums = multiply(masks, transpose(f))
            for i, l in product(range(r), range(s)):
                zeta = [sum(t[i][k]*d[k][l] for k in g) for g in groups]
                check(dot(zeta, zeta) <= 3*sum(row[l]**2 for row in d), "mask variance budget")
                samples = [dot(masks[i], f[j])*source[rows[j]][cols[l]] for j in range(r)]
                check(sum(samples) == sum(zeta[::2]), "conditional mean with original labels")
                var = Q(4*r*dot(samples, samples)-4*sum(samples)**2, n*n)
                check(0 <= var <= Q(4*dot(sums[i], sums[i]), n), "row variance")
            trials += 1
    print(f"  Integer bias, mask budgets and row estimates on {trials} rectangles")


def erasure():
    # Compute each expectation independently by enumerating every retained set.
    total = 0
    for r, s in ((1, 1), (2, 1), (7, 1), (6, 2), (4, 3), (3, 4)):
        n = r*s
        for t in ([[1]*s for _ in range(r)],
                  [[1-2*((i & j).bit_count() % 2) for j in range(s)] for i in range(r)]):
            def off_gram(x):
                return 2*sum(dot(x[i], x[k])**2 for i in range(r) for k in range(i))
            for u in range(n+1):
                def retention(j):
                    return Q(comb(u, j), comb(n, j)) if j <= n else Q(0)
                p2, p4 = retention(2), retention(4)
                check(p2 <= Q(u, n)**2 and p4 <= Q(u, n)**4, "retention probabilities")
                expected = p4*off_gram(t)+(p2-p4)*r*(r-1)*s
                observed = 0
                for kept in combinations(range(n), u):
                    x = [[0]*s for _ in range(r)]
                    for k in kept:
                        i, j = divmod(k, s)
                        x[i][j] = t[i][j]
                    loss = off_gram(x)
                    check(loss*s >= u*max(u-s*s, 0), "erasure lower bound")
                    observed += loss
                    total += 1
                check(observed == comb(n, u)*expected, "two- and four-entry expansion")
                check(expected <= Q(u*u, s)*max(Q(r-1, r), Q(off_gram(t), r*r*s)),
                      "convex combination upper bound")
                if u == n and all(dot(a, b) == 0 for a, b in combinations(transpose(t), 2)):
                    check(expected*s == u*(u-s*s), "orthogonal-column equality")
    # Arbitrary integer changes, with rows both retained and discarded by the proof.
    for values in product(range(-1, 4), repeat=6):
        u = max(6-sum((x-1)**2 for x in values), 0)
        err = sum(x*x for x in values)**2-sum(x**4 for x in values)
        check(err >= u*max(u-1, 0), "integer lower bound")
    print(f"  All {total:,} erasure patterns and 15,625 integer perturbations")


def positive_count(a):
    """Inertia by congruence, including a zero diagonal and singular matrices."""
    a = [list(map(Q, row)) for row in a]
    count = 0
    while a:
        pivot = next((i for i in range(len(a)) if a[i][i]), None)
        if pivot is None:
            pair = next(((i, j) for i in range(len(a)) for j in range(i) if a[i][j]), None)
            if pair is None:
                break
            # Add the jth basis vector to the ith, exposing a diagonal pivot.
            pivot, j = pair
            a[pivot] = [v+w for v, w in zip(a[pivot], a[j], strict=True)]
            for row in a:
                row[pivot] += row[j]
        p = a[pivot][pivot]
        count += p > 0
        keep = [i for i in range(len(a)) if i != pivot]
        a = [[a[i][j]-a[i][pivot]*a[pivot][j]/p for j in keep] for i in keep]
    return count


def reversal():
    # N=8 and threshold 7. The perturbation is fixed as the signs vary.
    # Mask 0 exposes nothing. The others expose a row part, a column part or both.
    left, right = local_order(2), paley(3)
    r = [[(i-j+1)*((i+2*j) % 5 == 0) for j in range(8)] for i in range(8)]
    # Reversing any unexposed bits in the second example realizes
    # the sharp rank bound. Cancelling the unflipped product leaves
    # exactly one orthogonal rank-one direction per flipped bit.
    cancel = switched(left, right, [-1]*8)
    counts, sharp = {}, {}
    check(positive_count([[0, -3, 0], [-3, 0, 0], [0, 0, 0]]) == 1, "zero pivot")
    for bits in range(256):
        h = switched(left, right, [1-2*((bits >> k) & 1) for k in range(8)])
        counts[bits] = positive_count(error(add(h, r), 7))
        sharp[bits] = positive_count(error(add(h, cancel), 7))
        check(sharp[bits] == bits.bit_count(), "sharp reversal count")
    for bits, count in counts.items():
        for k in range(8):
            change = bits ^ (1 << k)
            check(abs(count-counts[change]) <= 1, "rank-one sensitivity")
            check(abs(sharp[bits]-sharp[change]) == 1, "sharp sensitivity")
        for exposed in (0, 15, 17, 31):
            reverse = bits ^ (255-exposed)
            bound = 8-exposed.bit_count()
            check(count+counts[reverse] >= bound, "reversal inequality")
            check(sharp[bits]+sharp[reverse] == bound+2*(bits & exposed).bit_count(),
                  "sharp reversal with exposure")
    q = Q(4, 3)
    weighted = {x: x.bit_count()+2*(x & 1) for x in counts}
    for f, first in ((counts, 1), (sharp, 1), (weighted, 3)):
        factor = (1+q)**2/(4*q)
        upper = factor**7*(1+q**first)**2/(4*q**first)
        moments = sum(q**y for y in f.values())*sum(q**(-y) for y in f.values())/256**2
        check(moments <= upper, "opposite moments")
        if f is not counts:
            check(moments == upper, "sharp product for additive functions")
        pair = min(y+f[255-x] for x, y in f.items())
        for m in range(1+pair//2):
            mass = Q(sum(y <= m for y in f.values()), 256)
            check(q**(pair-2*m)*mass**2 <= moments, "reflected tails")
    print("  All 4,096 one-sign comparisons and 2,048 reversal bounds by rational inertia")


def records():
    # One independent variable per block in a switched 8 by 8 matrix.
    # Test the distance multiplier and the Hamming-ball calculation about
    # every centre. Reuse precomputed row masks to compare all 65,536 pairs.
    matrices = []
    a, b = local_order(2), paley(3)
    for x in range(256):
        matrix = switched(a, b, [1-2*((x >> j) & 1) for j in range(8)])
        matrices.append(sum((t == 1) << (8*i+j) for i, row in enumerate(matrix)
                            for j, t in enumerate(row)))
    for x, left in enumerate(matrices):
        moment = ball = 0
        for y, right in enumerate(matrices):
            flips = (x ^ y).bit_count()
            check((left ^ right).bit_count() == 8*flips, "disjoint bit areas")
            moment += 1 << (8-flips)
            ball += flips <= 1
        check(moment == 3**8 and ball == 9, "exact binary ball")
    # Two distinct signed permutations assigned to the same observations.
    # Every unequal label must pay at least a quarter of the sample size.
    labels = [tuple(s*t for t in row) for row in b for s in (-1, 1)]
    for x, y, obs in product(labels, labels, product((-1, 1), repeat=4)):
        cost = sum((p != t)+(q != t) for p, q, t in zip(x, y, obs, strict=True))
        check(x == y or cost >= 1, "two assignments with a common sample")
    print("  All 65,536 pairs of switched matrices and all 1,024 signed row comparisons")


def budgets():
    # m/(4m+16) > beta with gamma=(1-beta)/2. Test the order
    # comparisons at the two limiting values of beta.
    for m in (10, 12, 16, 30, 100):
        M = 4*m+16
        for beta in (Q(0), Q(m, M)):
            gamma = (1-beta)/2
            check(gamma > Q(3, 8) and gamma > Q(1, 4)+Q(3, 2*M), "common order")
            length = gamma-Q(2, M)
            check(length > Q(3*m+6, 2*M), "enlarged margin")
            check(Q(2, M)+2*length-(1-Q(2, M)) == -beta, "outer cost")
            check(2*gamma+1 == 2-beta, "squared lower bound")

    tau = Q(1, 1000)
    extra = 1+tau**4
    side = 1-(1/tau-1)*tau**4
    corner = 1+(1/tau-1)**2*tau**4
    check(0 < side < 1 < extra < corner < 2, "positive cell sizes")
    check((1-tau)*extra + tau*side == (1-tau)*side + tau*corner == 1, "margins")

    # An explicit witness for the numerical comparisons after taking
    # n sufficiently large. None of the tests asserts a finite onset.
    eps = Q(1, 10**20)
    sample = Q(4097*10, 1)/tau**3  # a_0 h_0 <= sample * k log n.
    check(eps < tau and 10*(eps+eps**2)/tau**2 < Q(1, 16)**2, "bias")
    check(tau**3/(128*12*eps) > 4, "column union bound")
    check(Q(64*4, 4096) == Q(1, 16), "one batch")
    check(3*sample*eps < tau, "exposed row fraction")
    check(1-9*tau > Q(2, 3)+Q(1, 4), "rank reversal gap")
    check(Q(49, 48)**8 < Q(4, 3)*Q(99, 100)**8, "one-guess probability")
    # Per change allow n^4 symbols for sample position, column,
    # value and padding. Per sampled index allow n choices.
    check((1+8*4)*sample*eps**2 < Q(1, 200), "all guess costs")
    check(Q(1, 3)-12*tau-Q(1, 16) > Q(1, 4), "transferred count")
    check(Q(1, 4)*(Q(1, 2)-Q(1, 4))**2 == Q(1, 64), "exceptional diagonal loss")
    check(Q(1, 4)*Q(1, 2)**2 == Q(1, 16), "Gram bound")
    check(4*eps/4 == eps and 3*Q(4, 3)/64 == Q(1, 16), "determinant cutoff")
    for i in range(129):
        rho = Q(i, 256)
        loss = Q(1, 4)*(Q(1, 2)-rho)**2
        check(loss == (1-2*rho)**2/16 and 0 <= loss <= Q(1, 16), "diagonal ceiling")
    for k in (Q(1), Q(11, 10), Q(57, 8), Q(100001, 1000)):
        cap = Q(101)
        batch = -(-(4096*cap/tau**3)//1)
        check(k <= cap and 64*4*k/(tau**3*batch) <= Q(1, 16), "common batch size")
    theta = Q(1, 10000)
    check(2*32+2 == 66 and 66*theta < (1-3*tau)/8, "common records")
    check(Q(3, 2)*Q(8, 9)**4 == Q(2048, 2187), "sampled line moment")
    check(500*(1-Q(2048, 2187)) > 2 and 2*Q(9, 10)**8 < 1, "union and ball bounds")
    check(Q(3, 4)/Q(9, 10) == Q(5, 6), "exponential base")
    check(Q(1, 5) <= Q(2, 5)/2 and Q(3, 4)-1+Q(1, 8) < 0, "short rows")
    print("  Outer margins, prediction costs, entropy, rank and real budgets")


def main():
    switches()
    common_rectangle()
    prediction()
    erasure()
    reversal()
    records()
    budgets()
    print("Distance checks passed")


if __name__ == "__main__":
    main()
