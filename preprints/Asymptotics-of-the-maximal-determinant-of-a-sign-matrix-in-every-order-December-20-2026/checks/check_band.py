"""Hadamard-order thresholds, transport inequality, and the five determinant values."""

from fractions import Fraction as F
from itertools import product

from check_seeds import check, determinant, dot, skew, walsh


def thresholds():
    # The worst reciprocal or square-root endpoints occur at n = 1024.
    n, u = 1024, F(2, 15)
    check(u*u/(2*(1+2*u/3)) > F(8, n-4), "initial log estimate")
    check(F(16*n, n-4)*(1+2*u/3) <= F(35, 2), "Gram estimate")
    check(8*3*(n-3) > 35*n//2 and 16*(n+4) < 35*n//2, "two product classes")
    e, t = F(33*n, 32), F(n, 30)
    check(e <= t*t and 14*(e+4*t) < 17*n, "cyclic triangle contradiction")
    check(3*F(17, 14)-2 < 2, "integral support")
    check(4-F(8, 3)*F(35, 32) == F(13, 12) and F(192, 13) < F(n, 32),
          "cubic trace forces the triangle-free range")
    d2 = 1-F(4, n)+F(8, n*n)
    check(F(35, 2)*n-16*(n-2) < 3*n and 4*n-8-3 >= 3*n, "sheared row length")
    check(F(1, 2)-u/3 == F(41, 90) and 39 < 96*(F(41, 90)-F(2, n)),
          "ordinary-block error")
    check(d2*d2 > (1-F(4, n))**2, "distinct two-change values")
    check(all(4*h**h < n*4**(h-1) for h in (4, 5, 6)), "projection denominator")
    check((n-6)**2+81 < n*n-9*n,
          "distance to the closer completion")
    check(24*(n-3) > 16*(n+4) and 6*n > 4*(n+4), "one exceptional row")
    check((F(35, 2)*n-8*(n-1))/32 <= F(3, 10)*n, "ordinary edge bound")
    check(4*(F(2, 5)*n-1)-(1+2*u)*n > u*n, "at most one neighbor of leaves")
    check(2*(F(7, 10)*n-2) > (1+u)*n, "no remaining leaves or degree two")
    check(((1-u-F(4, 5))*n-1)**2 > F(3, 5)*n, "support contradiction")
    check(8*n < 16*(n-4), "new logarithmic cutoff includes the two-flip values")
    for a, b, c, d in product((-1, 1), repeat=4):
        check(abs((a+b)*c+(b-a)*d) == 2, "signed four-term inequality")


def defects(h):
    n = len(h)
    return [[dot(row, other)-n*(i == j) for j, other in enumerate(h)]
            for i, row in enumerate(h)]


def energy(r):
    return sum(dot(row, row) for row in r)


def uniform(h):
    r, c = defects(h), defects(list(zip(*h)))
    n = len(h)
    check(all(x % 4 == 0 for row in r+c for x in row) and energy(r) % 64 == 0,
          "uniform product lattice")
    ah = [[dot(row, col) for col in zip(*h)] for row in r]
    check(ah == [[dot(row, col) for col in c] for row in h], "two-sided transport")
    cube = sum(x*dot(row, other) for row in r for x, other in zip(row, r))
    check(energy(ah) == n*energy(r)+cube, "trace identity")
    check(energy(ah)*16 <= energy(r)**2, "integral transport inequality")


def patterns():
    for mask in range(512):
        h = [[1-2*((mask >> (3*i+j)) & 1) for j in range(3)] for i in range(3)]
        for row in h:
            row.append(row[0]*row[1]*row[2])
        h.append([a*b*c for a, b, c in zip(*h)])
        uniform(h)

    for n in (8, 16, 32):
        h = [[walsh(i, j) for j in range(n)] for i in range(n)]
        base = determinant(h)
        check(base**2 == n**n, "Hadamard baseline")
        for i, j in ((None, None), (0, 1), (1, 0), (1, 1), (1, 2)):
            x = [r[:] for r in h]
            x[0][0] = -x[0][0]
            if i is None:
                numerator = n*(n-2)
            else:
                x[i][j] = -x[i][j]
                numerator = (n-2)**2-4*h[0][0]*h[i][0]*h[0][j]*h[i][j]
            check(determinant(x)*n*n == numerator*base, "one- or two-entry update")
            q = energy(defects(x))
            check(q in (8*(n-1), 16*(n-2), 16*n), "energy of a reversal")


def interaction(base, changes, hadamard):
    h = [row[:] for row in base]
    d = [[0]*len(row) for row in base]
    for i, a in changes:
        d[i][a] = base[i][a]
        h[i][a] *= -1
    k = len(changes)
    pairs = sum(d[i][a]*d[j][b]*(h[j][a]*h[i][b]-2*d[j][a]*d[i][b]) == 1
                for i, a in changes for j, b in changes)
    cost = sum((dot(x, y)-dot(u, v))**2 for x, u in zip(h, base) for y, v in zip(h, base))
    mass = sum(dot(row, other)**2 for row in d for other in base)
    check(cost == 8*mass-8*k*k+16*pairs, "pairwise sign-change identity")
    if hadamard:
        n = len(base)
        check(mass == n*k and 8*k*(n-k) <= cost <= 8*k*(n+k-2), "Gram error interval")
    return pairs


def switch_bounds():
    for m, n in ((4, 4), (2, 5), (5, 2)):
        base = [[walsh(i, a) for a in range(n)] for i in range(m)]
        cells = list(product(range(m), range(n)))
        for mask in range(1 << (m*n)):
            changes = [p for bit, p in enumerate(cells) if (mask >> bit) & 1]
            interaction(base, changes, m == n)
    base = [[walsh(i, a) for a in range(16)] for i in range(16)]
    for k in range(5):
        check(interaction(base, [(0, a) for a in range(k)], True) == 0, "lower equality")
        check(interaction(base, [(4*i, i) for i in range(k)], True) == k*(k-1), "upper equality")


def weighing():
    for m in (2, 4, 8, 16):
        n = 4*m
        l = skew(m)
        h = [[walsh(i, j) for j in range(m)] for i in range(m)]
        d = [[(-1)**(i % 2)*x for x in reversed(row)] for i, row in enumerate(reversed(l))]
        eye = [[int(i == j) for j in range(m)] for i in range(m)]
        p = [a+b for a, b in zip(eye, h)] + [[-x for x in b]+a for a, b in zip(eye, zip(*h))]
        t = [a+[0]*m for a in l] + [[0]*m+a for a in d]
        for mat, target in ((p, m+1), (t, m-1)):
            check(all(dot(a, b) == target*(i == j) for i, a in enumerate(mat)
                      for j, b in enumerate(mat)), "weighing pair")
        mat = [[x+y for x, y in zip(a, b)] + [x-y for x, y in zip(a, b)]
               for a, b in zip(p, t)]
        mat += [r[2*m:]+r[:2*m] for r in mat]
        check(all(abs(x) == 1 for row in mat for x in row), "complementary support")
        uniform(mat)
        check(energy(defects(mat)) == 16*n, "matching equality")
        check(abs(determinant(mat)) == (n*n-16)**m, "matching determinant")
        check(1-F(4, n) < (1-F(16, n*n))**m < 1-F(4, n)+F(8, n*n), "ordering")


def main():
    thresholds()
    patterns()
    switch_bounds()
    weighing()
    print("Triangle estimate, Gram lattice, mixed cases, sign changes and weighing pairs passed")


if __name__ == "__main__":
    main()
