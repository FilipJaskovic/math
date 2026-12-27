"""Finite case distinctions in the Barba gap proof, with rational enclosures."""

from fractions import Fraction as F
from itertools import product
from math import isqrt

from check_seeds import check, design, determinant, dot, skew


def lo(x):
    """Lower endpoint of a rational interval of width 10^-12 for sqrt(x)."""
    return F(isqrt((x * 10**24) // 1), 10**12)


def hi(x):
    return lo(x) + F(1, 10**12)


root = lo(2)
c = root-1
C = hi(2)-1


def weight(d):
    return hi((1+d)/(1-d))


def g(d):
    return weight(d)-4*d


def exceptions():
    # Concavity at the two endpoints of the weight test.
    d = F(1, 5)
    check((12-8*d)*(1-d) == 4*(12*d-8*d*d) == F(208, 25) > 8,
          "gap in the weights and at most three heavy rows")
    check((8-12*d+8*d*d)/6 < 1, "clearing the residual error")
    # Integrality on either possible support and the diagonal equation.
    signs = list(product((-1, 1), repeat=3))
    for parity in (-1, 1):
        frame = [(1, *w) for w in signs if w[0]*w[1]*w[2] == parity]
        check(all(dot(x, y) == 4*(x == y) for x, y in product(frame, repeat=2)),
              "parity frame")
        possible = []
        for b, *h in product(range(-6, 5), range(-2, 3), range(-2, 3), range(-2, 3)):
            # 2 cost = 2||h||^2+(b+1)^2-1. The box includes all cases up to eight.
            cost = 2*dot(h, h)+b*b+2*b
            if cost > 16 or not (b or any(h)) or any(dot(row, (b, *h)) % 4 for row in frame):
                continue
            for w in signs:
                if dot(h, h)-2*dot(w, h) == 2*b+b*b:
                    possible.append((cost, b, tuple(h), w))
        check(possible and all(cost >= 8 for cost, *_ in possible), "minimum cost four")
        # At most two occupied lines on each side since every cost is >= 4.
        kinds = set()
        for cost, b, h, w in possible:
            if h[2]:
                continue
            changed = [i for i, t in enumerate(h) if t]
            if cost == 8 and b == -2 and len(changed) == 1:
                kind = "one"
            elif cost == 16 and b == 0 and len(changed) == 2:
                kind = "two"
            else:
                check(cost == 16 and b == 2 and len(changed) == 1, "single spike")
                kind = "spike"
            for i in changed:
                check(h[i] == 2*w[i]*(-1 if kind == "spike" else 1), kind)
            kinds.add(kind)
        check(kinds == {"one", "two", "spike"}, "exceptional alternatives")
    check(3*(1-F(7, 8)) < F(1, 2), "intersection for a length-three walk")


def dimension():
    # r >= 8. The two tangents (a=0,3) dominate the concave differences.
    u, p, a = hi(2), hi(F(1, 6)), F(1, 3)
    check(p < c and hi(F(1, 3)) < 2*c/u, "pair maximum and monotonicity")
    for j, value, slope in ((0, "-.019", "0"), (3, "-.055", "-.027")):
        v = (8+2*j)*p - (8-2*j)*c/u - 4*j*c - 2*root*a + hi(2)*C*C*j
        s = (8+2*j)*lo(F(1, 6))/(2*(1+a)) + (8-2*j)*c/u/(1-a*a)-2*hi(2)
        check(v < F(value) and s > F(slope) and F(value)-F(slope)*a < 0,
              "tangent at one third")
    # r = 6. Locations for the dominant entries of the two order-three blocks.
    from itertools import permutations
    for f, g0 in product(permutations(range(3)), repeat=2):
        if any(f[i] == g0[i] for i in range(3)):
            continue
        for i in range(3):
            j = f.index(3-f[i]-g0[i])
            check(g0[j] == f[i] and f[j] != g0[i], "orthogonality positions")
    for t in (F(0), F(1, 4)):
        check(9*(F(1, 8)+3*t/2) > 49*t*t, "concave quadratic on [0,1/4]")
    # r = 4. Rationalization controls the two rotations uniformly.
    m = 1/(2*(1+lo(F(8, 9))))
    check(m/9 < F(".17")**2 and 2*m/(1+lo(1-m/9)) < F(".52")**2,
          "entry and operator bounds")
    # Every rounded matrix is a normalized Hadamard matrix commuting with
    # the partner permutation. For a signed unit vector the exact action
    # test gives the possible square differences, including zero.
    offsets = set()
    for col, signs in product(range(2), product((-1, 1), repeat=4)):
        h = [[signs[i//2] if (i//2)^(j//2) == col else
              (-1)**(i+j)*signs[2+i//2] for j in range(4)] for i in range(4)]
        check(all(dot(h[i], h[j]) == 4*(i == j) and h[i][j] == h[i^1][j^1]
                  for i, j in product(range(4), repeat=2)), "rounded map")
        for q in product((-1, 0, 1), repeat=4):
            w = tuple(-F(dot(row, q), 2) for row in h)
            if not any(w) or any(t not in (-1, 0, 1) for t in w):
                continue
            lam = sum(q[i]*q[i^1] for i in range(4))
            check(lam == sum(w[i]*w[i^1] for i in range(4)) and
                  abs(lam) <= dot(w, w) == dot(q, q), "signed products")
            if lam <= 0:
                offsets.add(-4*lam)
    check(offsets == {0, 8, 16}, "nonpositive offsets at equality")


def offsets():
    u, p = hi(2), hi(F(1, 3))
    a, b = hi(u), lo(root)
    check(2*lo(F(4, 3))/2 >= 1+F(".46")/3 and
          min((1+F(".46")*t)/2-C*(1+t) for t in (F(0), F(1, 3))) > 0,
          "the bound at modulus one dominates a single coordinate")
    check(3*p < 3*root*c and 8*p-11*c/u-4*c < 0, "pairs with large products")
    check(a+1/b < F("2.031") and a-1/a < F(".349"), "paired sizes")
    check(2/a+b > F("2.87") and 2*a+1/b < F("3.22"), "moduli two and one")
    check(2*(c*root-p) > F(".016") and F(".17")*F("3.22")+F("2.031") < F("2.87")
          and F(".17")*F("3.22") < 2*(root-p) and 2*F(".016") > F(".031"),
          "contradiction for product sum of modulus three")
    for t in (F(0), F(1, 3)):
        check(10*(F(1, 2)+t/4)-11*c/u-6*c < 2*root*t, "large product")
    d = F(1, 3)
    check(7*p-5*c/u-4*c < 2*root*d and
          7*lo(F(1, 3))/(2*(1+d))+5*c/u/(1-d*d) > 2*hi(2),
          "zero product with a large entry")
    d = F(".30")
    u, ell = weight(d), lo((1+d)/(1-d))
    p = hi((1+d)/4)
    check(8*p-c*(5/u+ell+4)-2*root*d < -F(".028") and
          4*lo((1+d)/4)/(1+d)+c*(5/u-u)/(1-d*d)-2*hi(2) > -F(".025") and
          4*p/(1+d)+C*(5/ell-ell)/(1-d*d)-2*root < 0 and
          F(".025")*d < F(".028"), "tangent for product of modulus two")


def matching():
    d, p, u = F(".11"), F(".527"), F("1.117")
    check(weight(d) < u and hi((1+d)/4) < p and hi(u)-1 < F(".55")*d,
          "small excess")
    check(2*(F(".52")*d*hi(u)+hi(u)-1) < lo(2/u)-p*hi(u)-F(1, 2) and
          F("2.2")+F("1.04")*hi(u) < F("3.31") and F("3.31")**2*d < 2*root,
          "half-integer test and norm bound")
    check(g(d) < 4*c*c and hi(2)*9/8 < 4, "positive square difference")
    u, p, t, b = hi(2), hi(F(1, 3)), F(".17"), F("2.031")
    check(2*(root-p) > F("1.67") and hi(u)+t*b < F("1.54"), "paired signs")
    check(lo(2/u)-p*hi(u) > F(1, 2) > (F(".349")+t*b)/2 and
          lo(2/u) > b*p and lo(1-t*t)/hi(u) > t*b, "signs on matched pairs")
    d = F(".26")
    p, u = hi((1+d)/4), weight(d)
    check(3*(p-c/u) < 2*root*d and
          3*(p/(2*(1+d))+C*hi((1-d)/(1+d))/(1-d*d)) < 2*root and
          p*(u+3*p/root) < root, "singleton exclusion")
    low = lo(F(8, 9))
    check(2/(low*(1+low)) < F("1.1")**2 and
          hi(2)*(F("1.1")+F(".52")*b) < F("3.06") and F("3.06")**2/3 < 4*root,
          "matched differences")


def boundary():
    check(8-4*C-4*C*C > 0 and 2*C < 1, "positive first correction")
    # Constant margins. If E=N, every active part has the same even size a
    # and 2a^2 divides 4a. At a=2 the margin bound is already impossible.
    check([a for a in range(2, 6, 2) if 4*a % (2*a*a) == 0] == [2], "active size")
    for n in (16, 24, 48, 112, 480, 1024, 65536):
        v, r, b = n+1, 2*n+1, n//2
        check(r*b > (v-b)*(n+b), "margin bound")
        check(8*v*(n+4) > 8*v*n+16*v/(1-F(4, n)), "next cost exceeds log cutoff")
        for lam in (0, -2, -4):
            k = lo(r-4*lam)
            for t, cross in product((1, 9, 17), (-n, 0, n)):
                # H denotes the possibly nonsquare root of N. The identity
                # is valid in Q[H]/(H^2-N). Compare both coefficients.
                u = n*lam+4*t-4*lam**2
                actual = (k*k*lam+2*k*cross+u, 0)
                recovered = ((k*k+n)*lam+4*(t-lam**2)+2*k*cross,
                             -2*k*lam-4*k*(t-lam**2)/n+k*(u+n*lam)/n)
                check(recovered == actual, "linear term cancels")


def nine_values():
    # Build a regular matrix independently of the inverse formula. Test
    # all sign patterns of the selected two-by-two submatrix, with both
    # possible coincidences of coordinates as well.
    v, n, k = 25, 24, 7
    h, d = F(1, k), 1-F(4, n)
    entry = design(skew(4))
    a = [[entry(i, j) for j in range(v)] for i in range(v)]
    det0 = determinant(a)
    check(det0**2 == k*k*n**n and all(sum(x) == k for x in a), "regular baseline")
    expected = [1, 1-2*(1-h)/n, 1-2*(1+h)/n]
    expected += [d+4*h/n+F(t, n*n) for t in (8*(1-h), 0, -16*h)]
    expected += [d+F(t, n*n) for t in (8*(1+h), 8*(1-h), 0)]
    check(expected == sorted(set(expected), reverse=True), "nine distinct ordered values")
    patterns = {}
    seen = {F(1)}
    for j in range(v):
        b = [row[:] for row in a]
        b[0][j] *= -1
        check(F(determinant(b), det0) == 1-2*(1-a[0][j]*h)/n, "one change")
        seen.add(1-2*(1-a[0][j]*h)/n)
        for i, t in product((0, 1), range(v)):
            if (i, t) == (0, j):
                continue
            e, f, u, w = a[0][j], a[i][t], a[0][t], a[i][j]
            key = e, f, u, w, i == 0, t == j
            if key in patterns:
                continue
            b[i][t] *= -1
            actual = F(determinant(b), det0)
            b[i][t] *= -1
            formula = d+2*h*(e+f)/n+4*(1-e*f*u*w+h*(e*f*(u+w)-e-f))/(n*n)
            check(actual == formula > 0, "two changes including a repeated line")
            patterns[key] = actual
            if actual >= d:
                seen.add(actual)
    check(len(patterns) == 16+4+4 and sorted(seen, reverse=True) == expected,
          "complete sign pattern coverage")


def main():
    exceptions()
    dimension()
    offsets()
    matching()
    boundary()
    nine_values()
    print("Barba corrections, offsets 8 and 16, boundary inequalities and all nine values passed")


if __name__ == "__main__":
    main()
