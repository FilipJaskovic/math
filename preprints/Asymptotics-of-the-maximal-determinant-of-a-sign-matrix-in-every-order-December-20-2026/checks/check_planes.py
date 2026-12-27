"""Signed cyclic shifts, complementary supports and the full F_5 plane lift."""

from itertools import product

from check_binary import singular_list
from check_seeds import check, dot, walsh


def plane(q):
    """Powers of a generator of F_q[sqrt(d)] in two base-field coordinates."""
    squares = {i*i % q for i in range(1, q)}
    d = next(k for k in range(2, q) if k not in squares)
    for a, b in product(range(q), repeat=2):
        x, y = 1, 0
        points = []
        for _ in range(q*q-1):
            points.append((x, y))
            x, y = (a*x + d*b*y) % q, (b*x + a*y) % q
            if (x, y) in ((1, 0), (0, 0)):
                break
        if len(points) == q*q-1:
            check(len(set(points)) == len(points), "generator")
            check(points[q+1][1] == 0 and points[q+1][0] not in squares, "norm")
            return points, squares
    raise AssertionError("no generator found")


def bracket(u, v, q):
    return (u[0]*v[1]-u[1]*v[0]) % q


def extension(p):
    """F_{p^2} in base p, then a second quadratic extension for its plane."""
    d = next(k for k in range(2, p) if k not in {i*i % p for i in range(1, p)})
    q = p*p

    def add(a, b):
        return (a % p+b % p) % p+p*((a//p+b//p) % p)

    def mul(a, b):
        x, y = a % p, a//p
        z, t = b % p, b//p
        return (x*z+d*y*t) % p+p*((x*t+y*z) % p)

    def pairing(x, y):
        return 2*(mul(x[0], y[1])-mul(x[1], y[0])) % p

    squares = {mul(x, x) for x in range(1, q)}
    e = next(k for k in range(2, q) if k not in squares)
    for a, b in product(range(q), repeat=2):
        x, y = 1, 0
        points = []
        for _ in range(q*q-1):
            points.append((x, y))
            x, y = add(mul(a, x), mul(e, mul(b, y))), add(mul(b, x), mul(a, y))
            if (x, y) in ((1, 0), (0, 0)):
                break
        if len(points) == q*q-1:
            check(len(set(points)) == len(points), "quadratic base field generator")
            check(points[q+1][1] == 0 and points[q+1][0] not in squares, "norm generator")
            return points, pairing
    raise AssertionError("no generator found")


def positive_case(p, quadratic=False):
    """Compute over the quotient by X^d+1 and the pth cyclotomic polynomial in Y."""
    if quadratic:
        q = p*p
        pts, pairing = extension(p)
    else:
        q = p
        pts, _ = plane(p)

        def pairing(x, y):
            return bracket(x, y, p)

    d = ((q-1) & (1-q))//2
    check(q % 4 == 1 and (q-1)//(2*d) % 2, "order of the scalar character")
    ell = (q+1)//2
    seen = set()
    scalars = {(2*(q-1)*j+(q+1)*k) % len(pts): k
               for j in range(ell) for k in range(q-1)}
    check(len(scalars) == len(pts)//2, "unique decomposition")
    for i in range(2):
        group = [(pts[(i+2*(q-1)*j+(q+1)*k) % len(pts)], k)
                 for j in range(ell) for k in range(q-1)]
        check(len(group) == len({x for x, _ in group}) == len(pts)//2, "orbit size")
        seen.update(x for x, _ in group)
        # One representative per projective line, plus zero. Multiplying
        # the frequency by a scalar permutes the Y powers.
        reference = None
        for j, freq in enumerate(pts[:q+1]+[(0, 0)]):
            coeff = [[0]*p for _ in range(d)]
            for x, k in group:
                coeff[k % d][pairing(freq, x)] += (-1)**(k//d)
            if j == q+1 or j % 2 == i:
                check(all(len(set(row)) == 1 for row in coeff), "transform vanishing")
                continue
            # A norm-one rotation and a scalar take this frequency to the
            # first point in its orbit. Check the predicted signed shift
            # on every raw coefficient, then square just the representative.
            if reference is not None:
                shift = scalars[j-j % 2]
                for a, row in enumerate(coeff):
                    sign = (-1)**((a+shift)//d)
                    check(row == [sign*z for z in reference[(a+shift) % d]],
                          "equivariance of the transform")
                continue
            reference = coeff
            # Multiply by the adjoint, using X^-1 and Y^-1.
            gram = [[0]*p for _ in range(d)]
            nz = [(a, b, x) for a, row in enumerate(coeff) for b, x in enumerate(row) if x]
            for a, b, x in nz:
                for c, e, y in nz:
                    gram[(a-c) % d][(b-e) % p] += (1-2*(a < c))*x*y
            gram[0][0] -= q*q
            check(all(len(set(row)) == 1 for row in gram), "transform scale")
    check(seen == set(pts), "two complementary orbits")


def lift():
    """Compute every entry and both Grams, without Fourier diagonalization.

    The old support comprises the constant frequencies of the binary label.
    On this whole subspace the test input has the same singular square. The
    prime step must confine it to frequency zero of the new plane.
    """
    p = 5
    h, summands, total = singular_list()
    pts, _ = plane(p)
    lines = {}
    for kind, j, k in product(range(2), range(3), range(4)):
        z = pts[(kind+2*(p-1)*j+(p+1)*k) % len(pts)]
        lines[z] = kind, j, k
    check(len(lines) == p*p-1, "all nonzero plane points")
    eps, sigma = (1, -1, 1), (0, 1, -1)
    indices = list(product(range(p), range(p), range(2), range(2), range(2), range(4)))
    n = len(indices)
    rows = [[0]*n for _ in range(4)]
    cols = [[0]*n for _ in range(4)]
    for x, (a, b, y, label, bit, u) in enumerate(indices):
        for x2, (c, d, yp, ell, s, v) in enumerate(indices):
            z = ((a-c) % p, (b-d) % p)
            i = y ^ yp
            base = walsh(bit, s)
            if z == (0, 0) or lines[z][0] == i:
                factor = base*walsh(label ^ ell, i)
                if i == 0:
                    j = None if z == (0, 0) else lines[z][1]
                    values = [factor*(mat[u][v] if j in (None, r)
                                      else sigma[(j-r) % 3]*h[u][v])
                              for r, mat in enumerate(summands)]
                else:
                    sign = -1 if z != (0, 0) and lines[z][1] == 2 else 1
                    values = [sign*factor*sgn*h[u][v] for sgn in eps]
            else:
                k = lines[z][2]
                # Apply the kth power of [[0,-1],[1,0]] on the left.
                rotated = (base, (2*bit-1)*walsh(1-bit, s), -base,
                           (1-2*bit)*walsh(1-bit, s))[k]
                factor = rotated*walsh(label ^ ell, 1-i)
                values = [factor*sgn*h[u][v] for sgn in eps]
            values.append(sum(values))
            for r, val in enumerate(values):
                check(abs(val) == 1, "plane signs and signed sum")
                if val < 0:
                    rows[r][x] |= 1 << x2
                    cols[r][x2] |= 1 << x

    for masks, W in ((rows, total), (cols, list(zip(*total)))):
        defect = [[4*(dot(x, z)-4*(i == j)) for j, z in enumerate(W)]
                  for i, x in enumerate(W)]
        for i, data in enumerate(indices):
            for j in range(i+1):
                other = indices[j]
                same = data[2] == other[2] and data[4] == other[4]
                extra = defect[data[5]][other[5]] if same else 0
                for r, mat in enumerate(masks):
                    gram = n-2*(mat[i] ^ mat[j]).bit_count()
                    check(gram == n*(i == j)+(r == 3)*extra, "plane Gram")


def main():
    for q in (5, 13, 17, 29, 37, 41, 53, 61, 97, 101, 109):
        positive_case(q)
    for p in (3, 5, 7):
        positive_case(p, quadratic=True)
    lift()
    print("Plane transforms at 11 primes and orders 9, 25, 49, and both order-800 Grams passed")


if __name__ == "__main__":
    main()
