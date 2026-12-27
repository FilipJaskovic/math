"""Sign rows in the span of ten orthogonal signs. All tests use exact integers or rationals."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

# Absolute numerators, in descending order, without trailing zeros.
# The denominator is the Euclidean length. This table is an OUTPUT checked below.
SHAPES = tuple(tuple(map(int, s)) for s in """
1 1111 111111111 211111 2211111111 2221111 31111111
2222211111 32221111 4111111111 3222222111 33222211 333211111
422221111 433222111 4333111111 5222221111 443322211 4442221111
5333221111 5433331111 5443222111 6333222211 5543332111 5544222211
6443322211 7333222222 6544332211 6554442211 6644433211 6654332221
7544333311 7665443221 8665543321
""".split())


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def cut(vertex):
    """First height at which rounding, with one parity correction, cuts this vertex."""
    *a, q = vertex
    assert dot(a, a) > q*q
    for h in range(1, q+1):
        b = [(2*h*x+q)//(2*q) for x in a]
        if (sum(b)+h) % 2 == 0:
            _, i = max((abs(h*x-q*y), j) for j, (x, y) in enumerate(zip(a, b)))
            b[i] += 1 if h*a[i] > q*b[i] else -1
            b = sorted(map(abs, b), reverse=True)
        assert (sum(b)+h) % 2 == 1
        rhs = (dot(b, b)+h*h-1)//2
        if h*dot(a, b) > q*rhs:
            return tuple(-h*x for x in b)+(rhs,)
    raise AssertionError(vertex)


def clip(vertices, normal, index):
    """Keep normal.v >= 0. Masks list the tight inequalities at each vertex."""
    points = [(v, mask, dot(v, normal)) for v, mask in vertices.items()]
    minus = [(v, mask, -t) for v, mask, t in points if t < 0]
    plus = [(v, mask, t) for v, mask, t in points if t > 0]
    active = [0]*index
    for j, (_, mask, _) in enumerate(points):
        while mask:
            bit = mask & -mask
            active[bit.bit_length()-1] |= 1 << j
            mask -= bit
    new_bit = 1 << index
    result = {v: mask if t else mask | new_bit for v, mask, t in points if t >= 0}
    all_points = (1 << len(vertices))-1
    for x, u, h in minus:
        for y, v, t in plus:
            common = u & v
            if common.bit_count() < len(normal)-2:
                continue
            # The smallest common face is an edge iff it has only these two vertices.
            face = all_points
            bits = common
            while bits and face.bit_count() > 2:
                bit = bits & -bits
                face &= active[bit.bit_length()-1]
                bits -= bit
            if face.bit_count() != 2:
                continue
            a = tuple(t*i+h*j for i, j in zip(x, y))
            g = gcd(*a)
            z = tuple(i//g for i in a)
            assert z not in result and dot(z, normal) == 0
            result[z] = common | new_bit
    return result


def corners(d):
    # Homogeneous coordinates in the simplex 1 >= x_1 >= ... >= x_d >= 0.
    vertices = {(1,)*i+(0,)*(d-i)+(1,): (1 << (d+1))-1-(1 << i) for i in range(d+1)}
    count = 0
    while True:
        worst, radius = None, 1
        for v in vertices:
            t = dot(v[:-1], v[:-1])
            if t > v[-1]**2 and (Fraction(t, v[-1]**2), v) > (radius, worst):
                worst, radius = v, Fraction(t, v[-1]**2)
        if worst is None:
            break
        vertices = clip(vertices, cut(worst), d+1+count)
        count += 1
    boundary = [(v[-1], v[:-1]) for v in vertices if dot(v[:-1], v[:-1]) == v[-1]**2]
    print(count, "cuts,", len(vertices), "vertices,", len(boundary), "on the sphere")
    assert (count, len(vertices), len(boundary)) == (47, 18667, 37)
    return sorted(boundary)


def moments(q, a):
    """Test the class-sum second moments, returning a distribution if consistent."""
    labels = sorted(set(a)-{0})
    m = [a.count(i) for i in labels]
    sums = [z for z in product(*(range(-i, i+1, 2) for i in m)) if dot(z, labels) == q]
    basis = {}
    for i, n in enumerate(m):
        for j in range(i+1):
            row = [Fraction(z[i]*z[j]) for z in sums]+[Fraction(n if i == j else 0)]
            for k in range(len(row)):
                t = row[k]
                if not t:
                    continue
                if k == len(sums):
                    return None
                if k not in basis:
                    basis[k] = [x/t for x in row]
                    break
                row = [x-t*y for x, y in zip(row, basis[k])]
    weights = [Fraction(0)]*len(sums)
    for k in sorted(basis, reverse=True):
        weights[k] = basis[k][-1]-dot(weights, basis[k][:-1])
    assert sum(weights) == 1 and min(weights) >= 0
    for i, n in enumerate(m):
        for j in range(i+1):
            assert sum(t*z[i]*z[j] for t, z in zip(weights, sums)) == (n if i == j else 0)
    return weights


if __name__ == "__main__":
    good, excluded = [], []
    for q, a in corners(10):
        assert gcd(*a) == 1 and q == isqrt(dot(a, a))
        if moments(q, a) is None:
            excluded.append(q)
        else:
            good.append(tuple(x for x in a if x))
    assert tuple(good) == SHAPES and excluded == [20, 24, 35]
    print(len(good), "attained patterns. Inconsistent moments at denominators", *excluded)
    print("counts through dimensions 1 to 10", [sum(len(x) <= d for x in good) for d in range(1, 11)])
