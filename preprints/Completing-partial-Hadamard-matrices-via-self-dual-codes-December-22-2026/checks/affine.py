"""Two direct path checks and the exceptional sets of affine directions."""

from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")


def small_flags():
    """Over F5 try every coefficient list on the stated generators."""
    points = list(product(range(3), repeat=2))
    letters = {1: (1, 0), 3: (0, 1), 4: (-1, 0), 2: (0, -1)}

    def generator(p):
        return tuple((a - 1) % 5 for a in (
            -1 if p == q else 3 if p[0] == q[0] or p[1] == q[1] else -3
            for q in points))

    rows = [generator(p) for p in points]
    end = {tuple((x + 1) % 5 for x in v) for v in rows}
    assert len(end) == 9

    def counted(basis):
        result = set()
        for coefficients in product(range(5), repeat=len(basis)):
            u = tuple((1 + sum(c * b[i] for c, b in zip(coefficients, basis))) % 5
                      for i in range(9))
            if 0 in u:
                continue
            A, B = zip(*(letters[x] for x in u))
            if sum(A) != -1 or sum(B):
                continue
            v = [a - 3 * b for a, b in zip(A, B)]
            if all(sum(x * y for x, y in zip(v, b)) % 5 == 0 for b in basis):
                result.add(u)
        return result

    for swap in (False, True):
        basis = rows[:4]
        if swap:
            basis[2] = tuple(x - y for x, y in zip(basis[2], basis[3]))
        sets = [counted(basis[:i]) for i in range(5)]
        assert all(a <= b for a, b in zip(sets, sets[1:]))
        assert sets[-1] == end
        counts = [2 + 2 * len(s) for s in sets]
        assert counts == [2, 4, 6, 6 if swap else 8, 20]
        print("Width 20, paired path", counts)


def lines(r):
    """Use a+3b for a+b*i in F9. The last direction is vertical."""
    def value(x, s, t):
        if r == 9:
            a, b, c, d = x % 3, x // 3, s % 3, s // 3
            return (a*c - b*d + t % 3) % 3 + 3*((a*d + b*c + t // 3) % 3)
        return (x*s + t) % r

    field = range(r)
    result = [[[x*r + value(x, s, t) for x in field] for t in field]
              for s in field]
    result.append([[x*r + y for y in field] for x in field])
    return result


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def matchings(r):
    """Normalize a marked point of X and its mate in the first direction.

    Opposite colors must be joined in D, equal colors outside D. Choose
    the rest of Y on lines through the origin. Then X minus the origin
    must be a set of pairwise compatible common neighbors of Y.
    """
    k = (r + 1) // 2
    points = range(r*r)
    plane = lines(r)
    other = [[0] * len(points) for _ in plane]
    for s, family in enumerate(plane):
        for line in family:
            mask = sum(1 << x for x in line)
            for x in line:
                other[s][x] = mask ^ (1 << x)
    assert all(sum(o[x] for o in other) == (1 << len(points)) - 1 - (1 << x)
               for x in points)

    def count(dirs):
        neighbors = [sum(other[s][x] for s in dirs) for x in points]

        def fill_x(pool, need):
            if not need:
                return 1
            total = 0
            while pool.bit_count() >= need:
                bit = pool & -pool
                pool -= bit
                total += fill_x(pool & ~neighbors[bit.bit_length() - 1], need - 1)
            return total

        def fill_y(j, available, pool):
            if j == k:
                return fill_x(pool, k - 1)
            return sum(fill_y(j + 1, available & ~neighbors[t], pool & neighbors[t])
                       for t in bits(available & other[dirs[j]][0]))

        mate = plane[dirs[0]][0][1]
        return fill_y(1, neighbors[0] & ~neighbors[mate],
                      neighbors[mate] & ~neighbors[0] & ~1)

    data = Counter(count(d) for d in combinations(range(r + 1), k))
    assert data == {
        3: {2: 6}, 5: {3: 20}, 7: {0: 28, 4: 42},
        9: {5: 72, 10: 180}, 11: {0: 814, 6: 110},
    }[r]
    print("Field", r, "normalized matchings per direction set", sorted(data.items()))


def exceptional():
    x = (0, 1, 3, 4, 5)
    X = {9*a + b for a, b in zip(x, (0, 4, 1, 6, 3))}
    Y = {9*a + b for a, b in zip(x, (1, 3, 6, 4, 0))}
    plane = lines(9)
    assert X.isdisjoint(Y)
    assert [s for s, family in enumerate(plane)
            if all(len(X.intersection(l)) == len(Y.intersection(l)) for l in family)
            ] == [0, 1, 2, 3, 9]
    assert len(X.intersection(plane[4][0])) == 3


if __name__ == "__main__":
    small_flags()
    exceptional()
    for order in (3, 5, 7, 9, 11):
        matchings(order)
