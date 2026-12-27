"""Exact finite checks for the cyclic-band construction. Python 3.10+."""

from itertools import product
from math import gcd

VECTORS = ((2, 7), (7, 2), (3, 3))
ISOLATED = (8, 8, 128)
RINGS = (11, 11, 4)
BINS = 450


def pairs(rows, cols):
    return set(product(rows, cols))


def band(rows, starts, width):
    assert len(set(rows)) == len(rows) == len(set(starts)) and width <= len(rows)
    return {(rows[(j + i) % len(rows)], col)
            for j, col in enumerate(starts) for i in range(width)}


def shift(xs, d):
    return xs[d % len(xs):] + xs[:d % len(xs)]


def group(name, i, length):
    return [(name, i % 4, u) for u in range(length)]


def ring(f, t):
    assert f > t >= 1
    covered = []
    whole = set()
    for i in range(4):
        rows = (group("u", i, t) + group("x", i, f - t)
                + group("u", i + 1, t) + group("y", i, f))
        cols = (group("v", i, t) + group("z", i, f)
                + group("v", i + 1, t) + group("w", i, f - t))
        square = pairs(rows, cols)
        whole |= square
        holes = {(x, cols[(j + lag) % len(cols)]) for j, x in enumerate(rows)
                 for lag in range(t)}
        covered.extend(square - holes)
    a = sum((group("u", i, t) + group("x", i, f - t) for i in range(4)), [])
    b = sum((group("z", i, f) for i in range(4)), [])
    c = sum((group("y", i, f) for i in reversed(range(4))), [])
    d = sum((group("v", i + 1, t) + group("w", i, f - t)
             for i in reversed(range(4))), [])
    assert not (set(a) & set(c)) and not (set(b) & set(d))
    # Column y of an upper band starts at y-width+1, in its own coordinates.
    covered.extend(band(a, shift(b, -1), t))
    covered.extend(band(c, shift(d, t-1), t))
    assert len(covered) == len(whole) and set(covered) == whole
    rev = lambda z: list(reversed(z))
    assert band(a, shift(b, -1), t) == band(rev(a), shift(rev(b), t), t)
    assert band(c, shift(d, t-1), t) == band(rev(c), rev(d), t)
    assert holes == band(rev(rows), rev(cols), t)
    column_cuts(rev(b), -t, f, t)
    column_cuts(rev(d), 0, f, t)


def column_cuts(cols, offset, f, t):
    """Check original square membership and target arcs independently."""
    n = len(cols)
    # An arc boundary at each multiple of f. Test every possible part start.
    arcs = {(y - offset - q) % n for y in range(0, n, f) for q in range(t)}
    groups = {y for y in range(n) if cols[y][:2] != cols[y-1][:2]}

    def data(y):
        kind, i, _ = cols[y]
        old = {i, (i-1) % 4} if kind == "v" else {i}
        starts = tuple(((y+offset+q) % n) // f for q in range(t))
        return old, starts

    for y in range(n):
        if y not in arcs | groups:
            assert data(y-1) == data(y)
    if offset == 0:
        # The last V group is also in square zero. Its preceding W group is not.
        assert n-t not in arcs and n-t in groups
        old, before = data(n-t-1)
        new, after = data(n-t)
        assert before == after and 0 not in old and 0 in new


def linear(data, times):
    return tuple(sum(row[i]*v for row, v in zip(data, times, strict=True))
                 for i in range(len(data[0])))


def periods():
    s = tuple(a // 2 + 2*b for a, b in zip(ISOLATED, RINGS))
    m = tuple(-a // 2 + 2*b for a, b in zip(ISOLATED, RINGS))
    assert sum(s) == 124 and linear(VECTORS, s) == (BINS, BINS)
    assert linear([(x*x, x*y, y*y) for x, y in VECTORS], m) == (BINS, 0, BINS)
    assert sum(s) + 2*BINS == 1024 and gcd(*(1+sum(v) for v in VECTORS)) == 1
    # In half-period units 2Z, compare the n,t1,t2 columns independently.
    lengths = []
    for v, a, b in zip(VECTORS, ISOLATED, RINGS, strict=True):
        x, y = v
        lengths.extend([(v, (1, x, y))] * a + [(v, (2, -2*x, -2*y))] * (2*b))
    for i in range(2):
        actual = linear([z for v, z in lengths], [v[i] for v, z in lengths])
        assert actual == (2*BINS, -2*BINS*(i == 0), -2*BINS*(i == 1))

    slopes = VECTORS + ((-2, 0), (0, -2))
    assert all(x*v != y*u for (x, y), (u, v) in product(slopes, repeat=2)
               if (x, y) != (u, v))
    for p in (3, 5, 7, 11, 13):
        for n in range(p):
            valid = [(x, y) for x, y in product(range(p), repeat=2)
                     if all((n+a*x+b*y-1) % p for a, b in VECTORS)
                     and all((2*n-2*t-1) % p for t in (x, y))]
            assert bool(valid) == (p != 3 or n != 1)
    return lengths


def lift():
    for b in (2, 4, 8):
        for s in range(2, b+1):
            counts = [set() for _ in range(2*s)]
            for i,j,flip,sheet in product(range(b), range(b), range(2), range(2)):
                def vertices(copy):
                    return [(sheet ^ copy, c ^ flip, (u + (i,j)[c]) % b)
                            for u in range(s) for c in range(2)]
                row = vertices(0)
                assert len(set(row)) == 2*s and not set(row).intersection(vertices(1))
                for u, pair in enumerate(zip(row, shift(row, 1))):
                    counts[u].add(pair)
            assert all(len(c) == 4*b*b and c == counts[0] for c in counts)


def division(lengths):
    """Sparse subfamily of the admissible assignments, in units of 2**-36."""
    scale = 1 << 36
    B = BINS
    count = 2*B
    # In position 2j+p the two intervals of assigned bins start at j and j+p.
    def seats(v, e, axis):
        j,p = divmod(e,2)
        return [(j+p*axis+h) % B for h in range(v[axis])]
    totals = [[0]*B for _ in range(2)]
    def apply(idx, vec):
        v = lengths[idx][0]
        for e, val in enumerate(vec):
            for axis in (0,1):
                for seat in seats(v,e,axis):
                    totals[axis][seat] += val
    min_leading = scale
    for degree in range(3):
        data = []
        totals = [[0]*B for _ in range(2)]
        for idx,(v,z) in enumerate(lengths):
            u,rem = divmod(z[degree]*(scale//2),count)
            vec = [u+(j < rem) for j in range(count)]
            data.append(vec)
            apply(idx,vec)
        for axis in (0,1):
            # Two neighbouring positions shift exactly one assigned interval by one.
            idx = next(i for i,(v,z) in enumerate(lengths) if v[axis]==7)
            expected = scale*((degree == 0) - (degree == axis+1))
            j = 0
            for _ in range(B-1):
                e, f = (2*j+1,(2*j+2) % count) if axis == 0 else (2*j,2*j+1)
                left = set(seats(lengths[idx][0],e,axis))
                right = set(seats(lengths[idx][0],f,axis))
                nxt = (j+7)%B
                assert left-right == {j} and right-left == {nxt}
                assert seats(lengths[idx][0],e,1-axis) == seats(lengths[idx][0],f,1-axis)
                transfer = totals[axis][j]-expected
                totals[axis][j] -= transfer
                totals[axis][nxt] += transfer
                data[idx][e] -= transfer
                data[idx][f] += transfer
                j = nxt
        totals = [[0]*B for _ in range(2)]
        for idx, vec in enumerate(data):
            assert sum(vec) == lengths[idx][1][degree]*(scale//2)
            if degree == 0:
                min_leading = min(min_leading,min(vec))
            apply(idx,vec)
        for axis in (0,1):
            assert set(totals[axis]) == {scale*((degree == 0)-(degree == axis+1))}
    assert min_leading > 0
    print(len(lengths)*count, "arc forms checked coefficient by coefficient, minimum",
          min_leading, "/", scale, "before bisection")


def switch_windows():
    # Two short negative tours, all directed edges matched to a longer positive one.
    a = [0, 1, 2, 3]
    b = [0, 4, 2, 5]
    new = [[0, 1, 2, 5], [0, 4, 2, 3]]
    for t1, t2 in ((1, 2), (2, 3), (4, 1)):
        d = t1 + t2
        old_arcs = {}
        for cycle in (a, b):
            for x, y in zip(cycle, shift(cycle, 1)):
                old_arcs[x, y] = ([(x, i) for i in range(d)]
                                   + [(x, y, i) for i in range(1+(2*x+y) % 4)])
        def route(cycle):
            return sum((old_arcs[x, y] for x, y in zip(cycle, shift(cycle, 1))), [])
        sizes = (t1, t2, t1, t2, t2)
        remaining = set()
        for u, cycle in enumerate((a, b)):
            rows = route(cycle)
            cols = [(u, j) for j in range(len(rows))]
            remaining |= band(rows, cols, sum(sizes))
        for j, size in enumerate(sizes):
            starts = {}
            for cycle in (a, b):
                rows = route(cycle)
                n = len(rows)
                for x, y in zip(cycle, shift(cycle, 1)):
                    pos = rows.index((x, 0))
                    starts[x, y] = [(int(cycle == b), (pos+i-sum(sizes[:j])) % n)
                                    for i in range(len(old_arcs[x, y]))]
            for cycle in new if j % 2 else (a, b):
                cols = sum((starts[x, y] for x, y in zip(cycle, shift(cycle, 1))), [])
                for cell in band(route(cycle), cols, size):
                    remaining.remove(cell)
        assert not remaining


def check():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    lengths = periods()
    print(len(lengths), "hole cycles, exact mass and local prime tests passed")
    for f in range(2, 21):
        for t in range(1, f):
            ring(f, t)
    print("All 190 four-square tests passed")
    division(lengths)
    lift()
    switch_windows()
    print("Bipartite lifts, column shifts and row switching passed")


if __name__ == "__main__":
    check()
