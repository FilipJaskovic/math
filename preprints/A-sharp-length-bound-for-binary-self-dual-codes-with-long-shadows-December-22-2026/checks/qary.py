"""Affine equations and laws on finite vector spaces (Appendices G and H)."""

from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")


def bound(q, r, e):
    s, b = divmod(r, e)
    return e * ((q**s - 1) // (q - 1)) + b * q**s


def evaluations(q, r):
    # The leading nonzero entry of each projective representative is one.
    def dot(v, x):
        if q != 4:
            return sum(a * b for a, b in zip(v, x)) % q
        # The two bits are the coefficients of 1 and u, with u^2 = u + 1.
        total = 0
        for a, b in zip(v, x):
            if a & 1:
                total ^= b
            if a & 2:
                total ^= (0, 2, 3, 1)[b]
        return total

    vectors = list(product(range(q), repeat=r))
    points = [v for v in vectors if next((a for a in v if a), 0) == 1]
    return [tuple(dot(v, x) for x in vectors) for v in points]


def plane_laws(q, ev, mass):
    # Store law vectors scaled by 2 q^2. Two parallel affine lines alone
    # do not give spanning nonuniform marginals. A point requires mass two.
    space = range(q * q)
    pieces = [(i, tuple(q * (y == z) for y in row))
              for i, row in enumerate(ev) for z in range(q)]
    if mass == 2:
        pieces += [(None, tuple(q * q * (x == y) for y in space)) for x in space]
    laws = {tuple(x + y for x, y in zip(a, b))
            for i, a in pieces for j, b in pieces if i is None or i != j}

    if q in (3, 4):
        def add(x, y):
            if q == 4:
                return x ^ y
            return q * ((x // q + y // q) % q) + (x + y) % q

        # Affine images of the square. In characteristic three the
        # first and last vertices have multiplicity two.
        for u, v in combinations(space, 2):
            if any(row[u] == row[v] == 0 for row in ev):
                continue
            for origin in space:
                weights = [0] * (q * q)
                for x, w in zip((0, u, v, add(u, v)),
                                (6, 3, 3, 6) if q == 3 else (8,) * 4):
                    weights[add(origin, x)] = w
                laws.add(tuple(weights))
    return laws


def plane(q, mass):
    ev = evaluations(q, 2)
    assert len(ev) == q + 1
    tables = [t for t in product(range(mass + 1), repeat=q)
              if min(t) == 0 and sum(t) <= mass]
    images = [[tuple(t[z] for z in col) for t in tables] for col in ev]
    sizes = [sum(t) for t in tables]
    laws = set()
    spanning = sharp = 0
    for indices in product(range(len(tables)), repeat=q + 1):
        active = [i for i, t in enumerate(indices) if t]
        n = len(active)
        if n < 2:
            continue
        spanning += 1
        values = [images[i][indices[i]] for i in active]
        total = sum(sizes[t] for t in indices)
        counts = list(map(sum, zip(*values)))
        e = total - q * min(counts)
        assert e > 0 and n >= bound(q, 2, e)
        if e == 2:
            laws.add(tuple(2 + q*c - total for c in counts))
        if e <= 2:
            equality = n == bound(q, 2, e)
            common = n == total and max(counts) == n
            assert equality == (n in (2, q + 1) and common)
            sharp += equality
    # Any two directions with arbitrary unit prescriptions or a translated simplex.
    assert sharp == (q * (q + 1) // 2 + 1) * q**2
    assert laws == plane_laws(q, ev, mass)
    print("Field", q, "rank two, spanning tables", spanning,
          "sharp at E <= 2", sharp, "laws at E = 2", len(laws))


def ternary():
    ev = evaluations(3, 3)
    assert len(ev) == 13
    lines = {frozenset(i for i, value in enumerate(row) if value == 0)
             for row in list(zip(*ev))[1:]}
    assert len(lines) == 13 and all(len(line) == 4 for line in lines)
    spanning = [0, 0]
    sharp = [0, 0]
    for n in range(3, 14):
        for subset in combinations(range(13), n):
            if any(line.issuperset(subset) for line in lines):
                continue
            blocks = (n in (3, 13) or
                      (n == 5 and any(line.issubset(subset) for line in lines)))
            # All homogeneous subsets. Also all affine systems through five
            # directions, and all one-entry changes of the full plane.
            rows = list(zip(*(ev[i] for i in subset)))
            shifts = product(range(3), repeat=n) if n <= 5 else [(0,) * n]
            if n == 13:
                shifts = {row[:i] + (z,) + row[i + 1:]
                          for row in rows for i in range(n) for z in range(3)}
            for b in shifts:
                kind = int(any(b))
                spanning[kind] += 1
                e = n - 3 * min(sum(a == z for a, z in zip(row, b)) for row in rows)
                assert e > 0 and n >= bound(3, 3, e)
                equality = n == bound(3, 3, e)
                assert equality == (blocks and b in rows)
                sharp[kind] += equality
    assert sharp[0] == 234 + 13 * 9 + 1
    assert sharp[1] == 26 * sharp[0]
    print("Ternary rank three, homogeneous and shifted systems", spanning, "sharp", sharp)


def projective(q):
    ev = evaluations(q, 3)
    lines = {sum(1 << i for i, z in enumerate(row) if z == 0)
             for row in list(zip(*ev))[1:]}
    assert len(lines) == len(ev) == q*q + q + 1
    assert all(line.bit_count() == q + 1 for line in lines)
    lengths = {e: set() for e in range(1, q*q + 1)}
    total = 0
    for mask in range(1 << len(ev)):
        n = mask.bit_count()
        if n <= q + 1 and any(mask & line == mask for line in lines):
            continue
        m = min((mask & line).bit_count() for line in lines)
        lengths[n - q*m].add(n)
        total += 1
    for e, sizes in lengths.items():
        first = max(e, bound(q, 3, e))
        expected = [first]
        if 3 <= e <= q*q - q + 1:
            expected.append(first + q)
        assert sorted(sizes)[:2] == expected
    print("Field", q, "rank-three projective sets", total,
          "minimum and next lengths checked")


def ternary_laws():
    # A two-valued basis can be normalized to signs. Test every balanced
    # multiset of six such rows, retaining full affine span.
    for h, expected in [(2, {(2, 3)}), (3, {(0, 7), (1, 10)}), (4, {(0, 25)})]:
        ev = evaluations(3, h)
        signs = list(product((1, 2), repeat=h))
        indices = [sum(z * 3**j for j, z in enumerate(reversed(row))) for row in signs]
        classes = set()
        for sample in combinations_with_replacement(range(len(signs)), 6):
            if any(sum(signs[i][j] for i in sample) != 9 for j in range(h)):
                continue
            values = [tuple(row[indices[i]] for i in sample) for row in ev]
            if any(len(set(v)) == 1 for v in values):
                continue
            multiplicities = [sorted(v.count(z) for z in range(3)) for v in values]
            assert all(m in ([2, 2, 2], [1, 1, 4], [0, 3, 3]) for m in multiplicities)
            pairs = sum(x == y for x, y in combinations(sample, 2))
            active = sum(m != [2, 2, 2] for m in multiplicities)
            classes.add((pairs, active))
        assert classes == expected
    print("Ternary six-point laws with a two-valued basis, ranks 2 to 4 passed")


def quaternary_laws():
    for h in range(2, 9):
        # The trace vector runs through all h-bit strings. At binary
        # direction v the centered value is twice the corresponding sign.
        def value(t):
            return sum(2 * (-1)**((v & t).bit_count()) for v in range(1, 1 << h))
        assert min(map(value, range(1 << h))) == -2
        assert (1 << h) - 1 - bound(4, h, 2) == (4**(h // 2) - 1) // 3
    print("Quaternary trace constructions, ranks 2 to 8 passed")


def walsh(data):
    a = list(data)
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2 * step):
            for i in range(start, start + step):
                a[i], a[i+step] = a[i] + a[i+step], a[i] - a[i+step]
        step *= 2
    return tuple(a)


def binary_laws():
    # Factor out constant evaluations. Use a basis of nonuniform
    # directions and translate so that its signs are all positive.
    total = exceptional = 0
    for h in range(1, 5):
        n = 1 << h
        space = range(n)
        singles = {1 << i for i in range(h)}
        remaining = sorted(set(range(1, n)) - singles)
        subspaces = {frozenset({0})}
        for e in range(h):
            subspaces |= {sub.union(y ^ x for x in sub)
                          for sub in subspaces if len(sub) == 1 << e
                          for y in space if y not in sub}
        flats = {frozenset(x ^ y for x in sub) for sub in subspaces for y in space}
        densities = [tuple(n // len(flat) if x in flat else 0 for x in space)
                     for flat in flats]
        mixtures = {tuple(x + y for x, y in zip(a, b))
                    for a, b in combinations_with_replacement(densities, 2)}
        for signs in product((-1, 0, 1), repeat=len(remaining)):
            a = [2] + [1] * (n-1)
            for i, z in zip(remaining, signs):
                a[i] = z
            law = walsh(a)
            if min(law) < 0:
                continue
            total += 1
            if law in mixtures:
                continue
            exceptional += 1
            assert h == 4 and sorted(law) == [0]*10 + [4]*5 + [12]
            origin = law.index(12)
            circuit = [x ^ origin for x, w in enumerate(law) if w == 4]
            sums = {0}
            for x in circuit[:-1]:
                sums |= {s ^ x for s in sums}
            assert len(sums) == 16
            assert circuit[0] ^ circuit[1] ^ circuit[2] ^ circuit[3] == circuit[4]
    assert exceptional == 25
    print("Binary normalized laws after quotient through rank four", total,
          "outside the mixtures", exceptional)
    for h, expected in [(4, 10), (5, 16), (6, 28)]:
        n = 1 << h
        weights = [0] * n
        weights[0], weights[-1] = 7-h, 1
        for i in range(h):
            weights[1 << i] = 1
        values = walsh(weights)[1:]
        assert set(values) <= {-4, 0, 4}
        assert sum(x != 0 for x in values) == expected
        assert (min(values) >= 0) == (h == 4)


def orbit_counts():
    # Orbit signatures combine affine dimension with the atom masses.
    # An ordinary pair of spaces meets at one point or is disjoint.
    for q in (2, 3, 4, 5, 8):
        for r in range(1, 13):
            ordinary = set()
            for h in range(r+1):
                for skew in (0, 1):
                    for i in range((h-skew)//2 + 1):
                        j = h - skew - i
                        if j == r or (q == 2 and skew and i == j == 0):
                            continue
                        x, y = q**i, q**j
                        # All weights scaled by 2 q^r. Store runs instead
                        # of expanding large uniform supports.
                        runs = {}
                        for size, w in ((x-1+skew, q**(r-i)), (y-1+skew, q**(r-j)),
                                        (1-skew, q**(r-i) + q**(r-j))):
                            if size:
                                runs[w] = runs.get(w, 0) + size
                        ordinary.add((h, tuple(sorted(runs.items()))))
            assert len(ordinary) == r*(r+3)//2 - ((q == 2) * (1 + (r >= 2)))
    print("Ordinary orbit counts over five fields through rank twelve passed")


def restriction():
    # A maximizing pivot need not keep any global minimizer.
    costs = {(x, y): (x == 0) + (y != 0) + ((x + y) % 3 != 1)
             for x, y in product(range(3), repeat=2)}
    e = 5 - 3 * min(costs.values())
    residual = 4 - 3 * min(costs[2, y] for y in range(3))
    assert e == 5 and residual == 1 < e - 1


if __name__ == "__main__":
    restriction()
    for field in (3, 4, 5):
        plane(field, 2 if field != 5 else 1)
    ternary()
    for field in (3, 4):
        projective(field)
    ternary_laws()
    quaternary_laws()
    binary_laws()
    orbit_counts()
