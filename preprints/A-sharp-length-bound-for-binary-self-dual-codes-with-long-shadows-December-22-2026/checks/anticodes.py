"""Attainable parameters, support profiles and maximal dimension (Section 8)."""

from collections import defaultdict
from itertools import combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")


def points(q, d):
    return (q**d - 1) // (q - 1)


def interval(q, n, b):
    # Read the floor sums directly. The parts come from the successive
    # differences of excesses given by the upper end of the interval.
    rest = n
    top = n
    excess = []
    while rest:
        if not b:
            return None
        new = max(0, rest - b)
        excess.append(rest - q * new)
        top -= (q - 1) * new
        rest = new
        b //= q
    parts = tuple(sum(e >= j for e in excess) for j in range(1, excess[0] + 1))
    assert len(excess) == max(parts) and top == sum(parts)
    return len(excess), top, parts


def lists(q, limit, d=1, n=0, b=0, parts=()):
    if parts:
        yield n, b, parts
    while n + points(q, d) <= limit:
        yield from lists(q, limit, d, n + points(q, d), b + q**(d-1), (d,) + parts)
        d += 1


def arithmetic():
    count = feasible = 0
    for q in (2, 3, 4, 5, 7, 8, 9, 11, 16):
        limit = 100
        choices = defaultdict(list)
        for n, b, dims in lists(q, limit):
            assert q*b - (q-1)*n == len(dims)
            choices[n, b].append(dims)
            count += 1
        for n in range(1, limit + 1):
            for b in range(1, n + 1):
                ans = interval(q, n, b)
                if ans is None:
                    assert (n, b) not in choices
                    continue
                feasible += 1
                lo, hi, canonical = ans
                dims = choices[n, b]
                attained = {r for p in dims for r in range(max(p), sum(p) + 1)}
                assert attained == set(range(lo, hi + 1))
                assert [p for p in dims if sum(p) == hi] == [canonical]
    assert interval(4, 24, 19) == (3, 6, (3, 1, 1, 1))
    print("Simplex lists through length 100", count, "feasible length-weight pairs", feasible)


def geometry(q, r):
    # Use prime fields. Enumerate subspaces of each codimension as
    # intersections of hyperplanes, represented by masks on directions.
    vectors = list(product(range(q), repeat=r))
    directions = [v for v in vectors if next((x for x in v if x), 0) == 1]
    axes = [i for i, v in enumerate(directions) if sum(v) == 1]
    assert len(axes) == r
    hyperplanes = {sum(1 << i for i, v in enumerate(directions)
                       if sum(a*b for a, b in zip(v, x)) % q == 0)
                   for x in directions}
    spaces = [{(1 << len(directions)) - 1}]
    for t in range(1, r + 1):
        spaces.append({h & flat for h in hyperplanes for flat in spaces[-1]
                       if h & flat != flat})
        assert all(m.bit_count() == points(q, r-t) for m in spaces[-1])
    return directions, axes, spaces[1:]


def profile(n, columns, spaces):
    # One mask per multiplicity level avoids repeated vector calculations.
    layers = []
    for i in columns:
        flag = 1 << i
        for j, layer in enumerate(layers):
            if not (layer & flag):
                layers[j] |= flag
                break
        else:
            layers.append(flag)
    return tuple(n - min(sum((layer & mask).bit_count() for layer in layers)
                         for mask in family) for family in spaces)


def maximal(q, r, dirs, axes, extra, parts):
    assert len(set(axes + extra)) == r + len(extra)
    blocks = [{i} for i in range(r)]
    for j in extra:
        support = {i for i, a in enumerate(dirs[j]) if a}
        if q == 2 and max(parts) <= 2:
            assert len(support) % 2 == 0
            assert all(len(b) == 1 or not b & support for b in blocks)
        merged = set.union(*(b for b in blocks if b & support))
        blocks = [b for b in blocks if not b & support] + [merged]
    if q != 2 or max(parts) > 2:
        assert tuple(sorted(map(len, blocks), reverse=True)) == parts
        # The distinct directions lie inside the component spaces and
        # their total count already fills these spaces.
        assert sum(points(q, d) for d in parts) == r + len(extra)


def check_matrices(q, r, limit):
    dirs, axes, spaces = geometry(q, r)
    canonical = {}
    predicted = defaultdict(set)
    for n, b, dims in lists(q, limit):
        if max(dims) <= r <= sum(dims):
            predicted[n, b].add(tuple(n - sum(points(q, max(0, d-t)) for d in dims)
                                      for t in range(1, r + 1)))
            lo, hi, parts = interval(q, n, b)
            assert lo <= r <= hi
            if r == hi:
                canonical[n, b] = parts
    actual = defaultdict(set)
    count = sharp = 0
    for n in range(r, limit + 1):
        for extra in combinations_with_replacement(range(len(dirs)), n-r):
            p = profile(n, axes + list(extra), spaces)
            key = n, p[0]
            actual[key].add(p)
            count += 1
            if key in canonical:
                maximal(q, r, dirs, axes, list(extra), canonical[key])
                sharp += 1
    assert actual.keys() == predicted.keys()
    for (n, b), profiles in actual.items():
        models = predicted[n, b]
        assert models <= profiles
        assert all(any(all(x <= y for x, y in zip(m, p)) for m in models) for p in profiles)
        largest = tuple(min(n, sum(b // q**i for i in range(t))) for t in range(1, r+1))
        assert largest in models
        assert all(all(x <= y for x, y in zip(p, largest)) for p in profiles)
    for n in range(r, limit + 1):
        for t in range(r):
            sizes = {p[t] for (m, _), profiles in actual.items() if m == n for p in profiles}
            assert sizes == set(range(min(sizes), n+1))
    return count, sharp


def odd_lifts():
    # A full residual plane and e-2 singleton blocks use e-1 parts.
    # Enumerate every odd set of quotient axes on every second lift.
    for e in (3, 4):
        residual = [1, 2, 3] + [1 << i for i in range(2, e)]
        n = e + 2 * len(residual)
        b = e + len(residual)
        assert interval(2, n, b)[1] == 2*e
        odd = [v for v in range(1 << e) if v.bit_count() % 2]
        masks = {s: [(s & y).bit_count() % 2 for y in residual]
                 for s in range(1 << e)}
        successes = 0
        for lift in product(odd, repeat=len(residual)):
            # Compare with the word which is one on each quotient axis.
            for u in range(1, 1 << e):
                active = [i for i, z in enumerate(lift) if (z & u).bit_count() % 2]
                if any(2*sum(row[i] for i in active) - len(active) > u.bit_count()
                       for row in masks.values()):
                    break
            else:
                successes += 1
                assert lift[0] == lift[1] == lift[2]
                assert all(x.bit_count() == 1 for x in lift)
                assert len(set(lift)) == e-1
        assert successes == (6 if e == 3 else 24)
        print("Binary odd lift choices", len(odd)**len(residual), "sharp", successes)


if __name__ == "__main__":
    arithmetic()
    odd_lifts()
    for q, limits in [(2, [12, 12, 12, 10, 8]), (3, [12, 12, 9]), (5, [12, 10, 7])]:
        total = sharp = 0
        for r, n in enumerate(limits, 1):
            x, y = check_matrices(q, r, n)
            total += x
            sharp += y
        print("Field", q, "length limits by rank", limits, "multisets", total,
              "of largest dimension", sharp)
