"""Check whether discarding old lines can increase the rank-two gain."""

from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

base = run_path(str(Path(__file__).with_name("gains.py")))
A = base["H"][:5]
R = base["R"]
B = base["basis"](A + R)[5:]
dot = base["dot"]
bits = base["bits"]
assert len(base["basis"](A)) == 5 and len(B) == 9
ONES = 0x1111111111111


def add(a, b):
    # Each hex digit carries one residue, with room for a sum up to 12.
    s = a + b
    return s - 7 * (((s + ONES) >> 3) & ONES)


def pack(v):
    return sum((x % 7) << (4 * i) for i, x in enumerate(v))


def scaled(v, c):
    return pack([(n * c) for n in v])


def multiples(x):
    out = [x]
    for _ in range(5):
        out.append(add(out[-1], x))
    assert add(out[-1], x) == 0
    return out


def halves(start):
    table = defaultdict(list)
    for x in product((1, -1), repeat=14):
        if not start and x[0] < 0:
            continue
        key = tuple(dot(a[start : start + 14], x) for a in A)
        tag = pack(tuple(dot(b[start : start + 14], x) for b in B)) << 16
        table[key].append((bits(x) << start, multiples(tag)))
    return table


def blocks():
    # A nonzero prefix fixes the multiplier normalizing a projective point.
    right = defaultdict(list)
    for v, words in halves(14).items():
        right[-v[0]].append((v, words))
    groups = defaultdict(list)
    for u, xs in halves(0).items():
        for v, ys in right[u[0]]:
            uv = tuple((a + b) % 7 for a, b in zip(u[1:], v[1:]))
            c = next((x for x in uv if x), 0)
            if c:
                mul = pow(c, -1, 7)
                groups[scaled(uv, mul)].append((xs, ys, mul - 1, min(c, 7 - c)))
            else:
                groups[0].append((xs, ys, 0, 0))
    assert len(groups) == 401
    return groups


def first_entry(x):
    assert x
    i = (x & -x).bit_length() - 1
    return (x >> (i - i % 4)) & 15


def normalize(x):
    return multiples(x)[pow(first_entry(x), -1, 7) - 1]


def point_lists(groups):
    """For each projective point give all (sign, class up to sign) pairs."""
    common = set()
    for prefix, joins in groups.items():
        seen = {}
        for xs, ys, i, scale in joins:
            for a, x in xs:
                left = x[i]
                for b, y in ys:
                    r = add(left, y[i])
                    if not prefix:
                        if not r:
                            common.add(a | b)
                            continue
                        c = first_entry(r)
                        scale = min(c, 7 - c)
                        r = normalize(r)
                    # Store a singleton as one integer, using the low two bits for scale.
                    code = ((a | b) << 2) | scale
                    first = seen.get(r)
                    if first is None:
                        seen[r] = code
                    elif isinstance(first, int):
                        seen[r] = [first, code]
                    else:
                        first.append(code)
        for t, words in seen.items():
            if isinstance(words, int):
                yield prefix | t, ((words >> 2, words & 3),)
            else:
                yield prefix | t, tuple((a >> 2, a & 3) for a in words)
    assert common == {bits(x) for x in A[1:]}


def loss(key):
    return sum(1 << j for j in range(4) if (key >> (4 * j)) & 15)


def census(groups):
    hist = Counter()
    pairs = []
    heavy = {}
    prev = -1
    for p, xs in point_lists(groups):
        if (p & 65535) != prev:
            prev = p & 65535
            k = loss(p)
        n = 1 if len(xs) == 1 else len({a for x, a in xs})
        hist[(k.bit_count(), len(xs), n)] += 1
        if n > 1:
            heavy[p] = n
            assert all(
                (a ^ b).bit_count() == 14 for (a, i), (b, j) in combinations(xs, 2)
            )
            pairs.extend(
                (a, b, p, k) for (a, i), (b, j) in combinations(xs, 2) if i != j
            )
    assert sum(m * f for (_, m, n), f in hist.items()) == 20058296
    assert len(pairs) == 19743 and len(heavy) == 19611
    print(
        "20058300 balanced lines, 4 old balanced lines, 19611 repeated points, 19743 pairs",
        flush=True,
    )
    mult = {z: n - 1 for p, n in heavy.items() for z in multiples(p)}
    return pairs, mult


def planes(pairs, mult):
    # If at least one old line is lost, eleven different signed classes
    # are necessary to improve the bound nine. Two distinct projective
    # points must each carry two of the classes.
    count = 0
    keep = []
    heavy = mult
    for j, (a, b, p, left_loss) in enumerate(pairs):
        mp = multiples(p)
        h = heavy[p]
        for c, d, q, r in pairs[:j]:
            if p == q or not (left_loss | r):
                continue
            if (
                (a ^ c).bit_count() != 14
                or (a ^ d).bit_count() != 14
                or (b ^ c).bit_count() != 14
                or (b ^ d).bit_count() != 14
            ):
                continue
            count += 1
            if h + heavy[q] == 2 and all(add(z, q) not in heavy for z in mp):
                continue
            keep.append((a, b, c, d, p, q, left_loss | r))
    assert count == 9339730 and len(keep) == 64781
    print(
        count,
        "eligible choices with loss,",
        len(keep),
        "after the eleven-class test",
        flush=True,
    )
    return keep


def cap(groups, keep):
    def tags(p, q):
        return [p, q] + [normalize(add(z, q)) for z in multiples(p)]

    want = {r for a, b, c, d, p, q, lost in keep for r in tags(p, q)}
    assert len(want) == 264754
    rows = {r: xs for r, xs in point_lists(groups) if r in want}
    hist = Counter()
    for a, b, c, d, p, q, lost in keep:
        pool = [a, b, c, d]
        for pt in tags(p, q):
            for x, i in rows.get(pt, ()):
                if all((x ^ y).bit_count() == 14 for y in (a, b, c, d)):
                    pool.append(x)
        hist[(lost.bit_count(), len(pool))] += 1
        assert len(pool) - lost.bit_count() <= 9
    maxima = tuple(max(k for (ell, k) in hist if ell == j) for j in range(1, 5))
    print(
        len(want), "queried points, maximum pool sizes for losses 1 through 4", maxima
    )
    assert sum(hist.values()) == 64781 and maxima == (9, 8, 9, 7)


if __name__ == "__main__":
    for a, b in product(range(7), repeat=2):
        assert add(a * ONES, b * ONES) == ((a + b) % 7) * ONES
    groups = blocks()
    pairs, mult = census(groups)
    keep = planes(pairs, mult)
    cap(groups, keep)
