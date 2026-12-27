"""Check both external families and projections in the rank-23 example."""

from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

model = run_path(str(Path(__file__).with_name("example.py")))
signs, vectors, golay = (model[k] for k in ("signs", "vectors", "golay"))
base = signs(model["M"])
H = 0x1F25


def sections():
    even, code, _ = golay()
    assert H.bit_count() == 8 and H in code
    shortened = sorted(c for c in code if not c & H)
    columns = {}
    for i in range(22):
        if not (H >> i) & 1:
            columns.setdefault(tuple(c >> i & 1 for c in shortened), []).append(i)
    pairs = list(columns.values())
    assert len(pairs) == 7 and all(len(p) == 2 for p in pairs)
    hamming = {
        sum((x >> p[0] & 1) << i for i, p in enumerate(pairs)) for x in shortened
    }
    assert len(hamming) == 16 and Counter(c.bit_count() for c in hamming) == {
        0: 1,
        3: 7,
        4: 7,
        7: 1,
    }
    for i in range(7):
        assert any(p & q == 1 << i for p, q in product(hamming, repeat=2))
    families = [[], []]
    for z, *coords in vectors(even, True):
        p = [s - q // 2 for s, q in zip(base, coords)]
        a = (4 - z) // 2
        bh = sum(base[i] * p[i] for i in range(22) if H >> i & 1)
        assert not bh % 4
        b = bh // 4
        if a * b:
            continue
        occ = [sum(base[i] * p[i] for i in pair) for pair in pairs]
        assert all(t in (0, 2, 4) for t in occ)
        freq = sum((t == 2) << i for i, t in enumerate(occ))
        bits = sum((t == 4) << i for i, t in enumerate(occ))
        assert not freq & bits
        d = bits.bit_count() + freq.bit_count() // 2
        assert (2 * a * a + sum(x * x for x in p)) == 8 * (a + b + d)
        for group, (outside, unused) in zip(families, [(a, b), (b, a)]):
            if not unused:
                group.append((outside, d, freq, bits, (a, *p)))
    assert all(len(group) == 2048 for group in families)
    return families, hamming, pairs


def matching(groups, hamming, pairs):
    # W=a+b+w has norms 4,4,7 on the three blocks. The external shells
    # have two lifts each, of equal sign. Their normalized weight is 1/2.
    dot = model["dot"]
    external = []
    layers = []
    for group in groups:
        head = {j: p for j, d, _, _, p in group if not d}
        assert sorted(head) == [0, 4] and not any(head[0])
        external.append(head[4])
        layer = [(mask, p) for j, d, h, mask, p in group if d == 1]
        assert all(not h and j == 2 for j, d, h, _, _ in group if d == 1)
        assert Counter(i for i, _ in layer) == {1 << j: 2 for j in range(7)}
        layers.append(layer)

    def part(mask, orientation):
        v = [0] * 22
        for j, pair in enumerate(pairs):
            if mask >> j & 1:
                for i in pair:
                    v[i] = 2 * base[i] * (1 - 2 * (orientation >> j & 1))
        return (0, *v)

    triples = matches = 0
    for x in hamming:
        lift = part(127, x)
        families = []
        for a, layer in zip(external, layers):
            oriented = []
            for bit, p in layer:
                q = tuple(s - t for s, t in zip(a, p)) if bit & x else p
                assert dot(q, lift) == 1 and dot(q, q) == 1 + dot(q, a)
                oriented.append((bit, q))
            families.append(oriented)
        for cut in hamming:
            if cut.bit_count() != 3:
                continue
            z = part(cut, x)
            c = part(127 ^ cut, x)
            assert dot(z, z) == 3 and dot(c, c) == 4 and dot(z, c) == 0
            assert sum(not (e & cut) for e in hamming) == 2
            third = [
                (e & cut, part(e, x)) for e in hamming if (e & cut).bit_count() == 1
            ]
            assert all(dot(p, p) == 3 and dot(p, c) == 2 for _, p in third)
            active = [[(i, p) for i, p in g if dot(p, z) == 1] for g in families]
            active.append(third)
            for g in active:
                assert Counter(i for i, p in g) == {
                    1 << j: 2 for j in range(7) if cut >> j & 1
                }
            for i, g in enumerate(active):
                for f in active[:i]:
                    for b, p in g:
                        for d, q in f:
                            assert dot(p, q) == int(b == d)
                            matches += 1
            triples += 1
    assert triples == 112
    print("Oriented three-family tests", triples, "cross products", matches)


def subset_tests(family, hamming):
    seen = Counter()
    for j, d, hf, bm, _ in family:
        seen[hf.bit_count()] += 1
        assert 0 <= j <= 4 and hf.bit_count() in (0, 4)
        assert d == bm.bit_count() + hf.bit_count() // 2
    assert seen == {0: 256, 4: 1792}
    quotients = Counter()
    for cut in range(128):
        m = cut.bit_count()
        multiplicity = sum(not w & ~cut for w in hamming)
        kept = 0
        layers = Counter()
        signed = Counter()
        for j, d, hf, bm, _ in family:
            if hf & cut:
                continue
            kept += 1
            q = bm & cut
            after = d - q.bit_count()
            layers[after] += (-1) ** j
            if not after:
                signed[q] += (-1) ** j
        assert len(signed) == 1 << m and set(signed.values()) == {2}
        assert kept % multiplicity == 0
        assert all(layers[l] == 2 * (1 << m) * comb(7 - m, l) for l in range(8 - m))
        assert sum(signed.values()) % multiplicity == 0
        quotients[m, kept // multiplicity, sum(signed.values()) // multiplicity] += 1
    return quotients


def twisted_deficits(buckets, column, D, count):
    # A pair at distance d upstairs loses one unit of distance for each
    # removed bit on which its masks differ. The squared coordinate filter
    # in the second branch keeps the additional parity of that bit.
    out = {}
    for pos in (0, 1, 2, 4, 8, 16, 32, 64):
        n = D - int(pos != 0)
        for branch in range(1 + int(pos != 0)):
            hist = Counter()
            for (h, marks, d, twists), mult in buckets.items():
                if h & pos:
                    continue
                bit = int(bool(marks & pos))
                c = d - bit
                hist[c] += mult * (-1) ** (c + branch * bit + ((twists >> column) & 1))
            assert min(hist) >= 0 and max(hist) <= n
            for j in range(n + 1):
                m = sum(v * (n - 2 * d) ** j for d, v in hist.items())
                assert m >= 0
                if m:
                    out[pos, branch] = n - j
                    count["orders"] += 1
                    break
            else:
                raise AssertionError("Zero twisted measure")
    return out


def branches(buckets, hamming):
    small = Counter()
    for x, y in product(hamming, repeat=2):
        d = x ^ y
        twists = sum(((u & d).bit_count() % 2) << i for i, u in enumerate(hamming))
        small[0, d, d.bit_count(), twists] += 1
    count = Counter()
    for i, u in enumerate(hamming):
        R = twisted_deficits(small, i, 7, count)
        B = twisted_deficits(buckets, i, 11, count)
        assert B[0, 0] >= 4
        for j in range(7):
            k = 1 << j
            assert R[k, 0] <= R[0, 0] and R[k, 1] <= R[0, 0] - 1
            assert B[k, 0] <= B[0, 0] and B[k, 1] <= B[0, 0] + 1
            count["second branch costs one"] += B[k, 1] == B[0, 0] + 1
            if not u:
                assert R[k, 0] == B[k, 0] == R[0, 0] == B[0, 0] == 4
                count["retained"] += 1
        # Both classes have ordinary value two. Check the same potential
        # before and after each one-coordinate projection.
        for key in R:
            d = 7 - int(key[0] != 0)
            assert 2 * d <= 3 * R[key] + B[key] - 2
    assert count["retained"] == 7
    print("Twisted projection on the two classes", sorted(count.items()))


def full_order(family, hamming):
    # Test the actual moment orders in all 128 projections by double
    # counting pairs once, grouping first by forbidden coordinates.
    hamming = sorted(hamming)
    twists = []
    for _, _, hf, bm, _ in family:
        # u is a pure codeword and p.u is integral even at half entries.
        assert not any((hf & u).bit_count() % 2 for u in hamming)
        twists.append(
            sum(
                (((bm & u).bit_count() + (hf & u).bit_count() // 2) % 2) << i
                for i, u in enumerate(hamming)
            )
        )
    twisted = Counter()
    buckets = Counter()
    for i, (_, _, h1, b1, p) in enumerate(family):
        for j in range(i + 1):
            _, _, h2, b2, q = family[j]
            h = h1 | h2
            dif8 = 2 * (p[0] - q[0]) ** 2 + sum(
                (s - t) ** 2 for s, t in zip(p[1:], q[1:])
            )
            assert dif8 % 8 == 0
            marks = (b1 ^ b2) & ~h
            buckets[h, marks, dif8 // 8] += 2 if i != j else 1
            twisted[h, marks, dif8 // 8, twists[i] ^ twists[j]] += 2 if i != j else 1
    branches(twisted, hamming)
    for cut in range(128):
        m = cut.bit_count()
        hist = Counter()
        for (h, marks, dist), multiplicity in buckets.items():
            if not h & cut:
                hist[dist - (marks & cut).bit_count()] += multiplicity
        assert min(hist) == 0 and max(hist) == 11 - m
        for degree in range(8 - m):
            total = sum(
                freq * (-1) ** dist * (11 - m - 2 * dist) ** degree
                for dist, freq in hist.items()
            )
            if degree == 7 - m:
                assert total > 0
            else:
                assert total == 0
    return len(buckets)


if __name__ == "__main__":
    groups, hamming, pairs = sections()
    matching(groups, hamming, pairs)
    one, two = (subset_tests(g, hamming) for g in groups)
    assert one == two
    print("Both families,", sum(one.values()), "projections each")
    for g in groups:
        print(
            "Exact orders on all projected classes, pair buckets",
            full_order(g, hamming),
        )
