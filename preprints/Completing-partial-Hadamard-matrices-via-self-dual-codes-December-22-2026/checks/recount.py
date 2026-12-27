"""Independent recount of Appendix A from the systematic basis alone.

Enumerate by the last fourteen negative bits. Work with base-seven triples
and store normalized directions in 2,048 buckets. No Paley rows or
projective tables from the main calculation are used.
"""

from array import array
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O.")

source = Path(__file__).parent
B = run_path(str(source / "five_rows.py"))["B"]
assert all(sum(col) % 7 == 1 for col in zip(*B))
assert all(sum(row) % 7 == 0 for row in B)
assert all(sum(u * v for u, v in zip(x, y)) % 7 == 0 for x in B for y in B)
MASK = (1 << 28) - 1
OLD = set()


def number(x, y, z):
    return x + 7 * y + 49 * z


# The 13 retained coordinates consist of the first and four triples.
triples = [(n % 7, n // 7 % 7, n // 49) for n in range(343)]
first = [next((u for u in t if u), 0) for t in triples]
add = [
    [number((x + a) % 7, (y + b) % 7, (z + c) % 7) for a, b, c in triples]
    for x, y, z in triples
]
scale = [
    [number(k * x % 7, k * y % 7, k * z % 7) for x, y, z in triples]
    for k in range(7)
]
norm = [scale[0]] + [scale[pow(i, -1, 7)] for i in range(1, 7)]
bits = [number(n & 1, (n >> 1) & 1, n >> 2) for n in range(8)]
binary_add = [[row[i] for i in bits] for row in add]


def key(a, b, c, d, e):
    return a + 7 * (b + 343 * (c + 343 * (d + 343 * e)))


def unpack(n):
    n, a = divmod(n, 7)
    n, b = divmod(n, 343)
    n, c = divmod(n, 343)
    e, d = divmod(n, 343)
    return a, b, c, d, e


def multiples(pt):
    a, b, c, d, e = unpack(pt)
    for k in range(1, 7):
        mul = scale[k]
        yield k * a % 7, mul[b], mul[c], mul[d], mul[e]


def point(a, b, c, d, e):
    i = a or first[b] or first[c] or first[d] or first[e]
    assert i != 0
    mul = norm[i]
    return key(int(bool(a)), mul[b], mul[c], mul[d], mul[e])


def enumerate_rows():
    # For 1-2z the image is -2Bz. The 14th coordinate of Bz is fixed by
    # the first 13 because the sum of all 14 coordinates is zero mod 7.
    # The first sign is positive. Left bit 13 affects weight but no saved coordinate.
    left = [[] for _ in range(15)]
    for x in range(1 << 13):
        left[x.bit_count()].append((x << 1, x & 7, x >> 3 & 7, x >> 6 & 7, x >> 9 & 7))
    buckets = [array("Q") for _ in range(2048)]
    for y in range(1 << 14):
        cols = [i + 14 for i in range(14) if y >> i & 1]
        z = [sum(row[i] for i in cols) % 7 for row in B[:13]]
        a = z[0]
        A, U, V, W = [binary_add[number(*z[i:i + 3])] for i in (1, 4, 7, 10)]
        for x, j, k, l, m in left[14 - len(cols)]:
            b, c, d, e = A[j], U[k], V[l], W[m]
            f = a or first[b] or first[c] or first[d] or first[e]
            mask = x | (y << 14)
            if not f:
                OLD.add(mask)
                continue
            inv = norm[f]
            pt = key(int(bool(a)), inv[b], inv[c], inv[d], inv[e])
            tag = min(f, 7 - f)
            # Low 28 bits store the sign, then two bits distinguish opposite pairs.
            buckets[pt % 2048].append(((pt // 2048) << 30) | (tag << 28) | mask)
    assert len(OLD) == 4 and sum(map(len, buckets)) + 4 == 20058300
    assert all((u ^ v).bit_count() == 14 for u, v in combinations([0, *OLD], 2))
    print("Systematic coordinates. All 20058300 lines, four with zero image.", flush=True)
    return buckets


def census(buckets):
    pairs, heavy = [], {}
    old = sorted(OLD)
    for k, bucket in enumerate(buckets):
        rows = sorted(bucket)
        i = 0
        while i < len(rows):
            j = i + 1
            q = rows[i] >> 30
            while j < len(rows) and rows[j] >> 30 == q:
                j += 1
            if (rows[j-1] >> 28) != (rows[i] >> 28):
                p = q * 2048 + k
                assert point(*unpack(p)) == p
                heavy[p] = len({v >> 28 for v in rows[i:j]})
                for a, b in combinations(rows[i:j], 2):
                    if (a >> 28) == (b >> 28):
                        continue
                    u, v = a & MASK, b & MASK
                    assert (u ^ v).bit_count() == 14
                    loss = sum(1 << t for t, f in enumerate(old) if (f ^ u).bit_count() != 14)
                    pairs.append((u, v, p, loss))
            i = j
    assert len(heavy) == 19611 and len(pairs) == 19743
    print(len(heavy), "multiple classes,", len(pairs), "eligible pairs.", flush=True)
    return pairs, heavy


def planes(pairs, heavy):
    # Test the six other points without renormalizing in the inner loop.
    occupied = {z for p in heavy for z in multiples(p)}
    reps = {p: unpack(p) for p in heavy}
    kept = []
    matches = losses = 0
    for i, (x, y, p, r) in enumerate(pairs):
        mp = list(multiples(p))
        for u, v, q, s in pairs[:i]:
            if p == q or (x ^ u).bit_count() != 14 or (x ^ v).bit_count() != 14:
                continue
            if (y ^ u).bit_count() != 14 or (y ^ v).bit_count() != 14:
                continue
            matches += 1
            if not (r | s):
                continue
            losses += 1
            a, b, c, d, e = reps[q]
            J, K, L, M = add[b], add[c], add[d], add[e]
            if heavy[p] + heavy[q] == 4:
                for f, g, h, k, t in mp:
                    if ((f + a) % 7, J[g], K[h], L[k], M[t]) in occupied:
                        break
                else:
                    continue
            line = (p, q, *(point((f + a) % 7, J[g], K[h], L[k], M[t])
                             for f, g, h, k, t in mp))
            assert len(set(line)) == 8
            kept.append(((x, y, u, v), line, (r | s).bit_count()))
    # The no-loss total is the two-pair count of Appendix A.
    assert matches - losses == 45979
    assert (matches, losses, len(kept)) == (9385709, 9339730, 64781)
    print(matches, "matches,", losses, "with losses,", len(kept), "after screening.", flush=True)
    return kept


def check_pools(kept, buckets):
    wanted = [set() for _ in buckets]
    for _, line, _ in kept:
        for p in line:
            wanted[p % 2048].add(p // 2048)
    assert sum(map(len, wanted)) == 264754
    words = defaultdict(list)
    for k, (group, looking_for) in enumerate(zip(buckets, wanted)):
        for row in group:
            if row >> 30 in looking_for:
                words[(row >> 30) * 2048 + k].append(row & MASK)
    bounds = [0] * 5
    for chosen, line, loss in kept:
        pool = set(chosen)
        for k in line:
            for z in words.get(k, ()):
                if all((t ^ z).bit_count() == 14 for t in chosen):
                    pool.add(z)
        bounds[loss] = max(bounds[loss], len(pool))
    assert bounds[1:] == [9, 8, 9, 7]
    print("Pool maxima by loss", bounds[1:])


if __name__ == "__main__":
    buckets = enumerate_rows()
    check_pools(planes(*census(buckets)), buckets)
