"""Column profiles, additional lines and a largest extension at order 756."""

from collections import Counter, defaultdict
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O.")

source = run_path(str(Path(__file__).with_name("ranks.py")))
S, dot, basis = source["S"], source["dot"], source["base"]["basis"]
FRAME = """
00c0201 0104008
0212120 0020010
8180006 0000030
1805200 0408000
3002001 0041100
0018812 0400400
20a0108 8000040
1008484 a000000
8800114 0001002
4604800 0100020
0042848 4010000
0044081 0000e00
"""
MASKS = {10: (0x674cbdf, 0x550be06), 55: (0x5e6ede3, 0x0c8fa26)}
LABELS = {
    10: [-2, 1, 3], 17: [-1, -1, 1, 1, 1, 2, 4],
    32: [-4, -3, -1, -1, -1, 1, 2, 3, 3],
    38: [-4, -1, 1, 1, 1, 1, 1, 2], 55: [-2, -1, 1],
}


def signatures(lines):
    """Match partial distances on 13+14 coordinates, orienting the first positive."""
    low = (1 << 13)-1
    rows = [x >> 1 for x in lines if x]
    table, out = defaultdict(list), defaultdict(list)
    for j in range(1 << 14):
        d = [(j ^ (x >> 13)).bit_count() for x in rows]
        table[bytes(14+t-d[0] for t in d)].append((j, d[0]))
    for i in range(0, 1 << 13, 2):
        d = [(i ^ (x & low)).bit_count() for x in rows]
        for j, h in table.get(bytes(14+d[0]-t for t in d), ()):
            z = i+(j << 13)
            r = 27-2*(h+d[0])
            if r > 0:
                z ^= (1 << 27)-1
                r = -r
            a, rest = divmod(27-2*z.bit_count()-r, 4)
            assert not rest and all(27-2*(x ^ z).bit_count() == r for x in rows)
            out[r, a].append(z)
    assert out.pop((-1, 7)) == [0]
    return out


def uniform(terminal):
    """Called from greedy.py with all 57 distinct final sets, including the old rows."""
    counts = Counter()
    unseen = set(LABELS)
    for i, lines in enumerate(sorted(terminal)):
        tab = signatures(lines)
        weights = [a*(7*r+a) for r, a in tab]
        if not tab:
            why = "empty"
        elif min(weights) > 0 or max(weights) < 0:
            why = "one sign"
        elif all(a % 2 for r, a in tab):
            why = "parity"
        else:
            assert all(r == -1 and a for r, a in tab)
            if all((a+1)*(a-2) >= 0 for r, a in tab):
                assert i == 53
                why = "moment"
            else:
                why = "remaining"
                unseen.remove(i)
                assert sorted(a for (_, a), masks in tab.items() for _ in masks) == LABELS[i]
                if i in MASKS:
                    assert tuple(tab[-1, a][0] for a in (-2, 1)) == MASKS[i]
                if i == 10:
                    assert set(lines[1:]) >= set(map(lambda x: int(x, 16),
                        "72971f0 7ff1600 e46b4d4 0f25bd4 658fa26 f32991a 351275e bacc256 d646f82".split()))
        if i in (17, 37):
            assert 0x06890fe in tab[-1, 1]
        counts[len(lines), why] += 1
    assert not unseen
    assert counts == {
        (13, "remaining"): 2, (14, "remaining"): 3, (14, "moment"): 1,
        (14, "parity"): 4, (14, "one sign"): 12, (14, "empty"): 6,
        (16, "empty"): 28, (20, "empty"): 1,
    }
    print("Uniform terminal tests", sorted(counts.items()))


def apply(v):
    return [dot(row, v) for row in S]


def profiles():
    rows = basis(S, 3)
    assert len(rows) == 8
    hist = Counter()
    for a in product(range(3), repeat=len(rows)):
        c = [(dot(b, a)+1) % 3-1 for b in zip(*rows)]
        wt = len(c)-c.count(0)
        hist[wt] += 1
        if wt not in (15, 21):
            continue
        z = apply(c)
        assert all(abs(t) == 3 for x, t in zip(c, z) if x == 0)
        if wt == 21:
            r = [x if x else -t//3 for x, t in zip(c, z)]
            labels = Counter(1-x*y for x, y in zip(r, apply(r)))
            assert labels == {-4: 14, 4: 7, 8: 7}
    assert hist == {0: 1, 15: 1512, 18: 2184, 21: 2808, 27: 56}
    # Coefficient of z^7 in the dual enumerator, before division by 3^8.
    k = sum(n*sum((-1)**i*2**(7-i)*comb(w, i)*comb(28-w, 7-i) for i in range(8))
            for w, n in hist.items())
    assert k == 2*9828*3**8
    print("Paley image over F3", sorted(hist.items()), "dual weight-seven lines", k//(2*3**8))
    totals = {}
    for i, labels in LABELS.items():
        m = Counter(labels)
        totals[i] = (9828*m[-2]**7*m[1]**21 +
                     1404*m[-1]**14*m[1]**7*m[2]**7)
    assert totals == {10: 9828, 17: 50307858432, 32: 6715288476, 38: 109687500, 55: 9828}
    for eps, first, second in [(1, 0x001b7c6, 0x0001c7e), (-1, 0x9a7fe84, 0xfc7fc70)]:
        for mask, a in [(first, {-1: 14, 1: 7, 2: 7}), (second, {-2: 7, 1: 21})]:
            r = [1-2*(mask >> i & 1) for i in range(28)]
            assert Counter(1-eps*x*y for x, y in zip(r, apply(r))) == {4*t: n for t, n in a.items()}
    print("Additional sign lines at order 756", sorted(totals.items()))


def small_words(rows, x=0, y=0):
    """Count weight-seven vectors in the ternary span, using signed bit sets."""
    if not rows:
        return int((x | y).bit_count() == 7)
    (a, b), rest = rows[0], rows[1:]
    total = small_words(rest, x, y)
    for i, j in ((a, b), (b, a)):
        u = (x & ~(i | j)) | (i & ~(x | y)) | (y & j)
        v = (y & ~(i | j)) | (j & ~(x | y)) | (x & i)
        total += small_words(rest, u, v)
    return total


def frame():
    masks = [tuple(int(x, 16) for x in pair.split()) for pair in FRAME.splitlines() if pair]
    assert len(masks) == 12 and all(a & b == 0 and a | b < 1 << 28 for a, b in masks)
    V = [[(a >> i & 1)-(b >> i & 1) for i in range(28)] for a, b in masks]
    assert all(dot(x, y) == 7*(i == j) for i, x in enumerate(V) for j, y in enumerate(V))
    W = [[-x//3 for x in apply(v)] for v in V]
    for v, w in zip(V, W):
        assert apply(v) == [-3*x for x in w] and apply(w) == [9*x for x in v]
        assert all(abs(x)+abs(y) == 1 for x, y in zip(v, w))
    assert len(basis(W, 3)) == 12
    assert len(basis([[3*x+2*y for x, y in zip(v, w)] for v, w in zip(V, W)], 7)) == 12
    assert small_words(masks) == 24
    for a, b in MASKS.values():
        A = [-9]+[14*(a >> j & 1)-9 for j in range(27)]
        B = [-6]+[14*(b >> j & 1)-6 for j in range(27)]
        assert set(A) == {-9, 5} and sum(A) == sum(B) == 0 and len(basis([A, B], 3)) == 2
    print("Twelve orthogonal additions, both ranks 12, exactly 24 words of weight seven.")


if __name__ == "__main__":
    profiles()
    frame()
