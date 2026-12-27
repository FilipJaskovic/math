"""Reproduce the width-28 path counts from the printed matrix R alone.

Use the whole 23-coordinate image, projecting at every move. Count completions
through the exceptional triple by considering their least remaining sign.
"""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Run without -O.")

P = 7
scale = [bytes(i*k % P for i in range(256)) for k in range(P)]
inv = [None] + [scale[pow(k, -1, P)] for k in range(1, P)]


def point(row):
    tail = row.rstrip(b"\0")
    assert tail
    last = tail[-1]
    return row.translate(inv[last])


def add(x, y):
    return bytes((a+b) % P for a, b in zip(x, y, strict=True))


def halves(rows):
    # All subset sums on either half, in binary order.
    sums = [bytes(len(rows))]
    for column in zip(*rows, strict=True):
        v = bytes(t % P for t in column)
        sums += [add(x, v) for x in sums]
    return sums


def candidates():
    source = Path(__file__).resolve().parents[1] / "build" / "sections" / "paley.tex"
    data = re.findall(r"(?m)^\s*((?:[0-5]{4} ){6}[0-5]{4})", source.read_text(encoding="utf-8"))
    R = [[int(c)-2 for c in row if c.isdigit()] for row in data]
    assert len(R) == 23 and all(sum(row) % P == 0 for row in R)
    a = halves([row[:14] for row in R])
    b = halves([row[14:] for row in R])
    left = defaultdict(list)
    for i in range(0, len(a), 2):
        left[a[i]].append(i)
    # R(1-2z) vanishes mod 7 exactly when the two subset sums cancel.
    old = []
    for j, v in enumerate(b):
        for i in left.get(v.translate(scale[-1]), ()):
            if i.bit_count() + j.bit_count() == 14:
                old.append(i | (j << 14))
    assert len(old) == 4
    first, second, third, fourth = old
    # Visit every integer with 14 set bits in 27 places. Move its lowest
    # run of ones up one place, packing all but one back at the bottom.
    # Shift the mask left to keep coordinate zero positive.
    t = (1 << 14) - 1
    total = 0
    groups = defaultdict(list)
    while t < 1 << 27:
        x = 2*t
        total += 1
        lo = t & -t
        up = t + lo
        t = up | (((up ^ t) // lo) >> 2)
        if ((x ^ first).bit_count() == (x ^ second).bit_count() ==
                (x ^ third).bit_count() == (x ^ fourth).bit_count() == 14):
            groups[point(add(a[x % (1 << 14)], b[x >> 14]))].append(x)
    assert total == 20058300
    assert Counter(map(len, groups.values())) == {1: 129841, 2: 1593, 3: 8}
    print("From the printed R alone, 4 old balanced lines and 133051 candidates.", flush=True)
    return groups


def project(groups, direction, required, least=0):
    """Quotient by one point, after requiring orthogonality and optionally a lower bound."""
    pivot = len(direction.rstrip(b"\0")) - 1
    shifts = [direction.translate(scale[-i]) for i in range(P)]
    result = defaultdict(list)
    for u, signs in groups.items():
        if u == direction:
            continue
        selected = [x for x in signs if x > least and
                    all((x ^ y).bit_count() == 14 for y in required)]
        if selected:
            result[point(add(u, shifts[u[pivot]]))].extend(selected)
    return result


def line_bound(groups, target):
    """Exclude target candidates on any projective line by its two heaviest points."""
    pts = sorted(groups, key=lambda u: -len(groups[u]))
    counts = [len(groups[u]) for u in pts]
    pairs = 0
    assert not counts or counts[0] < target
    # If i and j are the first two occupied points in sorted order on the
    # line, at most six further points, all later than j, can contribute.
    for i, u in enumerate(pts):
        if 8*counts[i] < target:
            break
        shifts = [u.translate(scale[t]) for t in range(1, P)]
        for j in range(i+1, len(pts)):
            if counts[i] + sum(counts[j:j+7]) < target:
                break
            v = pts[j]
            n = counts[i] + counts[j]
            n += sum(len(groups.get(point(add(v, w)), ())) for w in shifts)
            pairs += 1
            assert n < target
    return pairs


def through_eighth(groups):
    # A hypothetical completion needs 20 signs after the triple. Its least
    # mask x fixes a second direction, leaving at most two dimensions.
    tested = pairs = 0
    histogram = Counter()
    for direction, batch in groups.items():
        for x in batch:
            k = 1 + sum(y > x and (x ^ y).bit_count() == 14 for y in batch)
            table = project(groups, direction, [x], x)
            pairs += line_bound(table, 20-k)
            histogram[k] += 1
            tested += 1
    assert tested == 2470
    assert histogram == {1: 2219, 2: 230, 3: 21} and pairs == 76870
    print("All 2470 least-mask tests and 76870 pairs exclude rank four for the eighth triple.")


def walk(groups, chosen):
    if not groups:
        yield frozenset(chosen)
        return
    gain = max(map(len, groups.values()))
    for u, batch in groups.items():
        if len(batch) == gain:
            assert all((x ^ y).bit_count() == 14 for x, y in combinations(batch, 2))
            yield from walk(project(groups, u, batch), chosen + batch)


if __name__ == "__main__":
    groups = candidates()
    terminals = []
    exceptional = None
    sizes = Counter()
    for u, triple in groups.items():
        if len(triple) != 3:
            continue
        assert all((x ^ y).bit_count() == 14 for x, y in combinations(triple, 2))
        table = project(groups, u, triple)
        n = sum(map(len, table.values()))
        sizes[n] += 1
        line_bound(table, 20)
        if 0x72971f0 in triple:
            assert n == 2470
            exceptional = table
        terminals.extend(walk(table, triple))
    assert sizes == Counter([2491, 2478, 2519, 2526, 2515, 2520, 2512, 2470])
    assert len(set(terminals)) == 57
    assert Counter(5+len(t) for t in terminals) == {13: 2, 14: 27, 16: 29, 20: 1}
    print("Eight rank-three exclusions, 59 greedy paths and 57 maximal sets.", flush=True)
    assert exceptional is not None
    through_eighth(exceptional)
