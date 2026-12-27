"""Test projected twists and the replacement of two signs on each
Fano line. Check the selector for all choices in two independent blocks.
"""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

source = run_path(str(Path(__file__).with_name("colors.py")))
FULL = (1 << 7) - 1


def bits(w):
    return [1 << j for j in range(w.bit_length()) if w >> j & 1]


def sign(w):
    return -1 if w.bit_count() % 2 else 1


def projection(group, T, pairs):
    """Projected parts indexed by the remaining coordinates and
    labelled by a mask modulo the two masks 0,T on the removed line."""
    projected = {}
    count = Counter()
    for a, d, h, offset, p in group:
        if T & h:
            continue
        removed = offset & T
        y = list(p)
        for j, pair in enumerate(pairs):
            if removed >> j & 1:
                for i in pair:
                    y[i + 1] -= 2 * source["base"][i]
        y = tuple(y)
        record = (a, d - removed.bit_count(), min(removed, removed ^ T))
        assert projected.setdefault(y, record) == record
        count[y] += 1
    assert len(count) == 256 and set(count.values()) == {2}
    return [(p, *rec) for p, rec in projected.items()]


def radial(points):
    # The squared length of the difference of two projected parts
    # is one quarter of the squared distance of the corresponding lifts.
    result = Counter()
    for i, (p, a, b, x) in enumerate(points):
        assert 8 * (a + b) == p[0] ** 2 + sum(u * u for u in p)
        for j, (q, _, _, y) in enumerate(points[: i + 1]):
            t = (p[0] - q[0]) ** 2 + sum((u - v) ** 2 for u, v in zip(p, q))
            assert t % 8 == 0
            result[t // 8, x ^ y] += 1 if i == j else 2
    return result


def order(hist, n, negative):
    for j in range(n + 1):
        norm = sum(
            freq * (-1) ** d * sign(h & negative) * (n - 2 * d) ** j
            for (d, h), freq in hist.items()
        )
        assert norm >= 0
        if norm:
            return j
    raise AssertionError("zero measure")


def at_line(T, group, pairs):
    projected = projection(group, T, pairs)
    b = [p for p in projected if not p[2]]
    c = [p for p in projected if not p[1]]
    assert len(b) == len(c) == 8
    hist = [radial(pts) for pts in (b, c, projected)]
    for neg in [0] + [T ^ i for i in bits(T)]:
        orders = [order(h, n, neg) for h, n in zip(hist, (4, 4, 8))]
        assert orders == ([2, 2, 4] if neg else [0, 0, 4])


def replacements(code):
    # For every nonzero projected twist find all nonzero quadratic
    # moments by testing pairs of the four remaining signs.
    lines = [t for t in code if t.bit_count() == 3]
    leading = [m for m in range(128) if sum(sign(w) * sign(m & w) for w in code)]
    assert min(m.bit_count() for m in leading) == 3
    assert set(leading) == set(lines + [FULL])
    result = {}
    for T in lines:
        choices = []
        for e in bits(T):
            neg = T ^ e
            pairs = []
            for i, j in combinations(bits(FULL ^ T), 2):
                moment = sum(
                    sign(w & ~T) * sign(w & neg) * sign(w & (i | j)) for w in code
                )
                assert (moment != 0) == ((e | i | j) in lines)
                if moment:
                    assert moment == 16
                    pairs.append(i | j)
                    choices.append((neg, i | j))
            assert len(pairs) == 2 and pairs[0] ^ pairs[1] == FULL ^ T
        assert len(choices) == 6
        result[T] = choices
    return result


def selector(code, choices):
    lifts = [x | (y << 7) for x, y in product(code, repeat=2)]
    tests = 0
    for left, right in product(choices, repeat=2):
        for (m, p), (n, q) in product(choices[left], choices[right]):
            D = m | p | ((n | q) << 7)
            assert D.bit_count() == 8
            kept = FULL | FULL << 7
            kept ^= D
            assert kept & FULL in choices and kept >> 7 in choices
            assert all(sign(w & D) == 1 for w in lifts)
            fiber = [w for w in lifts if w & kept == 0]
            assert fiber and all(sign(w) == 1 for w in fiber)
            assert sum(sign(w) * sign(w & kept) for w in lifts) == len(lifts)
            tests += 1
    return tests


if __name__ == "__main__":
    groups, code, pairs = source["sections"]()
    choices = replacements(code)
    for group, T in product(groups, choices):
        at_line(T, group, pairs)
    print(
        "Projected triples of orders",
        len(groups) * len(choices) * 4,
        "two-block selectors",
        selector(code, choices),
    )
