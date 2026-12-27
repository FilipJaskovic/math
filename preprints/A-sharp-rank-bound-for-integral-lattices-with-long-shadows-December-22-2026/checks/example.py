"""Reconstruct the rank-23 example from the defining congruences.

All searches bound the numerator of the norm, without prescribing the
shape, minimum or multiplicity of a shell.
"""

from collections import Counter
from functools import lru_cache
from math import isqrt, prod

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

FULL = (1 << 22) - 1
M = sum(1 << j for j in (0, 1, 5, 6, 7, 9, 11))


def signs(x):
    return tuple(1 - 2 * (x >> i & 1) for i in range(22))


W = (4,) + tuple(2 * y for y in signs(M))


def golay():
    words = [0]
    reciprocal = 0
    for j in range(12):
        words += [x ^ (M << j) for x in words]
        if M >> j & 1:
            reciprocal ^= M << (11 - j)
    assert reciprocal == (1 << 23) - 1 and len(set(words)) == 4096
    assert all(c.bit_count() >= 7 and c.bit_count() % 4 in (0, 3) for c in words[1:])
    even = {c for c in words if c <= FULL and c.bit_count() % 2 == 0}
    code = even | {FULL ^ c for c in even}
    shadow = {c ^ M for c in code}
    assert len(even) == 1024 and len(code) == 2048
    assert min(c.bit_count() for c in code if c) == 6
    assert Counter(c.bit_count() for c in shadow) == {7: 352, 11: 1344, 15: 352}
    return even, code, shadow


def dot(x, y):
    t = x[0] * y[0] + sum(a * b for a, b in zip(x, y))
    assert t % 8 == 0
    return t // 8


def check_generators():
    rows = [(4,) + (0,) * 22, (1,) * 23]
    rows += [(2,) + tuple(4 * (i == j) for i in range(22)) for j in range(22)]
    rows += [(0,) + tuple(1 - v for v in signs(M ^ (M << i))) for i in range(1, 11)]
    for x in rows:
        for y in rows:
            dot(x, y)
        assert (dot(x, x) - dot(x, W)) % 2 == 0
    # Integral elimination on the full generating set.
    for j in range(23):
        while True:
            k = min(
                (k for k in range(j, len(rows)) if rows[k][j]),
                key=lambda k: abs(rows[k][j]),
            )
            rows[j], rows[k] = rows[k], rows[j]
            if not any(v[j] for v in rows[j + 1 :]):
                break
            for i in range(j + 1, len(rows)):
                q = rows[i][j] // rows[j][j]
                rows[i] = tuple(a - q * b for a, b in zip(rows[i], rows[j]))
    index = abs(prod(rows[j][j] for j in range(23)))
    assert index == 2**34 and 2 * index**2 == 8**23
    v = W
    for j, row in enumerate(rows[:23]):
        q, r = divmod(v[j], row[j])
        assert r == 0
        v = tuple(a - q * b for a, b in zip(v, row))
    assert not any(v) and dot(W, W) == 15


@lru_cache(None)
def choices(a, b, limit):
    """Values a+b*z of square at most limit, with parity of z."""
    radius = isqrt(limit)
    lo, hi = -((radius + a) // b), (radius - a) // b
    return [(a + b * z, z % 2) for z in range(lo, hi + 1)]


def vectors(even, characteristic):
    # For ordinary vectors use -L=L. For characteristic vectors use W-2L.
    scale, cap, w = (2, 120, W) if characteristic else (1, 24, (0,) * 23)
    y = [0] * 22

    def extend(i, parity, remaining):
        if i == 22:
            a0 = w[0] - scale * (t + 2 * parity)
            for a, _ in choices(a0, 4 * scale, remaining // 2):
                yield (a, *y)
            return
        for u, bit in options[i]:
            if u * u + tail[i + 1] <= remaining:
                y[i] = u
                yield from extend(i + 1, parity ^ bit, remaining - u * u)

    for t in range(4):
        for e in even:
            options = [
                choices(w[i + 1] - scale * (t + 2 * ((e >> i) & 1)), 4 * scale, cap)
                for i in range(22)
            ]
            tail = [0] * 23
            for i in reversed(range(22)):
                tail[i] = tail[i + 1] + min(u * u for u, _ in options[i])
            if tail[0] <= cap:
                yield from extend(0, 0, cap)


def main():
    even, _, _ = golay()
    check_generators()
    ordinary = Counter(dot(x, x) for x in vectors(even, False))
    assert ordinary == {0: 1, 3: 4600}
    seen = set()
    radial = Counter()
    for x in vectors(even, True):
        assert x not in seen and dot(x, x) == 15
        seen.add(x)
        u = dot(x, W)
        p = tuple((a - b) // 2 for a, b in zip(W, x))
        assert dot(p, p) == dot(p, W) == (15 - u) // 2
        radial[u] += (-1) ** dot(p, p)
    assert len(seen) == 94208
    moments = [sum(t * a**j for a, t in radial.items()) for j in range(12)]
    assert moments == [0] * 11 + [7357464576000]
    print(
        "Rank 23, index 2^34, ordinary counts",
        sorted(ordinary.items()),
        "characteristic lifts",
        len(seen),
        "degree-11 radial moment",
        moments[11],
    )


if __name__ == "__main__":
    main()
