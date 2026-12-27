"""Exact norm counts in the rank-23 model and checks of the recursion."""

from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

base = run_path(str(Path(__file__).with_name("gains.py")))
H = base["H"]
R = base["R"]
dot = base["dot"]
basis = base["basis"]

W = tuple(int(i < 8) + 2 * (i in (8, 16)) for i in range(1, 24))
generators = [
    tuple((i >> j & 1) - 2 * (i == z) for i in range(1, 24))
    for j, z in enumerate((1, 3, 7, 16, 8))
]
offsets = [
    tuple(dot(c, v) for v in zip(*generators)) for c in product(range(2), repeat=5)
]


def squared_lengths(offset, step, limit):
    """Count offset + step*z by squared length and the syndrome of z."""
    state = Counter({(0, 0): 1})
    cutoff = isqrt(limit)
    for i, c in enumerate(offset, 1):
        next_state = Counter()
        for x in range(-cutoff, cutoff + 1):
            if (x - c) % step:
                continue
            label = i if (x - c) // step % 2 else 0
            for (s, r), ways in state.items():
                if s + x * x <= limit:
                    next_state[s + x * x, r ^ label] += ways
        state = next_state
        if not state:
            break
    return state


def model():
    doubled = Counter()
    shadow = Counter()
    for c in offsets:
        doubled.update(squared_lengths(c, 2, 12))
        shadow.update(squared_lengths([x + y for x, y in zip(c, W)], 2, 15))
    assert {s: n for (s, r), n in doubled.items() if not r} == {0: 1, 12: 4600}
    assert {s: n for (s, r), n in shadow.items() if not r} == {15: 94208}
    print(
        "O has 4600 minimal vectors of norm 3 and 94208 shortest characteristic vectors of norm 15"
    )


def recursion():
    S = [
        [x * (1 if i == 0 else -1) - int(i == j) for j, x in enumerate(row)]
        for i, row in enumerate(H)
    ]
    Q = [s[1:] for s in S[1:]]
    assert len(basis(S, 3)) == len(basis(Q, 3)) == 8
    for i, r in enumerate(Q):
        assert not sum(r)
        for j, c in enumerate(zip(*Q)):
            assert dot(r, c) == 1 - 27 * (i == j)
    # A nonsingular 64 by 64 minor in Y_2.
    a = (0, 1, 2, 3, 4, 5, 7, 10)
    b = (0, 1, 2, 3, 4, 5, 6, 9)
    minor = [
        [int(i == j) + S[i][j] * Q[k][l] for j, l in product(a, b)]
        for i, k in product(a, b)
    ]
    assert len(basis(minor, 3)) == 64
    print("Ternary ranks of Q, S and the indicated Y_2 minor are 8, 8 and 64")


def plane():
    # Up to sign a nonzero functional on F_7^2 takes each nonzero pair seven times.
    reps = [v for v in product(range(7), repeat=2) if v < tuple(-z % 7 for z in v)]
    assert len(reps) == 24
    for v in product(range(7), repeat=2):
        if v == (0, 0):
            continue
        sizes = Counter(abs((dot(v, x) + 3) % 7 - 3) for x in reps)
        assert sizes == {0: 3, 1: 7, 2: 7, 3: 7}
        assert sum(k * k * n for k, n in sizes.items()) - 9 > 49
    for i, j in product(range(2), repeat=2):
        assert sum(x[i] * x[j] for x in reps) % 7 == 0
    print("All 48 nonzero functionals and the outer-product identity on the plane")


def intermediate():
    # Extra conditions in the first index-seven code along the indicated path.
    col = [dot(v, H[13]) for v in R]
    for t, target in enumerate((64, 56, 70), 1):
        counts = Counter()
        for c in offsets:
            shift = [7 * (a + b) + t * d for a, b, d in zip(W, c, col)]
            counts.update(squared_lengths(shift, 14, 343))
        assert not counts[343, 0]
        assert sum(v for (s, r), v in counts.items() if s == 343) == target
    print("Of the 64, 56, 70 preliminary norm-343 candidates, none has zero syndrome")


if __name__ == "__main__":
    model()
    recursion()
    plane()
    intermediate()
