"""Classify the local columns possible in a difference at width 28."""

from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O.")

local = run_path(str(Path(__file__).with_name("gains.py")))
rref = run_path(str(Path(__file__).with_name("search28.py")))["rref"]
dot, A, R = local["dot"], local["H"][:5], local["R"]


def classify():
    # Move infinity to the last place. Work on (V-a*1)/2 mod 7 for all a at once.
    G, pivots = rref([r[1:]+r[:1] for r in R])
    assert pivots == list(range(14))
    cols = list(zip(*G))[14:27]
    digits = (-1, 0, 1)
    # The first seven variables index a bit set. Filter it by the other thirteen columns.
    first = list(product(digits, repeat=7))
    tests = []
    for c in cols:
        parts = [0]*7
        for i, x in enumerate(first):
            parts[dot(c[:7], x) % 7] |= 1 << i
        tests.append([sum(parts[(a-t) % 7] for a in digits) for t in range(7)])
    results = Counter()
    for y in first:
        survivors = (1 << len(first))-1
        for c, mask in zip(cols, tests, strict=True):
            survivors &= mask[dot(c[7:], y) % 7]
            if not survivors:
                break
        while survivors:
            bit = survivors & -survivors
            survivors -= bit
            u = first[bit.bit_length()-1]+y
            z = u+tuple((dot(c, u)+3) % 7-3 for c in cols)
            assert all(t in digits for t in z)
            a, rest = divmod(-sum(t for t, b in zip(z, A[1][1:]) if b == -1), 7)
            if rest or a < 0:
                continue
            v = [a+2*t for t in z]
            v.insert(0, -sum(v))
            if any(dot(v, b) for b in A):
                continue
            assert not any(dot(v, b) % 7 for b in R)
            results[a, v[0], dot(v, v)] += 1
    assert results == {
        (0, 0, 0): 1, (0, -4, 112): 1, (0, 4, 112): 1,
        (0, -6, 112): 12, (0, 6, 112): 12, (2, 0, 0): 1,
    }
    print("Width 28, (column shift, first entry, square) and counts", sorted(results.items()))


if __name__ == "__main__":
    classify()
