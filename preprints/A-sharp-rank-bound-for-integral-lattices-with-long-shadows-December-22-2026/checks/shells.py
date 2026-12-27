"""Compute two signed radial shells of O_23 by exact generating functions."""

from collections import Counter
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")

example = run_path(str(Path(__file__).with_name("example.py")))
W = example["W"]
M = example["M"]
choices = example["choices"]
cap = 8 * 23


def tail(t, mask):
    """Track 8 times the norm, 8 times the dot product, and the lift parity."""
    hist = Counter({(0, 0, 0): 1})
    for i, wi in enumerate(W[1:]):
        offset = wi - 2 * t - 4 * (mask >> i & 1)
        new = Counter()
        for (norm, moment, odd), count in hist.items():
            for z, bit in choices(offset, 8, cap - norm):
                new[norm + z**2, moment + wi * z, odd ^ bit] += count
        hist = new
    return hist


def signed_shells():
    even, _, _ = example["golay"]()
    # Coordinate permutations fixing W group masks by weight and intersection.
    types = {}
    for mask in even:
        key = mask.bit_count(), (M & mask).bit_count()
        types.setdefault(key, []).append(mask)
    shells = Counter()
    for t in range(4):
        for orbit in types.values():
            for (size, dot, parity), count in tail(t, orbit[0]).items():
                offset = W[0] - 2 * (t + 2 * parity)
                for z, _ in choices(offset, 8, (cap - size) // 2):
                    n, a = divmod(size + 2 * z**2, 8)
                    u, b = divmod(dot + 2 * W[0] * z, 8)
                    assert a == b == 0 and n in (15, 23)
                    shells[n, u] += count * len(orbit)
    return shells


def main():
    hist = signed_shells()
    sums = {}
    for norm in (15, 23):
        radial = {u: freq for (n, u), freq in hist.items() if n == norm}
        assert all((u - 15) % 2 == 0 and radial[-u] == radial[u] for u in radial)
        assert sum(radial.values()) % (1 << 11) == 0
        signed = {u: freq * (1 - 2 * (((15 - u) // 2) % 2)) for u, freq in radial.items()}
        moments = [sum(w * u**j for u, w in signed.items()) for j in range(12)]
        assert moments[:11] == [0] * 11
        sums[norm] = moments[11]
        print("Characteristic norm, size, degree-11 signed moment:",
              norm, sum(radial.values()), sums[norm])
    assert sums[15] == 7357464576000
    assert sums[23] == -45 * sums[15]


if __name__ == "__main__":
    main()
