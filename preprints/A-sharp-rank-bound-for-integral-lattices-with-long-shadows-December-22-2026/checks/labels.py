"""Exhaust the binary projection test in four dimensions and
test the character count on all parity-compatible short subgroup chains.
"""

from itertools import product

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

# A point of F_2^4 has index 1,...,15. Sets are packed in 15 bits.
FULL = (1 << 15) - 1
CHARS = [
    sum(((g & a).bit_count() % 2) << (g - 1) for g in range(1, 16)) for a in range(16)
]
LINES = {
    sum(1 << (i - 1) for i in (x, y, x ^ y)) for x in range(1, 16) for y in range(1, x)
}


def weight_test(P):
    """Use all masks, without an a priori restriction on their weights."""
    restrictions = {C & P for C in CHARS}
    for negative in restrictions:
        if not negative:
            continue
        t = negative.bit_count()
        weights = {E.bit_count() for E in restrictions if E and not E & ~negative}
        d = len(weights)
        if 2 * d < t or 2 * t - P.bit_count() > d:
            return False
    return True


def triangles(P):
    """Independently recognize direct sums by counting all relations."""
    lines = [l for l in LINES if not l & ~P]
    rank = 4
    annihilator = sum(not (C & P) for C in CHARS)
    assert annihilator.bit_count() == 1
    rank -= annihilator.bit_length() - 1
    union = 0
    for line in lines:
        if line & union:
            return False
        union |= line
    return rank == P.bit_count() - len(lines)


def binary():
    assert len(LINES) == 35 and len(set(CHARS)) == 16
    passed = [True]
    for P in range(1, FULL + 1):
        # All subspaces are intersections of hyperplanes. A proper
        # intersection has a smaller bit mask and was already tested.
        ok = weight_test(P) and all(passed[P & ~C] for C in CHARS if P & C)
        assert ok == triangles(P)
        passed.append(ok)
    print(
        "Binary configurations", FULL, "passing on every closed subset", sum(passed) - 1
    )


def phases(doubles, flip):
    """Circle characters in units of 1/2^k, with one selected value zero."""
    denominator = 1 << len(doubles)
    values = []
    for i, mask in enumerate(doubles):
        total = sum(a for j, a in enumerate(values) if mask >> j & 1) % denominator
        assert total % 2 == 0
        choices = [total // 2, total // 2 + denominator // 2]
        if i < flip:
            value = denominator // 2
        elif i == flip:
            value = 0
        else:
            value = max(choices)
        assert value in choices and (value == 0) == (i == flip)
        values.append(value)
    return values


def chains():
    count = 0
    cases = 0
    for k in range(1, 7):
        n = 1 << k
        even = [w for w in range(n) if w.bit_count() % 2 == 0]
        # Each next pivot doubles into the earlier subgroup.
        for doubles in product(*([w for w in even if w < (1 << i)] for i in range(k))):
            count += 1
            characters = [phases(doubles, j) for j in range(k)]
            assert phases(doubles, k) == [n // 2] * k
            for mask in even[1:]:
                ids = [i for i in range(k) if mask >> i & 1]
                detected = []
                for j, a in enumerate(characters):
                    total = sum(a[i] for i in ids) % n
                    # The two possible extensions to an outside
                    # label of prescribed double have these phases.
                    options = (total, total + n)
                    assert sum(z != 0 for z in options) == 1 + int(total != 0)
                    if total:
                        detected.append(j)
                assert set(ids[-2:]) <= set(detected)
                cases += 1
        for p in range(k + 1):
            assert (2 * (2 * k - 2 * p) <= 2 * (k - p)) == (p == k)
    print("Index-two chains", count, "nonzero even doubles tested", cases)


if __name__ == "__main__":
    binary()
    chains()
