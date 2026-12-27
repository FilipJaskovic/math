"""Labelled endpoints of the deterministic width-28 path, and disjoint subfamilies."""

from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

source = run_path(str(Path(__file__).with_name("search28.py")))


def rotate(b):
    # The four output bits in increasing significance are the old bits 0,2,3,1.
    return (b & 1) | ((b >> 1) & 6) | ((b & 2) << 2)


ROT = [(b, rotate(b), rotate(rotate(b))) for b in range(16)]


def blocks(mask):
    return tuple((mask >> (4*i)) & 15 for i in range(7))


def image(x, destinations, rotations):
    mask = sum(ROT[b][u] << (4*j) for b, j, u in zip(x, destinations, rotations, strict=True))
    return mask if mask % 2 == 0 else mask ^ ((1 << 28)-1)


def signature(x):
    return min(tuple(sorted(min(ROT[b ^ t]) for b in x)) for t in (0, 15))


def stabilizers(path):
    assert [path[i][0] for i in range(1, 4)] == [0xfff6, 0xccccccc, 0x03f09de]
    endpoint = set(path[-1][2])
    assert {source["rotate"](x) for x in endpoint} == endpoint
    sig = Counter(signature(blocks(x)) for x in endpoint)
    assert [sig[signature(blocks(path[i][0]))] for i in range(1, 4)] == [1, 2, 3]
    assert 0xaaaaaaa in endpoint
    x = blocks(path[1][0])
    y = blocks(path[3][0])
    assert x == (6, 15, 15, 15, 0, 0, 0)
    assert y == (14, 13, 9, 0, 15, 3, 0)
    assert all(len(set(ROT[b])) == 3 for b in (6, 12, 13, 9, 3))
    assert all(len({min(ROT[b]) for b in triple}) == 3 for triple in (y[1:4], y[4:]))
    assert factorial(7)*3**7//3 == 3674160 and factorial(3)**2*3**6//3 == 8748
    print("Width 28: orbit sizes 3674160 and 8748, endpoint stabilizer 3")


def one_line(rows):
    used = set()
    for i, t in product(range(7), range(3)):
        for A in combinations([k for k in range(7) if k != i], 3):
            dst = (i,) + A + tuple(k for k in range(7) if k != i and k not in A)
            for u in product(range(3), repeat=6):
                if not any(image(x, dst, (t,)+u) in used for x in rows):
                    used.update(image(x, dst, (t,)+u) for x in rows)
                    break
            else:
                raise AssertionError((i, t, A))
    assert len(used) == 420*27


def two_lines(rows):
    used = set()
    shifts = "000 001 101 100 121 111 011 021 002 220 022 110".split()
    patterns = product(permutations((2, 3)), permutations((4, 5, 6)))
    for (a, b), z in zip(patterns, shifts, strict=True):
        dst = (0, 1) + a + b
        for u, v, w in product(range(3), repeat=3):
            right = (u+v+w, u+v-w, u-v+w)
            turns = (0, u, v, w) + tuple((c+int(t)) % 3 for c, t in zip(right, z, strict=True))
            r = tuple(turns[i] for i in dst)
            used.update(image(x, dst, r) for x in rows)
    assert len(used) == 324*26


if __name__ == "__main__":
    path = list(source["walk"]())
    source["replay"](path)
    stabilizers(path)
    first, second = path[0][2], path[1][2]
    endpoint = path[-1][2]
    one_line([blocks(x) for x in endpoint if x not in first])
    two_lines([blocks(x) for x in endpoint if x not in second])
    print("Disjoint outside the initial set: 420 and 324 completions")
