"""Positive counts with m odd. A single varied block supplies most examples."""

from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

base = run_path(str(Path(__file__).with_name("witnesses.py")))
P = base["paley"](11)
S = [[0]+[1]*11]+[[-1]+[x if i != j else 0 for j, x in enumerate(r[1:])]
                   for i, r in enumerate(P[1:])]
counts = defaultdict(set)


def record(H, omit, rows, expected):
    n = len(H)
    assert n % 8 == 4 and len(H[0]) == n and base["orthogonal"](H)
    assert len(set(omit)) == len(omit) and all(0 <= i < n for i in omit)
    assert all(len(x) == n and set(x) <= {1, -1} for x in rows)
    # The test of membership in the omitted span is by squared projection.
    for y in rows:
        assert sum(sum(x*z for x, z in zip(y, H[i]))**2 for i in omit) == n*n
    assert len(set(rows)) == len(rows) and all(tuple(-t for t in y) not in rows for y in rows)
    assert base["cliques"](rows, len(omit)) == expected, (omit, expected)
    counts[len(omit)].add(expected)


@lru_cache(None)
def product_matrix(cycle):
    perm = list(range(11))
    for k, i in enumerate(cycle):
        perm[i] = cycle[(k+1) % len(cycle)]
    return [tuple(1 if i == j else -S[i][j]*x
                  for j in range(12) for x in P[1+(perm[k] if j == 1 else k)][1:])
            for i in range(12) for k in range(11)]


def product_case(ids, cycle, expected):
    H = product_matrix(cycle)
    # In the untouched blocks any sign in the span must already be a local
    # sign. Enumerate these on the entire 12-coordinate factor.
    keep = [r for i, r in enumerate(P) if i-1 not in ids]
    rows = []
    for local in base["available"](keep):
        v = [sum(a*b for a, b in zip(local, P[i+1])) for i in ids]
        y = [sum(a*H[i][j] for i, a in zip(ids, v)) for j in range(132)]
        if all(abs(t) == 12 for t in y):
            rows.append(tuple(t//12 for t in y))
    record(H, ids, rows, expected)


def goethals_seidel(words):
    V = [tuple(1 if x == "+" else -1 for x in r) for r in words.split()]
    H = []
    for blocks in [[1, 2, 3, 4], [-2, 1, -4, 3], [-3, 4, 1, -2], [-4, -3, 2, 1]]:
        for i in range(9):
            line = []
            for j, t in enumerate(blocks):
                reverse = j != 0 and abs(t) != 1 and abs(blocks[0]) != 1
                for k in range(9):
                    d = k-i if abs(t) == 1 else -i-k
                    line.append((1 if t > 0 else -1)*V[abs(t)-1][(-d if reverse else d) % 9])
            H.append(line)
    return H


def main():
    for d in range(1, 7):
        product_case(range(d), (), 1)
    product_case((0, 1, 2, 3, 4, 6), (), 2)
    for d, choices in [
        (7, [(1, (0, 1)), (2, ())]),
        (8, [(1, (0, 1, 2)), (2, (0, 1)), (8, ())]),
        (9, [(1, (0, 1, 2)), (2, (0, 1, 3)), (6, (0, 1)), (8, (0, 3)), (72, ())]),
        (10, [(1, (0, 1, 2, 3)), (2, (0, 1, 2, 6)), (4, (0, 1, 2)),
              (6, (0, 1, 3)), (8, (0, 1, 10)), (48, (0, 1)), (72, (0, 10)), (1440, ())]),
    ]:
        for c, cycle in choices:
            product_case(range(d), cycle, c)
    masks = """00000 ffc00 f83e0 87bd0 66738 19f34 556cc 2adcc 4b4f2 cb30e
               cc555 b2656 3d15a 93569 2f265 8ce6a 5aa59 56966 61f43 e187c"""
    H20 = [tuple(1-2*(int(w, 16) >> i & 1) for i in range(20)) for w in masks.split()]
    for H, omit, c in [
        (goethals_seidel("+-++--+++ +++-+-+-+ +++--++-+ ++++-+--+"),
         (2, 4, 6, 7, 9, 10, 13, 16, 23, 28), 3),
        (base["paley"](19), (2, 5, 6, 8, 9, 11, 12, 16, 17, 19), 10),
        (H20, range(10), 12),
    ]:
        rows = base["available"]([x for i, x in enumerate(H) if i not in omit])
        record(H, omit, rows, c)
    skew = goethals_seidel("+++++---- +----+--- +---+--+- +--+-+--+")
    assert base["orthogonal"](skew)
    assert all(skew[i][j]+skew[j][i] == 2*int(i == j) for i in range(36) for j in range(36))
    print("Order 36 skew Hadamard matrix verified")
    for d in range(1, 11):
        print("Odd m, missing", d, "witnesses", sorted(counts[d]))


if __name__ == "__main__":
    main()
