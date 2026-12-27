"""Recover width 28 by a deterministic rule for prime neighbours. No row list or design input."""

from collections import defaultdict
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Use Python without -O.")

P = 7
N = 4 * P
ONES = (1,) * N


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def sign(mask):
    return tuple(1 - 2 * ((mask >> i) & 1) for i in range(N))


def rref(rows):
    a = [[x % P for x in row] for row in rows]
    pivots = []
    for j in range(len(a[0])):
        k = len(pivots)
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        inv = pow(a[k][j], -1, P)
        a[k] = [x * inv % P for x in a[k]]
        for i, row in enumerate(a):
            if k != i and row[j]:
                a[i] = [(x - row[j] * y) % P for x, y in zip(row, a[k])]
        pivots.append(j)
    assert not any(any(row) for row in a[len(pivots) :])
    return tuple(tuple(r) for r in a[: len(pivots)]), pivots


def neighbour(B, x):
    proj = [dot(row, x) % P for row in B]
    j = next(j for j, v in enumerate(proj) if v)
    v = pow(proj[j], -1, P)
    rows = [
        tuple((a - v * proj[i] * b) % P for a, b in zip(row, B[j]))
        for i, row in enumerate(B)
        if i != j
    ]
    D, _ = rref([x] + rows)
    assert len(D) == N // 2
    assert all(dot(a, b) % P == 0 for a in D for b in D)
    assert len(rref(B + D)[0]) == N // 2 + 1
    return D


def start():
    u, v = next(
        (u, v) for u in range(P) for v in range(P) if (1 + u * u + v * v) % P == 0
    )
    B = tuple(
        (0,) * (4 * j) + r + (0,) * (N - 4 * j - 4)
        for j in range(P)
        for r in ((1, 0, u, v), (0, 1, -v, u))
    )
    return neighbour(B, ONES)


def count_lines(B):
    D, J = rref(B)
    assert len(J) == N // 2 and J[0] == 0
    rest = [j for j in range(N) if j not in J]
    cols = [tuple(row[i] for row in D) for i in rest]
    masks = []
    for tail in product((-1, 1), repeat=len(J) - 1):
        x = (1,) + tail
        vals = list(x)
        for col in cols:
            t = dot(x, col) % P
            if t not in (1, P - 1):
                break
            vals.append(1 if t == 1 else -1)
        else:
            if sum(vals) in (0, N):
                masks.append(sum((v < 0) << j for v, j in zip(vals, J + rest)))
    assert 0 in masks
    assert all((a ^ b).bit_count() == N // 2 for a, b in combinations(masks, 2))
    return tuple(sorted(masks))


def candidates(lines):
    """Meet in the middle on Hamming distances, in increasing mask order."""
    k = N // 2
    table = defaultdict(list)
    for x in range(0, 1 << k, 2):
        table[tuple((x ^ (r & ((1 << k) - 1))).bit_count() for r in lines)].append(x)
    for y in range(1 << k):
        target = tuple(k - (y ^ (r >> k)).bit_count() for r in lines)
        for x in table.get(target, ()):
            yield x + (y << k)


def rotate(x):
    pieces = [(x >> (4 * j)) & 15 for j in range(P)]
    order = (0, 3, 1, 2, 6, 4, 5)
    return sum(pieces[j] << (4 * i) for i, j in enumerate(order))


def triples(lines):
    for x in candidates(lines):
        y = rotate(x)
        z = rotate(y)
        if x < min(y, z) and (y ^ x).bit_count() == N // 2:
            yield x, y, z


def fixed():
    for a, b, c in product(range(0, 16, 2), range(16), range(16)):
        x = sum(v << (4 * j) for j, v in enumerate((a, b, b, b, c, c, c)))
        if x.bit_count() == N // 2:
            yield x


def fits(x, lines):
    return all((x ^ r).bit_count() == N // 2 for r in lines)


def walk():
    """Choose one orbit at a time. Every chosen neighbour is permanent."""
    code = start()
    lines = count_lines(code)
    assert lines == (0,)
    yield None, code, lines
    for choose in (min, max):
        eligible = [v for v in fixed() if fits(v, lines)]
        assert len(eligible) == (210 if choose is min else 72)
        x = choose(eligible)
        code = neighbour(code, sign(x))
        current = count_lines(code)
        assert x in current and set(lines) < set(current)
        lines = current
        yield x, code, lines
    assert len(lines) == 4 and all(rotate(x) == x for x in lines)
    sizes = []
    while len(lines) < N:
        pool = list(triples(lines))
        sizes.append(len(pool))
        for x in pool[0]:
            if x in lines:
                continue
            assert fits(x, lines)
            code = neighbour(code, sign(x))
            current = count_lines(code)
            assert x in current and set(lines) < set(current)
            lines = current
            yield x, code, lines
        assert all(rotate(x) in lines for x in lines)
    assert sizes == [46656, 1209, 66]


def replay(path):
    """Check all steps again from the original code and the added residues."""
    base = path[0][1]
    old = ()
    for i, (_, code, lines) in enumerate(path):
        assert len(rref(base + code)[0]) == N // 2 + i
        assert set(old) < set(lines)
        assert all(dot(sign(x), row) % P == 0 for x in lines for row in code)
        if i:
            assert len(rref(path[i - 1][1] + code)[0]) == N // 2 + 1
        old = lines
    assert len(old) == N
    assert all(dot(sign(x), sign(y)) == 0 for x, y in combinations(old, 2))


def permute(word, swap):
    """Cycle the last three entries in blocks 1 and 6. Optionally swap blocks 0,1."""
    w = list(word)
    for i in (1, 6):
        a, b, c = w[4 * i + 1 : 4 * i + 4]
        w[4 * i + 1 : 4 * i + 4] = [c, a, b]
    if swap:
        w[:8] = w[4:8] + w[:4]
    return tuple(w)


def changed_mask(x, swap):
    y = permute(sign(x), swap)
    return sum((c != y[0]) << i for i, c in enumerate(y))


def main():
    path = list(walk())
    replay(path)
    counts = [len(c) for _, _, c in path]
    assert counts == [1, 2, 4, 5, 7, 8, 9, 10, 14, 28]
    print("Nine moves, no backtracking. Counts", *counts)
    for begin, swap in [(0, True), (1, False)]:
        initial = path[begin][1]
        assert rref([permute(row, swap) for row in initial])[0] == initial
        changed = {changed_mask(x, swap) for x in path[-1][2]}
        assert set(path[-1][2]) & changed == set(path[begin][2])
    print("Both starts have completions with only the initial lines in common.")


if __name__ == "__main__":
    main()
