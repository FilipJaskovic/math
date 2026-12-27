"""Independent checks for the paired-coordinate construction at m=5 and m=25."""

from collections import Counter, defaultdict
from itertools import combinations, product

if not __debug__:
    raise SystemExit("Run without -O.")


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def e(n, i):
    return tuple(int(k == i) for k in range(n))


def minus(x, y, t=1):
    return tuple(a - t * b for a, b in zip(x, y, strict=True))


def paired(r, U, V):
    """Inverse of the change to u,v, omitting a unit factor of two."""
    m = (r*r + 1) // 2
    a = pow(r, -1, m)
    return [
        tuple(c * t % m for c in (1 + s*a, 1 - s*a) for t in row)
        for group, s in ((U, 1), (V, -1)) for row in group
    ]


def reduce_five(rows):
    # Pivot from right to left, then remove each pivot from the whole matrix.
    A = [[t % 5 for t in row] for row in rows]
    pivots = []
    for j in reversed(range(20)):
        k = len(pivots)
        i = next((i for i in range(k, len(A)) if A[i][j]), None)
        if i is None:
            continue
        A[i], A[k] = A[k], A[i]
        inv = pow(A[k][j], -1, 5)
        A[k] = [inv * v % 5 for v in A[k]]
        for i, row in enumerate(A):
            if k != i and row[j]:
                A[i] = [(x - row[j]*y) % 5 for x, y in zip(row, A[k])]
        pivots.append(j)
    assert not any(any(u) for u in A[len(pivots):])
    return A[:len(pivots)], pivots


def sign(mask):
    return tuple(1 - 2*((mask >> i) & 1) for i in range(20))


def counted(rows):
    A, pivots = reduce_five(rows)
    assert len(A) == 10 and all(dot(x, y) % 5 == 0 for x in A for y in A)
    cols = list(zip(*A))
    other = [i for i in range(20) if i not in pivots]
    result = set()
    for vals in product((1, 4), repeat=9):
        x = (1, *vals)
        tail = [dot(x, cols[i]) % 5 for i in other]
        if set(tail) <= {1, 4}:
            mask = sum((v == 4) << i for i, v in zip(pivots + other, (*x, *tail)))
            if mask.bit_count() in (0, 10):
                result.add(mask ^ ((1 << 20) - 1) if mask & 1 else mask)
    return frozenset(result)


def change(B, x):
    x = sign(x)
    a = next(y for y in B if dot(x, y) % 5)
    inv = pow(dot(x, a), -1, 5)
    C = [x] + [minus(y, a, inv * dot(x, y) % 5) for y in B if y != a]
    assert len(reduce_five(B + C)[0]) == 11
    return C


def directions(B, candidates):
    batches = defaultdict(list)
    for m in candidates:
        x = sign(m)
        w = tuple(dot(x, z) % 5 for z in B)
        c = pow(next(v for v in reversed(w) if v), -1, 5)
        batches[tuple(t * c % 5 for t in w)].append(m)
    return list(batches.values())


def start_twenty():
    lines = [tuple(int(j <= i < j+3) for i in range(10)) for j in (1, 4, 7)]
    U = [(1,)*10, minus(lines[1], lines[0]), minus(lines[2], lines[0])]
    V = [(1,)*10] + [
        minus(e(10, i), e(10, j)) for j in (1, 4, 7) for i in (j+1, j+2)
    ]
    return paired(3, U, V)


def order_twenty():
    B = start_twenty()
    old = 1023 << 10
    assert counted(B) == {0, old}
    all_signs = [sum(1 << j for j in t) for t in combinations(range(1, 20), 10)]
    all_signs.remove(old)
    first = directions(B, all_signs)
    tables = [Counter(), Counter()]
    for group in first:
        lost = {(x ^ old).bit_count() != 10 for x in group}
        assert len(lost) == 1
        tables[lost.pop()][len(group)] += 1
    assert tables == [
        {1: 17298, 2: 6336, 3: 324, 4: 162, 6: 27},
        {1: 48502, 2: 5076, 3: 513, 4: 108},
    ]
    endpoints = Counter()
    retained = [v for v in all_signs if (v ^ old).bit_count() == 10]
    for group in first:
        if len(group) < 6:
            continue
        C = change(B, group[0])
        present = counted(C)
        assert present == {0, old, *group}
        candidates = [x for x in retained if all((x ^ y).bit_count() == 10 for y in group)]
        second = directions(C, candidates)
        assert Counter(map(len, second)) == {12: 16}
        for batch in second:
            final = counted(change(C, batch[0]))
            assert final == present.union(batch) and len(final) == 20
            endpoints[final] += 1
    assert Counter(endpoints.values()) == {1: 324, 3: 36}
    print("Width 20 direct basis changes. 324 endpoints occur once and 36 occur three times.")


def covolume(rows, m):
    """Index of span(rows) + m Z^n by integral Euclidean row operations."""
    A = [[t % m for t in row] for row in rows]
    index = 1
    for length in reversed(range(1, len(A[0]) + 1)):
        lead = [m] + [0]*(length - 1)
        tail = []
        for v in A:
            while v[0]:
                q, r = divmod(lead[0], v[0])
                # The remaining coordinate axes m e_j are still available.
                lead, v = v, [r] + [(x - q*y) % m for x, y in zip(lead[1:], v[1:])]
            if any(v):
                tail.append(v[1:])
        index *= lead[0]
        A = tail
    return index


def order_hundred():
    # The first centered vertical line at r=7. Adjoin 5 ell, then ell.
    half, n, m = 50, 100, 25
    ones = (1,) * half
    line = (0,) + tuple(int(i < 7) - pow(7, -1, m) for i in range(49))
    roots = [minus(e(half, i), e(half, 0)) for i in range(1, half)]
    pivot = roots[-1]
    inv = pow(dot(line, pivot), -1, m)
    kernel = [minus(v, pivot, inv * dot(line, v) % m) for v in roots[:-1]]
    previous = None
    for d in (25, 5, 1):
        U = [ones, tuple(d * x for x in line)]
        V = kernel + [tuple(m // d * x for x in pivot)]
        assert all(dot(x, y) % m == 0 for x in U for y in V)
        C = paired(7, U, V)
        assert all(dot(x, y) % m == 0 for x in C for y in C)
        assert covolume(C, m) == m**50
        assert covolume(C + [(1,)*n], m) == m**50
        # First 99 coordinates freely parametrize integral sum-zero vectors.
        K = [tuple(2*t for t in v[:-1]) for v in C] + [(1,)*(n-1)]
        index = 2**(n-2) * m**(n//2-1)
        assert covolume(K, 2*m) == index
        lifted = [v + (-sum(v),) for v in K]
        for x in lifted:
            assert all(dot(x, y) % n == 0 for y in lifted)
            norm = dot(x, x) // n
            assert all((norm - v) % 2 == 0 for v in x)
        if previous is not None:
            C0, K0 = previous
            assert covolume(C0 + C, m) * 5 == m**50
            assert covolume(K0 + K, 2*m) * 5 == index
        previous = C, K
    print("Width 100 over Z/25. Both index-five steps agree on codes and sum-zero lattices.")


if __name__ == "__main__":
    order_twenty()
    order_hundred()
