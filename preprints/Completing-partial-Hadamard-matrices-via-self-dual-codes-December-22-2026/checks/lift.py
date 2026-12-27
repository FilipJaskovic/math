"""Start with one global line and lift locally found neighbours.

At n=756, verify the size from the actual generators modulo 27 and 7,
and check all successive independent additions modulo 7. At both
n=756 and 2268, form all output rows and check their integer Gram matrix.
Also test the width-20 construction at n=380.
"""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Use Python without -O.")

here = Path(__file__).parent
outer = run_path(str(here / "outer.py"))
local = run_path(str(here / "search28.py"))


def phi(X, Y, i, f):
    """Integer formula before the common column signs."""
    return [x * f[0] - y * v for x, y in zip(X[i], Y[i]) for v in f[1:]]


def layers(rows, prime, exponent):
    """Pivot on units, then divide the remaining rows by the prime."""
    modulus = prime**exponent
    A = [[x % modulus for x in r] for r in rows]
    ranks = []
    for _ in range(exponent):
        k = 0
        for j in range(len(A[0]) if A else 0):
            i = next((i for i in range(k, len(A)) if A[i][j] % prime), None)
            if i is None:
                continue
            A[k], A[i] = A[i], A[k]
            inverse = pow(A[k][j], -1, modulus)
            pivot = A[k] = [x * inverse % modulus for x in A[k]]
            for i in range(k + 1, len(A)):
                c = A[i][j]
                if c:
                    A[i] = [(x - c * y) % modulus for x, y in zip(A[i], pivot)]
            k += 1
        ranks.append(k)
        assert all(not x % prime for r in A[k:] for x in r)
        A = [[x // prime for x in row] for row in A[k:]]
        modulus //= prime
    return ranks, sum((exponent - j) * k for j, k in enumerate(ranks))


def extend(basis, row, prime=7):
    """Incremental elimination over a prime field."""
    v = [x % prime for x in row]
    for j, c in enumerate(v):
        if not c:
            continue
        if j not in basis:
            inv = pow(c, -1, prime)
            basis[j] = [x * inv % prime for x in v[j:]]
            return True
        v[j:] = [(x - c * y) % prime for x, y in zip(v[j:], basis[j])]
    return False


def mask(row):
    assert set(row) <= {1, -1}
    return sum((v < 0) << j for j, v in enumerate(row))


def construct(word, full_rank_check):
    X, Y = outer["designs"](word)
    outer["gram"](X, Y, len(word))
    N = len(X)
    n = 27 * N
    C0 = local["start"]()
    first = min(local["fixed"]())
    f = local["sign"](first)
    C1 = local["neighbour"](C0, f)
    assert local["count_lines"](C0) == (0,) and local["count_lines"](C1) == (0, first)
    source = [C1] + [C0] * (N - 1)
    delta = mask(phi(X, Y, 0, f))
    assert n == 756 or n == 2268
    if full_rank_check:
        assert n == 756
        # The multiples of 14 among the generators of K(C) span the
        # whole zero-sum space modulo 27. Column signs preserve indices.
        roots = [(-1,) + tuple(int(j == k) for j in range(27)) for k in range(27)]
        ranks, size = layers((phi(X, Y, i, v) for i in range(N) for v in roots), 3, 3)
        assert ranks == [378, 0, 0] and size == 3 * n // 2
        # Each C is the full image of K(C) modulo 7.
        basis = {}
        for i, C in enumerate(source):
            for v in C:
                extend(basis, phi(X, Y, i, v))
        assert len(basis) == n // 2
        assert not extend(basis, phi(X, Y, 0, f))
        print(
            "Initial n=756. Modulo 27 pivot counts",
            ranks,
            "size 3^" + str(size),
            "and modulo 7 rank",
            len(basis),
        )
    # Select just one local neighbour, lift it everywhere, then request the next.
    stream = local["walk"]()
    assert next(stream) == (None, C0, (0,))
    old = (0,)
    result = {0}
    moves = 0
    for step, (x, D, lines) in enumerate(stream, 1):
        if step == 1:
            assert D == C1 and lines == (0, first)
        assert set(old) < set(lines) and x in lines and x not in old
        for i in range(1 if step == 1 else 0, N):
            if full_rank_check:
                assert extend(basis, phi(X, Y, i, local["sign"](x)))
            for z in set(lines) - set(old):
                v = local["sign"](z)
                assert sum(v) == 0 and all(local["dot"](r, v) % 7 == 0 for r in D)
                lifted = phi(X, Y, i, v)
                line = mask(lifted) ^ delta
                assert line.bit_count() == n // 2
                if full_rank_check:
                    assert not extend(basis, lifted)
                result.add(line)
            moves += 1
        assert len(result) == N * (len(lines) - 1)
        old = lines
    assert len(result) == n and moves == 9 * N - 1
    assert all((u ^ v).bit_count() == n // 2 for u, v in combinations(result, 2))
    if full_rank_check:
        assert len(basis) == n // 2 + moves
    print(
        "Order",
        n,
        "one line to",
        n,
        "in",
        moves,
        "positive moves, all",
        n * (n - 1) // 2,
        "pairs orthogonal.",
    )


def order20():
    # Build the three local stages from the triple and transversal subspaces.
    X, Y, _ = outer["nineteen"]()
    U = [(1,) * 10] + [
        (0,) + tuple(int(j // 3 == i) - 2 for j in range(9)) for i in (0, 1)
    ]
    V = [(1,) * 10] + [
        tuple(int(j == k) - int(j == h) for j in range(10))
        for h in (1, 4, 7)
        for k in (h + 1, h + 2)
    ]

    def dot(v, w):
        return sum(x * y for x, y in zip(v, w))

    assert all(dot(u, v) % 5 == 0 for u in U for v in V)
    C = [tuple(s * x for s in (4, 2) for x in u) for u in U]
    C.extend(tuple(s * x for s in (2, 4) for x in v) for v in V)
    basis = {}
    for i in range(20):
        for row in C:
            extend(basis, phi(X, Y, i, row), 5)
    assert len(basis) == 190
    roots = [(-1,) + tuple(int(i == j) for j in range(19)) for i in range(19)]
    assert layers((phi(X, Y, i, v) for i in range(20) for v in roots), 19, 1) == (
        [190],
        190,
    )

    def decode():
        rows = {(1,) * 10 + (-1,) * 10}
        table = {1: (1, 1), 2: (-1, 1), 3: (1, -1), 4: (-1, -1)}
        for coeff in product(range(5), repeat=len(U) - 1):
            u = [(1 + dot(coeff, a)) % 5 for a in zip(*U[1:])]
            if 0 in u:
                continue
            v = [pow(x, -1, 5) for x in u]
            if any(dot(b, v) % 5 for b in U):
                continue
            x, y = zip(*(table[t] for t in u))
            if sum(x) == sum(y) == 0:
                rows.update([x + y, y + tuple(-t for t in x)])
        return rows

    stages = [decode()]
    for k in (0, 1):
        U.append((0,) + tuple(int(j % 3 == k) - 2 for j in range(9)))
        stages.append(decode())
    assert [len(g) for g in stages] == [1, 7, 19]
    delta = mask(phi(X, Y, 0, next(iter(stages[0]))))
    result = set()
    for i in range(20):
        for k, stage in enumerate(stages):
            before = len(basis)
            for x in sorted(stage):
                v = phi(X, Y, i, x)
                extend(basis, v, 5)
                result.add(mask(v) ^ delta)
            assert len(basis) - before == int(k > 0)
    assert len(basis) == 230
    assert 0 in result and len(result) == 380
    assert all((u ^ v).bit_count() == 190 for u, v in combinations(result, 2))
    print(
        "Order 380. Starting ranks 190 modulo 5 and 19. Counts 20 to 380 in 40 moves."
    )


if __name__ == "__main__":
    order20()
    construct("0", True)
    construct("012", False)
