"""Check the pair polynomial, including individual negative exponents.

X is a sign kernel. Hamming and ternary use coordinate projections.
The last two models use other linear sign forms to test cancellation
without assuming that the forms arise from external parts.
"""

from collections import Counter, defaultdict
from itertools import product
from math import comb, prod

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")


def sign(i):
    return 1 - 2 * (i % 2)


def walsh(a):
    """Transform a row indexed by difference masks to one indexed by T."""
    n = 1
    while n < len(a):
        for i in range(len(a)):
            if not i & n:
                a[i], a[i + n] = a[i] + a[i + n], a[i] - a[i + n]
        n *= 2


def order(hist, D):
    for k in range(D + 1):
        m = sum(count * (D - 2 * j) ** k for j, count in hist.items())
        assert m >= 0
        if m:
            return k
    raise AssertionError("Moment not found")


def face_test(X, S, pure, counts):
    """Compute every z, its face mass and the two-point data directly."""
    D, sigma = len(X[0]), len(S[0])
    assert all(t in (-1, 1) for s in S for t in s)
    eps = [prod(x) * prod(s) for x, s in zip(X, S)]
    group = Counter()
    for s, e in zip(S, eps):
        group[s] += e
    A = group[S[0]]
    assert len(group) == 1 << sigma and A and set(group.values()) == {A}
    faces, ordinary = Counter(), Counter()
    data = []
    for i, x in enumerate(X):
        for k, y in enumerate(X):
            z = tuple((a - b) // 2 for a, b in zip(x, y))
            h = tuple((a - b) // 2 for a, b in zip(S[i], S[k]))
            j = sum(t * t for t in z)
            mask = sum((t != 0) << l for l, t in enumerate(h))
            d = j - mask.bit_count()
            assert sign(d) == eps[i] * eps[k]
            faces[z, h] += eps[i]
            ordinary[j] += sign(j)
            data.append((i, k, j, d, mask, eps[k]))
            counts["negative pairs"] += d < 0
    assert order(ordinary, D) == sigma
    assert len(faces) == len({z for z, h in faces})
    surviving = {}
    for (z, h), value in faces.items():
        q = sum(t * t for t in h)
        d = sum(t * t for t in z) - q
        if d < 0:
            assert value == 0
            counts["negative faces"] += 1
        if d == 0:
            if value:
                assert h not in surviving and value == (1 << (sigma - q)) * A
                surviving[h] = z
            else:
                counts["canceled zero faces"] += 1
    assert surviving == pure
    counts["pure faces"] += len(surviving)
    return A, data


def averages(phases, sigma):
    # Units of 1/12 turn. The cosine values needed here are all half-integers.
    cos2 = {0: 2, 2: 1, 3: 0, 4: -1, 6: -2, 8: -1, 9: 0, 10: 1}
    totals = [0] * (1 << sigma)
    supports = set()
    for phase in phases:
        supports.add(sum((e % 12 != 0) << i for i, e in enumerate(phase)))
        row = [1]
        for e in phase:
            u = cos2[e % 12]
            row = [a * (2 + u) for a in row] + [a * (2 - u) for a in row]
        for T, v in enumerate(row):
            totals[T] += v
    return totals, supports


def check(name, X, S, pure, twists):
    D, sigma = len(X[0]), len(S[0])
    assert X[0] == (1,) * D and S[0] == (1,) * sigma
    assert (D - sigma) % 2 == 0
    r = (D - sigma) // 2
    counts = Counter()
    A, data = face_test(X, S, pure, counts)
    neg = X.index((-1,) * D)
    for xi, phases in twists:
        assert xi[0] == 1 and set(xi) <= {-1, 1}
        hist = Counter()
        rows = defaultdict(lambda: [0] * (1 << sigma))
        for i, k, j, d, mask, e in data:
            t = xi[i] * xi[k]
            hist[j] += sign(j) * t
            rows[d][mask] += e * t
        rho = order(hist, D)
        for d, row in rows.items():
            walsh(row)
            if d < 0 or d > 2 * r:
                assert not any(row)
        totals, supports = averages(phases, sigma)
        for T, total in enumerate(totals):
            poly = [rows[j][T] for j in range(2 * r + 1)]
            assert poly[0] * len(phases) == A * total
            if T in supports:
                assert total > 0 and D - rho >= r + T.bit_count()
                counts["support tests"] += 1
            parity = sign(D + sigma + T.bit_count()) * xi[neg]
            assert poly == [parity * v for v in reversed(poly)]
            for i in range(rho - sigma + T.bit_count()):
                for a in (1, -1):
                    assert (
                        sum(
                            v * comb(j, i) * a ** (j - i)
                            for j, v in enumerate(poly)
                            if j >= i
                        )
                        == 0
                    )
                    counts["vanishing jets"] += 1
            counts["polynomials"] += 1
        counts["twists"] += 1
    print(name, sorted(counts.items()))
    return counts


def finite(ternary):
    if ternary:
        # L = {u : sum u_i = 0 mod 3}. One chosen axis, H=3Z.
        # All sign characters extend from Z^9. Use S_8 orbit representatives.
        n, k = 9, 1
        X = [x for x in product((1, -1), repeat=n) if x.count(-1) % 3 == 0]
        phases = [(a,) for a in (0, 4, 8)]
        raw = [(a,) + (6,) * l + (0,) * (8 - l) for a in (0, 6) for l in range(9)]
        pure = {(0,): (0,) * n}
    else:
        # L is the mod 2 preimage of the Hamming code. Its first three
        # positions support a line, so H modulo two is {000,111}.
        n, k = 7, 3
        X = [
            x
            for x in product((1, -1), repeat=n)
            if all(prod(x[i - 1] for i in range(1, 8) if i & t) == 1 for t in (1, 2, 4))
        ]
        phases = [h for h in product((0, 6), repeat=3) if sum(h) % 12 == 0]
        pure = {h: h + (0,) * 4 for h in product((-1, 1), repeat=k)}
        pure[(0,) * k] = (0,) * n
        # Quarter turns. Their doubles have to annihilate the binary code.
        raw = [
            tuple(3 * ((t & i).bit_count() % 2) + a for i, a in enumerate(v, 1))
            for t in range(8)
            for v in product((0, 6), repeat=n)
        ]
    twists = {}
    for v in raw:
        num = [sum(a for a, s in zip(v, x) if s == -1) for x in X]
        assert all(j % 6 == 0 for j in num)
        xi = tuple(sign(j // 6) for j in num)
        twists[xi] = [tuple(a + b for a, b in zip(v, h)) for h in phases]
    assert len(twists) == (18 if ternary else 128)
    return check(
        "ternary" if ternary else "Hamming", X, [x[:k] for x in X], pure, twists.items()
    )


def switching(k):
    # Sign code parametrized by t,x_0,...,x_k. Its columns are x_i,t*x_i
    # for every i, plus a second x_i for i>0. Each s_i is the linear
    # form (x_i+t*x_i+x_0-t*x_0)/2. Its Gram matrix on the span is
    # 3I/8+J/2 (the repeated coordinates are averaged), so H=0.
    # On t=-1 all selected signs switch together at a cost of only two.
    X, S = [], []
    for a in product((1, -1), repeat=k + 2):
        t, *x = a
        X.append(tuple(x + [t * b for b in x] + x[1:]))
        S.append(tuple((b + t * b + x[0] - t * x[0]) // 2 for b in x[1:]))
    pure = {(0,) * k: (0,) * (3 * k + 2)}
    # Two points on each circle integrate this multiaffine expansion exactly.
    phases = list(product((0, 6), repeat=k))
    twists = [
        (tuple(sign((a & i).bit_count()) for i in range(len(X))), phases)
        for a in range(len(X))
    ]
    counts = check(f"switching {k}", X, S, pure, twists)
    assert counts["negative pairs"] and counts["negative faces"]
    if k == 5:
        assert counts["canceled zero faces"]


if __name__ == "__main__":
    finite(False)
    finite(True)
    switching(3)
    switching(5)
