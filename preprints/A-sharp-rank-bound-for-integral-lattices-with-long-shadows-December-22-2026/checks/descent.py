"""Compute the four-part enumerator and both of its leading-degree tests."""

from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

m = run_path(str(Path(__file__).with_name("measures.py")))
dot, norm, half, minus, faces, cost = (
    m[k] for k in ("dot", "norm", "half", "minus", "faces", "cost")
)


def pairs(X):
    A = norm(X[0])
    hist = Counter(norm(half(x, minus(y))) for x, y in product(X, repeat=2))
    # H(X,S-X) in ascending powers of X.
    coeff = [
        sum(n * comb(A - j, i - j) * (-1) ** (i - j) for j, n in hist.items() if j <= i)
        for i in range(A + 1)
    ]
    degree = max(i for i, v in enumerate(coeff) if v)
    assert degree == 2 * cost(X) and coeff[degree] > 0
    return hist, coeff[degree]


def direct(X):
    # Choose the first three parts independently and impose orthogonality.
    # The fourth is forced, so no face factorizations are used.
    out = Counter()
    D = norm(X[0])
    for x in X:
        P = [half(x, minus(y)) for y in X]
        orth = {p: [q for q in P if dot(p, q) == 0] for p in P}
        for p in P:
            for q in orth[p]:
                for z in orth[p]:
                    if not dot(q, z):
                        i, j, k = norm(p), norm(q), norm(z)
                        assert i + j + k <= D
                        out[i, j, k, D - i - j - k] += 1
    return out


def substitute(A, total):
    # Expand U=Z-V-X-Y or U=T-V. In both cases store powers of U's
    # replacement variable first, followed by V,X,Y.
    result = Counter()
    for (i, j, k, l), value in A.items():
        for v in range(i + 1):
            coeff = value * comb(i, v) * (-1) ** v
            if not total:
                result[i - v, j + v, k, l] += coeff
                continue
            for a in range(i - v + 1):
                for b in range(i - v - a + 1):
                    result[i - v - a - b, j + v, k + a, l + b] += (
                        coeff * comb(i - v, a) * comb(i - v - a, b) * (-1) ** (a + b)
                    )
    return {p: t for p, t in result.items() if t}


def check(name, X):
    X = tuple(X)
    D = norm(X[0])
    r = cost(X)
    A = direct(X)
    fixed = substitute(A, True)
    assert max(j for i, j, k, l in fixed) == 2 * r
    assert all(k <= r and l <= r for i, j, k, l in fixed if j == 2 * r)
    assert all(j + k <= 3 * r and j + l <= 3 * r for i, j, k, l in fixed)
    lead = {
        (i, k, l): a for (i, j, k, l), a in substitute(A, False).items() if j == 2 * r
    }
    expected = Counter()
    retaining = []
    for _, _, F, rows, _ in faces(X):
        B = tuple(tuple(u - v for u, v in zip(X[row[0]], F[0])) for row in rows)
        _, gamma = pairs(B)
        H, _ = pairs(F)
        if cost(B) == r:
            h = norm(B[0]) - 2 * r
            retaining.append((h, cost(F)))
            for i, v in H.items():
                expected[h, i, norm(F[0]) - i] += gamma * v
    assert expected == lead
    h = min(i for i, k, l in lead)
    q = max(t for i, t in retaining)
    assert h + q <= r
    print(name, "D,r,h,q", (D, r, h, q), "ordered partitions", sum(A.values()))
    return h, q


def main():
    def cube(n):
        return product((1, -1), repeat=n)

    hamming = [
        x
        for x in cube(7)
        if all(sum(x[i - 1] for i in range(1, 8) if i & j) % 4 == 0 for j in (1, 2, 4))
    ]
    assert len(hamming) == 16
    cross = [
        tuple(2 * s * (i == j) for i in range(5)) for j in range(5) for s in (1, -1)
    ]
    assert check("zero", [(0,)]) == (0, 0)
    assert check("unit factors", cube(5)) == (0, 0)
    assert check("norm-three atom", [(1,) * 3, (-1,) * 3]) == (1, 0)
    check("cross", cross)
    check("ternary kernel", [x for x in cube(6) if x.count(-1) % 3 == 0])
    assert check("Hamming", hamming) == (0, 1)
    assert check(
        "Hamming and an atom", [x + (t,) * 3 for x in hamming for t in (1, -1)]
    ) == (1, 1)


if __name__ == "__main__":
    main()
