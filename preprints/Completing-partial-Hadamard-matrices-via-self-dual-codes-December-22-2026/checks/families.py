"""Two-block congruences, class records and the alternating-matrix estimate."""

from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

construct = run_path(str(Path(__file__).with_name("witnesses.py")))


def matrix(n):
    return construct["paley"](n-1) if n & (n-1) else construct["walsh"](n)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def left_inverse(rows, m):
    """Row-reduce the restriction map, carrying the operations on the right."""
    h, k = len(rows[0]), len(rows)
    A = [list(c) + [int(i == j) for j in range(h)]
         for i, c in enumerate(zip(*rows))]
    for j in range(k):
        a = next(i for i in range(j, h) if gcd(A[i][j], m) == 1)
        A[a], A[j] = A[j], A[a]
        u = pow(A[j][j], -1, m)
        A[j] = [u*x % m for x in A[j]]
        for i in range(h):
            if i != j:
                A[i] = [(x-A[i][j]*y) % m for x, y in zip(A[i], A[j], strict=True)]
    V = [r[k:] for r in A[:k]]
    assert all(dot(v, c) % m == int(i == j)
               for i, v in enumerate(V) for j, c in enumerate(rows))
    return V


def sample(m, permute=False):
    delta = 1 if m % 2 else 4 if m % 4 else 2
    n, h = 4*m, 2*(m-delta)
    A, B = matrix(h), matrix(n-h)
    if permute:
        assert n == 32
        # The signed reordering produces distinct signs with the same record.
        selected = (0, 3, 8, -19, 12, 1, 7, -15, -6, 14, -18)
        B = [tuple(x if j >= 0 else -x for x in B[abs(j)]) for j in selected] + [
            row for i, row in enumerate(B) if i not in set(map(abs, selected))]
    k = h-1
    F = [A[i]+B[i] for i in range(k)]
    C = [tuple((1+x)//2 for x in row) for row in F]
    assert F[0] == (1,)*n and all(dot(r, s) == 0 for r, s in combinations(F, 2))
    V = left_inverse([row[:h] for row in C], m)
    extra = A[k:-1], B[k:-1]
    ell = [d for d in range(2, m+1) if m % d == 0]
    seen, keys, counts = set(), {}, Counter()
    # Enumerate exactly the balanced signs of order less than m modulo C.
    for u in product((0, 1), repeat=h):
        coeff = tuple(dot(v, u) % m for v in V)
        lift = tuple(dot(coeff, c) for c in zip(*C))
        for l in ell:
            if any((lift[i]-b) % l for i, b in enumerate(u)):
                continue
            c = tuple(z % l for z in lift)
            if max(c) != 1 or sum(c) != n//2 or c in seen:
                continue
            seen.add(c)
            x = tuple(2*b-1 for b in c)
            outside = [i for i, f in enumerate(F) if dot(f, x)]
            e = gcd(m, *(a-b for a, b in zip(c, lift, strict=True)))
            t = m//e
            # The largest subset perpendicular to x gives the smallest order.
            j = m//gcd(e, *(coeff[i] for i in outside))
            assert j*j % (m//gcd(m, 2)) == 0
            counts[t] += 1
            if t == 1:
                assert x in F or tuple(-b for b in x) in F
            record = [t, sum(x[:h]) % 4, *(dot(x, f) for f in F)]
            for H, G, y in ((A, extra[0], x[:h]), (B, extra[1], x[h:])):
                U = H[:k]+G
                corr = [dot(y, f) for f in U]
                record.extend(corr[k:])
                record.extend(len(H)*z-dot(col, corr) for col, z in zip(zip(*U), y))
            assert all(a % (2*e) == 0 for a in record[2:])
            residue = tuple((b-a) % m for a, b in zip(lift, c, strict=True))
            assert keys.setdefault(tuple(record), residue) == residue
    assert counts[1] == 2*(k-1) and all(t < m and v <= 2**h for t, v in counts.items())
    if permute:
        assert len(keys) < len(seen)
        print("Signed order 32 sample, signs and distinct records", len(seen), len(keys))
    else:
        print("order", n, "K", k, "balanced signs by proper order", sorted(counts.items()))
    return len(seen), len(keys)


def probability(m):
    """Exhaust rank-three alternating matrices, varying the exposed coordinates."""
    checked = 0
    for v in product(range(m), repeat=3):
        t = m//gcd(m, *v)
        images = [((a*v[1]+b*v[2]) % m, (-a*v[0]+c*v[2]) % m, (-b*v[0]-c*v[1]) % m)
                  for a, b, c in product(range(m), repeat=3)]
        for g in range(1, 4):
            sizes = Counter(u[-g:] for u in images)
            assert all(m//gcd(m, *u, *v) == t and w*t**(g-1) <= m**3
                       for u, w in sizes.items())
            checked += len(sizes)
    return checked


if __name__ == "__main__":
    total = [sample(m) for m in range(3, 10)]
    print("Signs and records", sum(c for c, _ in total), sum(r for _, r in total))
    sample(8, permute=True)
    print("Alternating matrix fibers", sum(probability(m) for m in range(2, 10)))
