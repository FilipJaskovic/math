"""Small split modules and the elementary divisors of Sylvester incidences."""
from collections import Counter
from itertools import combinations, product
from math import comb, prod

if not __debug__:
    raise SystemExit("Run without -O.")


def add(x, y, m):
    return tuple((u+v) % m for u, v in zip(x, y, strict=True))


def singular_groups(m, r):
    # Grow a subgroup by one isotropic generator. Include nonfree subgroups.
    def q(v):
        return sum(a*b for a, b in zip(v[:r], v[r:])) % m

    zero = (0,)*(2*r)
    vectors = [v for v in product(range(m), repeat=2*r) if not q(v)]
    orth = {u: {v for v in vectors if not q(add(u, v, m))} for u in vectors}
    todo = {frozenset([zero]): ()}
    done = {}
    while todo:
        H, basis = todo.popitem()
        done[H] = basis
        for u in set.intersection(*(orth[x] for x in H))-H:
            K = set(H)
            v = u
            while v not in H:
                K.update(add(v, h, m) for h in H)
                v = add(v, u, m)
            A = frozenset(K)
            if A not in done:
                todo[A] = basis+(u,)
    return done


def layers(H, p, e, m):
    out = []
    for _ in range(e):
        K = {tuple(p*t % m for t in h) for h in H}
        d = 0
        while len(K)*p**d < len(H):
            d += 1
        assert len(K)*p**d == len(H)
        out.append(d)
        H = K
    assert len(H) == 1
    return tuple(out)


def gaussian(n, k, p):
    return prod(p**n-p**i for i in range(k)) // prod(p**k-p**i for i in range(k))


def split(p, e, r):
    m = p**e
    groups = singular_groups(m, r)
    types = {A: layers(A, p, e, m) for A in groups}
    targets = [T for T in groups if len(T) == m**r]
    assert targets and (e == 1 or any(types[T][0] > r for T in targets))
    free = [T for T in targets if types[T][0] == r]
    # The largest r elementary divisors occupy min(r, d) cells per layer.
    for A, profile in types.items():
        limit = p**sum(min(r, d) for d in profile)
        assert all(limit % (len(A)//len(A & T)) == 0 for T in targets)
        assert max(len(A)//len(A & T) for T in free) == limit

    graphs = []
    zero = (0,)*r
    for entries in product(range(m), repeat=comb(r, 2)):
        S = [[0]*r for _ in range(r)]
        for (i, j), a in zip(combinations(range(r), 2), entries, strict=True):
            S[i][j], S[j][i] = a, -a % m
        graphs.append(tuple(tuple(row) for row in S))

    counts = Counter()
    for A, basis in groups.items():
        if any(u[:r] != zero for u in basis):
            continue
        d = types[A]
        counts[d] += 1
        # The fiber of any attainable prescription has the size of the zero fiber.
        exact = sum(all(sum(a*b for a, b in zip(row, u[r:])) % m == 0
                        for row in S for u in basis) for S in graphs)
        power = sum(v*r-v*(v+1)//2 for v in d)
        assert exact*p**power == len(graphs)
    for d, total in counts.items():
        pairs = zip(d, d[1:]+(0,), strict=True)
        assert total == prod(p**(b*(r-a))*gaussian(r-b, a-b, p) for a, b in pairs)
        assert total <= 4**sum(a > 0 for a in d) * p**sum(a*(r-a) for a in d)
    return len(groups), len(targets), sum(counts.values())


def sylvester(e):
    m = 2**e
    n = 4*m
    # Subtract row zero of the incidence matrix and remove the constant class.
    A = [[(i & j).bit_count() % 2 for i in range(1, n)] for j in range(1, n)]
    lengths = []
    while m > 1 and A:
        hit = next(((i, j) for i, row in enumerate(A)
                    for j, a in enumerate(row) if a % 2), None)
        if hit is None:
            m //= 2
            A = [[a//2 for a in row] for row in A]
            continue
        i, j = hit
        row = A.pop(i)
        inv = pow(row.pop(j), -1, m)
        pivot = [inv*t % m for t in row]
        for k, values in enumerate(A):
            a = values.pop(j)
            if a:
                A[k] = [(u-a*v) % m for u, v in zip(values, pivot, strict=True)]
        lengths.append(m.bit_length()-1)
    assert Counter(lengths) == {e+1-j: comb(e+2, j) for j in range(1, e+1)}
    r = n//2-1
    assert sum(lengths) == e*r and lengths == sorted(lengths, reverse=True)
    total = sum(lengths[:r])
    assert 0 <= 2*total-r*e and (2*total-r*e)**2 <= n*n*(e+2)
    a = e+2
    assert 2*total == r*e + a*(comb(a-1, (a-1)//2)-1)
    return total


if __name__ == "__main__":
    for p, e, r in [(2, 1, 3), (3, 1, 3), (2, 2, 2)]:
        print("Modulus, half-rank, singular groups, self-dual groups, graph fibers",
              p**e, r, *split(p, e, r))
    print("Sylvester index exponents at orders 8 to 256", [sylvester(e) for e in range(1, 7)])
