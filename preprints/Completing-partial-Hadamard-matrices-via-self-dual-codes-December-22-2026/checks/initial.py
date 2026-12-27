"""Short relations and column types when the initial multiplier equals the prime."""
from itertools import product, combinations
from pathlib import Path
from runpy import run_path
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run without -O.")

outer = run_path(str(Path(__file__).with_name("outer.py")))


def block_costs(p):
    # The moment transform is invertible. Store prefixes of centered lifts.
    cost = [{(): 0}] + [{} for _ in range(p)]
    decode = {}
    power = [[pow(i, k, p) for i in range(p)] for k in range(p)]
    for x in product(range(-(p//2), p//2+1), repeat=p):
        w = sum(a*a for a in x)
        if w > 2*p:
            continue
        key = ()
        for f, row in zip(cost[1:], power):
            key += (sum(a*b for a, b in zip(row, x)) % p,)
            f[key] = min(w, f.get(key, w))
        assert key not in decode
        decode[key] = x
    return cost, decode


def action(block, p):
    # The function 1-(x-i)^(p-1) is the indicator of i modulo p.
    out = []
    for k in range(p):
        value = [sum(pow(j, k, p)*a for j, a in enumerate(row)) % p for row in block]
        coeff = [((sum(value) if r == 0 else 0)
                  - sum(v*pow(i, p-1-r, p) for i, v in enumerate(value))) % p
                 for r in range(p)]
        assert all(not c for c in coeff[k+1:])
        assert all(sum(a*pow(i, r, p) for r, a in enumerate(coeff)) % p == v
                   for i, v in enumerate(value))
        out.append(coeff)
    return out


def solve(M, target, order, p):
    rows = [[r[i] for i in order]+[t] for r, t in zip(M, target)]
    pivots = []
    for j in range(len(order)):
        k = len(pivots)
        r = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if r is None:
            continue
        rows[k], rows[r] = rows[r], rows[k]
        inv = pow(rows[k][j], -1, p)
        rows[k] = [x*inv % p for x in rows[k]]
        for i, row in enumerate(rows):
            if k != i and row[j]:
                rows[i] = [(x-row[j]*y) % p for x, y in zip(row, rows[k])]
        pivots.append(j)
    assert len(pivots) == 2*p
    if any(row[-1] for row in rows[2*p:]):
        return None
    free = [j for j in range(len(order)) if j not in pivots]
    return [order[j] for j in pivots], [order[j] for j in free], [
        [r[-1]] + [-r[j] % p for j in free] for r in rows[:2*p]]


def extensions(equations, target, costs, budget, split, p):
    # Enumerate free entries in increasing cost, recover pivots by elimination.
    lower = [min(c) for c in costs]
    left = budget-sum(lower)
    if left < 0:
        return
    extra = [[x-w for x in row] for row, w in zip(costs, lower)]
    n = 4*p
    if split:
        first = outer["pivots"](equations, p)
        last = [i for i in range(n) if i not in first]
        orders = (first+last, last+first)
    else:
        orders = [sorted(range(n), key=lambda i: sorted(extra[i]))]
    for side, order in enumerate(orders):
        elim = solve(equations, target, order, p)
        if elim is None:
            return
        piv, free, co = elim
        if split:
            assert piv == order[:2*p]
        x = [0]*n
        # Each byte sums at most (2p+1)(p-1) < 256, so carries cannot occur.
        def pack(j, a):
            return int.from_bytes(bytes(a*r[j] % p for r in co), 'little')

        tries = [sorted((d, a, pack(j+1, a)) for a, d in enumerate(extra[i]) if d <= left)
                 for j, i in enumerate(free)]
        pivot_cost = [extra[i] for i in piv]

        def fill(j, avail, totals):
            if j < len(free):
                for w, a, v in tries[j]:
                    if w > avail:
                        break
                    x[free[j]] = a
                    yield from fill(j+1, avail-w, totals+v)
                return
            limit = avail+(left-left//2 if split else 0)
            spent = 0
            values = totals.to_bytes(2*p, 'little')
            for row, a in zip(pivot_cost, values):
                spent += row[a % p]
                if spent > limit:
                    return
            if side and spent <= left//2:
                return
            for i, a in zip(piv, values):
                x[i] = a % p
            yield tuple(x)

        yield from fill(0, left//2 if split else left, pack(0, 1))


def relations(p):
    X, Y = outer["designs"](outer["WORDS"][(p-1)//2], p)
    n = 4*p
    A = [[action([row[p*j:p*(j+1)] for row in Y[p*i:p*(i+1)]], p)
          for i in range(n)] for j in range(n)]
    cost, decode = block_costs(p)
    counts = [0]*(p+1)

    def visit(k, prefix):
        counts[k] += 1
        if k == p:
            v = sum((decode[x] for x in prefix), ())
            y = [sum(a*b for a, b in zip(v, row)) for row in zip(*Y)]
            w = sum(a*a for a in v)
            assert all(t % p == 0 for t in y)
            assert not w or (p == 5 and w == 10 and max(map(abs, y)) == 10)
            return
        rows = [[block[k][k] for block in row] for row in A]
        target = [-sum(sum(a*b for a, b in zip(x, block[k]))
                       for x, block in zip(prefix, row)) % p for row in A]
        table = [[cost[k+1].get(x+(a,), 2*p+1) for a in range(p)] for x in prefix]
        for more in extensions(rows, target, table, 2*p, not any(map(any, prefix)), p):
            visit(k+1, tuple(x+(a,) for x, a in zip(prefix, more)))
    visit(0, ((),)*n)
    assert counts == {5: [1, 153, 121, 11, 11, 11], 7: [1, 69, 43, 1, 1, 1, 1, 1]}[p]
    if p == 7:
        rows = [r[::7] for r in X[::7]]
        assert len(outer["pivots"](rows, 2)) == 28
        assert [min(sum(sum(col) % 2 for col in zip(*sub))
                    for sub in combinations(rows, i)) for i in (1, 2, 3)] == [7, 6, 9]
    print("Moment prefixes at", p, counts)


@lru_cache(None)
def split(n, d):
    if d == 1:
        return [(n,)]
    return [(i,)+u for i in range(n+1) for u in split(n-i, d-1)]


def gram(a, b, m, corner):
    # Return 2G. With a seven the two classes begin at indices 0 and 2.
    def label(i, j):
        if i == j:
            return 0
        if (i < a) == (j < a):
            return 4
        if corner:
            if {i, j} == {0, 2}:
                return 7
            return corner if {i, j} == {1, 3} else 3
        return 3 if abs(i-j) == a and min(i, j) < m else 5
    return [[98-27*label(i, j) for i in range(a+b)] for j in range(a+b)]


def dot(x, y):
    return sum(u*v for u, v in zip(x, y, strict=True))


def allowed(a, b, m, corner=0):
    K = gram(a, b, m, corner)

    def apply(x):
        return [dot(x, q) for q in K]

    for x in split(7, a):
        if not corner and sorted(x[m:]) != list(x[m:]):
            continue
        for y in split(7, b):
            if not corner:
                pairs = list(zip(x[:m], y[:m]))
                if sorted(y[m:]) != list(y[m:]) or sorted(pairs) != pairs:
                    continue
            t = x+y
            S = apply(t)
            e = dot(t, S)
            if e % 7 or e <= 0:
                continue
            for z in split(13, a+b):
                if 14*(e-dot(S, z)) != e:
                    continue
                n = tuple(u+v for u, v in zip(t, z))
                beta = tuple(u-v for u, v in zip(t, z))
                if min(n) and e == 7*dot(beta, apply(beta)):
                    assert e % 14 == 0
                    yield t, n, e//14


def local(t, n):
    choices = [[i for i in range(-3, 4) if i*i*v <= 14] for v in n]
    return [x for x in product(*choices)
            if dot(t, x) == 0 and dot(n, x)**2+sum(i*i*v for i, v in zip(x, n)) == 14]


def triples():
    counts = []
    for b in (1, 2, 3):
        for m in range(1, b+1):
            count = 0
            for t, n, _ in allowed(3, b, m):
                count += 1
                rows = local(t, n)
                assert any(all((u[i]-u[j]) % 2 == 0 for u in rows)
                           for i, j in combinations(range(len(n)), 2))
            counts.append(count)
    assert counts == [2, 7, 8, 6, 20, 34]
    print("Multiplicities with a class of three", counts)


def sevens():
    counts = []
    for b, corner in [(1, 7), (2, 5), (2, 7)]:
        count = 0
        for t, n, r in allowed(2, b, 0, corner):
            count += 1
            assert r == 49
            assert t[:b] == t[2:] and (b == 2 or t[0] == 7)
            assert sum(abs(i-j) for i, j in zip(n[:2], n[2:]+(0,))) == 1
        counts.append(count)
    assert counts == [1, 0, 216]
    print("Multiplicities with a label seven", counts)


if __name__ == "__main__":
    relations(5)
    relations(7)
    triples()
    sevens()
