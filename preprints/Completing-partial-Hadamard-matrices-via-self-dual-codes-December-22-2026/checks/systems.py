"""Completion spectra. Enumerate groups of fractional parts, up to permutations."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, isqrt, lcm
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

SHAPES = run_path(str(Path(__file__).with_name("angles.py")))["SHAPES"]
D = 10
ZERO = (0,)*D
SIGNS = [(1, *x) for x in product((1, -1), repeat=D-1)]
BOUND = isqrt(D**D)//2**(D-1)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


PERIOD = lcm(*(isqrt(dot(a, a)) for a in SHAPES))
assert BOUND == 195 and PERIOD == 8*9*5*7*11


def axes(p):
    """Cyclic projections at p, up to scaling, signs and permutations."""
    result = set()
    for a in SHAPES:
        if isqrt(dot(a, a)) % p == 0:
            x = (*a, *(0,)*(D-len(a)))
            result.add(min(tuple(sorted(min(t*i % p, -t*i % p) for i in x))
                           for t in range(1, p)))
    return sorted(result)


def relative(a, b):
    """Fix a. Give b arbitrary signs and order, sorting on equal coordinates of a."""
    counts = Counter(b)

    def visit(prefix):
        i = len(prefix)
        if i == D:
            yield prefix
            return
        lower = prefix[-1] if i and a[i] == a[i-1] else -max(b)
        for t in counts:
            if counts[t]:
                counts[t] -= 1
                if t >= lower:
                    yield from visit((*prefix, t))
                if a[i] and t and -t >= lower:
                    yield from visit((*prefix, -t))
                counts[t] += 1

    yield from visit(())


def odd_ok(a, q):
    """Centered magnitude test for a/q in an odd-order group."""
    t = dot(a, a)
    return t >= 2*q*max(a) and (t % 2 == 0 or t >= q*q)


def compatible(a, p, b, r):
    q = lcm(p, r)
    for h in range(1, p//2+1):
        for k in range(1, r):
            c = [(x*h*(q//p)+y*k*(q//r)) % q for x, y in zip(a, b)]
            if not odd_ok([min(x, q-x) for x in c], q):
                return False
    return True


def seeds():
    """Unoriented prime-to-six parts. A group of size q is recorded modulo q."""
    yield (ZERO,)
    types = {p: axes(p) for p in (5, 7, 11)}
    for p, minimum in [(5, 8), (7, 9), (11, 10)]:
        for t in range(1, minimum):
            for a in combinations_with_replacement(range(1, p//2+1), t):
                assert any(not odd_ok([min(x*k % p, -x*k % p) for x in a], p)
                           for k in range(1, p//2+1))
        for a in types[p]:
            yield tuple(tuple(x*k % p for x in a) for k in range(p))
    for p, r in [(11, 7), (11, 5), (7, 5), (5, 5)]:
        tests = survivors = 0
        for a in types[p]:
            for b in types[r]:
                if p == r and a > b:
                    continue
                for c in relative(a, b):
                    if p == r and any(all((h*x-y) % p == 0 for x, y in zip(a, c))
                                      for h in range(1, p)):
                        continue
                    tests += 1
                    if compatible(a, p, c, r):
                        survivors += 1
                        assert p == r == 5
                        yield tuple(tuple(p*((i*x+j*y) % p) for x, y in zip(a, c))
                                    for i, j in product(range(p), repeat=2))
        print("prime pair", p, r, "tested", tests, "survived", survivors)


def orientations(group):
    q = len(group)
    for s in SIGNS:
        if all(dot(x, s) % q == 0 for x in group):
            yield tuple(sorted(tuple((a*b) % q for a, b in zip(x, s)) for x in group))


def lifts(u, q):
    """All odd-sum lifts of u/q of norm at most one, scaled by q."""
    r = tuple(a-q if 2*a > q else a for a in u)
    assert sum(r) % q == 0
    t = dot(r, r)
    if t > q*q:
        return
    if sum(r)//q % 2:
        yield r
    if t == q*q:
        for v in product(*[(x, -x) if 2*x == q else (x,) for x in r]):
            if v != r and sum(v)//q % 2:
                yield v
    elif sum(r)//q % 2 == 0:
        for i, x in enumerate(r):
            if t <= 2*q*abs(x):
                yield (*r[:i], x+q if x <= 0 else x-q, *r[i+1:])


@lru_cache(maxsize=16384)
def valid(u, q):
    return all(dot(v, v) == q*q and abs(sum(v)) == q for v in lifts(u, q))


def equivalent(A, B):
    """Compare successive coordinate projections as multisets, with multiplicity."""
    q = len(A)

    def match(a, b, remaining):
        k = D-len(remaining)
        if not remaining:
            return True
        source = tuple(q*v+x[k] for v, x in zip(a, A))
        key = sorted(source)
        used = set()
        for i in remaining:
            target = tuple(q*v+x[i] for v, x in zip(b, B))
            if target not in used and sorted(target) == key:
                used.add(target)
                if match(source, target, remaining-{i}):
                    return True
        return False

    return match((0,)*q, (0,)*q, set(range(D)))


def extensions(G, p):
    """Index p overgroups. Choose one x from each class of G/pG and lift x/p."""
    q = len(G)
    m = p*q
    H = {tuple(p*a for a in x) for x in G}
    pG = {tuple(a % q for a in x) for x in H}
    todo = set(G)
    groups = list(zip(*G))
    previous = [max((j for j in range(i) if groups[j] == w), default=-1)
                for i, w in enumerate(groups)]

    def choices(residue, prefix=()):
        i = len(prefix)
        start = prefix[previous[i]] if previous[i] >= 0 else 0
        if i == D-1:
            if residue % p >= start:
                yield (*prefix, residue % p)
            return
        for b in range(start, p):
            yield from choices(residue-b, (*prefix, b))

    used = set(H)
    for x in G:
        if x not in todo:
            continue
        todo.difference_update(tuple((a+b) % q for a, b in zip(x, y)) for y in pG)
        if any((PERIOD//p)*a % q for a in x):
            continue
        for digits in choices(-sum(x)//q):
            t = tuple(a+q*b for a, b in zip(x, digits))
            if t in used or not valid(tuple(sorted(t)), m):
                continue
            add = set()
            for y in H:
                z = tuple((a+b) % m for a, b in zip(y, t))
                if not valid(tuple(sorted(z)), m):
                    break
                add.add(z)
            else:
                if p == 3:
                    add |= {tuple(-a % m for a in z) for z in add}
                used.update(add)
                assert len(H | add) == m
                yield tuple(sorted(H | add))


def feasible_span(cols):
    """Does I belong to the rational span of the column outer products?"""
    pairs = list(combinations(range(D), 2))
    basis = {}
    for c in cols:
        row = [c[i]*c[j] for i, j in pairs]+[1]
        for j in range(len(row)):
            a = row[j]
            if not a:
                continue
            if j == len(pairs):
                return True
            if j not in basis:
                basis[j] = row
                break
            b = basis[j]
            row = [b[j]*t-a*u for t, u in zip(row, b)]
            g = gcd(*row)
            if g > 1:
                row = [t//g for t in row]
    return False


def inverse(cols):
    """Invert the first independent D constraints and clear denominators."""
    basis = {}
    for c in cols:
        y = [*c, *(int(i == len(basis)) for i in range(D))]
        for i, b in basis.items():
            y = [t-y[i]*z for t, z in zip(y, b)]
        j = next((k for k in range(D) if y[k]), None)
        if j is None:
            continue
        y = [t/Fraction(y[j]) for t in y]
        for i, b in basis.items():
            basis[i] = [t-b[j]*z for t, z in zip(b, y)]
        basis[j] = y
        if len(basis) == D:
            rows = [basis[k][D:] for k in range(D)]
            den = lcm(*(t.denominator for b in rows for t in b))
            return den, [tuple(int(den*t) for t in b) for b in rows]
    raise AssertionError("insufficient column rank")


def forced_count(cols):
    den, rows = inverse(cols)
    total = 0
    for s in SIGNS:
        v = tuple(dot(b, s) for b in rows)
        if all(abs(dot(v, c)) == den for c in cols):
            total += 1
    return total


def frames(lines):
    edges = [sum(1 << j for j in range(i+1, len(lines)) if not dot(x, lines[j]))
             for i, x in enumerate(lines)]

    def count(mask, k):
        if k == 1:
            return mask.bit_count()
        total = 0
        while mask.bit_count() >= k:
            bit = mask & -mask
            mask -= bit
            total += count(mask & edges[bit.bit_length()-1], k-1)
        return total

    return count((1 << len(lines))-1, D)


def simplices(cols):
    assert len(cols) == 12
    first = [x for x in cols if dot(x, cols[0])]
    second = [x for x in cols if not dot(x, cols[0])]
    assert all(not dot(x, y) for x in first for y in second)
    for block in (first, second):
        assert len(block) == 6
        oriented = [block[0], *(tuple(-a*dot(x, block[0])//2 for a in x) for x in block[1:])]
        assert all(dot(x, x) == 10 for x in oriented)
        assert all(dot(x, y) == -2 for x, y in combinations(oriented, 2))


def systems():
    seen = defaultdict(list)

    def visit(group):
        q = len(group)
        key = tuple(sorted(tuple(sorted(x)) for x in group))
        if any(equivalent(group, G) for G in seen[key]):
            return
        seen[key].append(group)
        if not all(valid(x, q) for x in key):
            return
        lines = [v for u in group for v in lifts(u, q) if sum(v) == q]
        cols = [c for c in SIGNS if all(abs(dot(v, c)) == q for v in lines)]
        if len(cols) < D or not feasible_span(cols):
            return
        # Unit lifts need not generate the whole candidate group.
        if forced_count(cols) == len(lines):
            yield lines, q, cols
        for p in ((2,) if q % 2 == 0 else (3, 2)):
            if p*q <= BOUND:
                for bigger in extensions(group, p):
                    yield from visit(bigger)

    for seed in seeds():
        for group in orientations(seed):
            yield from visit(group)


def main():
    counts = [set() for _ in range(D+1)]
    odd = [set() for _ in range(D+1)]
    pairs = set()
    groups = Counter()
    denominators = defaultdict(set)
    for lines, q, cols in systems():
        c = frames(lines)
        assert c
        groups[q] += 1
        pairs.add((len(lines), c))
        gram = q*q // gcd(q*q, *(dot(x, y) for x in lines for y in lines))
        denominators[c].add(gram)
        width = sum(any(v[j] % q for v in lines) for j in range(D))
        for d in range(width, D+1):
            counts[d].add(c)
            if gram % 2:
                odd[d].add(c)
        if c > 864 or len(lines) >= 200:
            assert (len(lines), c) == (200, 1440)
            simplices(cols)
    print("candidate group orders and multiplicities", sorted(groups.items()))
    print("distinct (line, completion) pairs", len(pairs))
    minimal = defaultdict(list)
    for c, possible in sorted(denominators.items()):
        key = tuple(k for k in sorted(possible) if not any(k > j and k % j == 0 for j in possible))
        minimal[key].append(c)
    for key, values in sorted(minimal.items()):
        print("minimal Gram denominators", key, "for counts", values)
    prior = set()
    for d, cases in enumerate(counts):
        assert prior <= cases
        print("dimension", d, "new counts", sorted(cases-prior), "odd m bound", sorted(odd[d]))
        prior = cases


if __name__ == "__main__":
    main()
