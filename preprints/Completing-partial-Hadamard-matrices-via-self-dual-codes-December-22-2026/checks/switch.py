"""A positive nonlocal move at order 380. Verify rows, gains and deficit."""

from collections import Counter, defaultdict
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O.")

direct = run_path(str(Path(__file__).with_name("direct.py")))
outer = run_path(str(Path(__file__).with_name("outer.py")))
dot, reduce_five = direct["dot"], direct["reduce_five"]
v = (0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, -1, -1, 0, -1, -1, 0)
w = (1, 0, 0, 1, 1, -1, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1)
cv = (7, 3, -1, -5, 3, 3, -1, -1, -1, 3, -1, -1, -1, 7, -5, -5, -1, -1, -1, -1)
cw = (-3, -7, -3, 1, 1, 1, 1, 1, 1, -3, -3, -7, 1, 1, 5, 1, 1, 5, 5, 1)


def local():
    base = direct["start_twenty"]()
    old = {0, 0xffc00}
    assert direct["counted"](base) == old
    assert all(abs(a)+abs(b) == 1 for a, b in zip(v, w))
    states = {}
    for z, c, additions in ((v, cv, {0x717c8, 0x8d678, 0x9e1ca, 0xf223a}),
                            (w, cw, {0x1da1e})):
        assert sum(z[:10]) == sum(z[10:]) == 0 and dot(z, z) == 10
        a = next(y for y in base if dot(z, y) % 5)
        t = pow(dot(z, a), -1, 5)
        B = [z]+[direct["minus"](y, a, t*dot(z, y) % 5) for y in base if y != a]
        assert len(reduce_five(base+B)[0]) == 11
        masks = direct["counted"](B)
        assert masks == old | additions
        rows = [direct["sign"](m) for m in masks]
        assert all(dot(v, x) == 0 for x in rows)
        if z == w:
            assert all(dot(w, x) == 0 for x in rows)
        assert sum(c) == 0 and dot(c, c) == 220
        assert len({x % 4 for x in c}) == 1 and c[0] % 2 == 1
        assert all(dot(c, r) % 5 == 0 for r in B)
        states[z] = B, rows
    assert (dot(cv, v), dot(cw, v), dot(cw, w)) == (20, -28, 0)
    return states


def projection(B):
    # The checks for B+<v> are the elements of B perpendicular to v.
    a = next(y for y in B if dot(v, y) % 5)
    t = pow(dot(v, a), -1, 5)
    H = [direct["minus"](y, a, t*dot(v, y) % 5) for y in B if y != a]
    assert len(reduce_five(H)[0]) == 9
    assert all(dot(h, z) % 5 == 0 for h in H for z in B+[v])

    def halves(s, direction):
        ix = [i for i in range(20) if s[i]]
        checks = [tuple(h[i] for i in ix) for h in H]

        def extend(z, u, b, d):
            if b+abs(5-u) > 11:
                return
            if len(z) == 10:
                if abs(d) <= 5 and (s != w or d % 5 == 0):
                    key = bytes(direction*dot(z, row) % 5 for row in checks)
                    yield (key, u), b, d
                return
            for x in range(-3, 4):
                yield from extend(z+(x,), u+x, b+x*x, d+x*s[ix[len(z)]])
        yield from extend((), 0, 0, 0)

    lookup, counts = defaultdict(list), Counter()
    for key, b, e in halves(w, 1):
        lookup[key].append((b, e))
    for (key, u), b, d in halves(v, -1):
        for other, e in lookup.get((key, 5-u), ()):
            if b+other <= 11:
                assert 20*(b+other)-25-2*(d*d+e*e) >= 153
                counts[b+other, abs(d), abs(e)] += 1
    assert counts == {(9, 1, 0): 8, (11, 1, 0): 64, (11, 3, 0): 24}
    print("Projected characteristic candidates", sorted(counts.items()))


def switch(states):
    S = outer["nineteen"]()[1]
    u = [row[1]+row[2] for row in S]
    mask = sum((x != 0) << i for i, x in enumerate(u))
    assert mask == 0x5c1d7 and mask.bit_count() == 11
    assert u[0] == 2 and Counter(map(abs, u)) == {1: 2, 2: 9, 0: 9}

    def signs(direction):
        # All local components and global entries are multiplied by 19.
        F = []
        for i, x in enumerate(u):
            a = 19*(i == 0)-2*x
            f = [a*r+direction*19*(i == 0)*s for r, s in zip(v, w)]
            F.append(f)
            B, rows = states[v if i else w]
            assert not sum(f) and len({t % 2 for t in f}) == 1
            assert all(dot(f, y) % 5 == 0 for y in B)
            assert all(dot(f, y) == 0 for y in rows)
        X = [F[j][0]-sum(S[i][j]*F[i][k] for i in range(20))
             for j in range(20) for k in range(1, 20)]
        assert all(abs(t) == 19 for t in X)
        return X, F

    X, F = signs(1)
    Y, G = signs(-1)
    assert dot(X, Y) == 0 and F[1:] == G[1:]
    assert all(a-b == 38*c for a, b, c in zip(F[0], G[0], w))
    C = [tuple(x-4*y for x, y in zip(cw, w))]+[
        tuple((1 if t > 0 else -1)*x for x in cv) if t else (0,)*20 for t in u[1:]]
    assert sum(dot(x, x) for x in C) == 20*129
    assert sum(dot(x, y) for x, y in zip(C, F)) == -5*19*20
    costs = [4*a*a+16*((2*a+9) % 19-9)**2 for a in range(1, 10)]
    assert costs == [68, 272, 612, 1088, 1396, 928, 596, 400, 340]
    print("Index 19, occupied mask", hex(mask), "off-center costs times 361", costs)


if __name__ == "__main__":
    codes = local()
    switch(codes)
    projection(codes[w][0])
