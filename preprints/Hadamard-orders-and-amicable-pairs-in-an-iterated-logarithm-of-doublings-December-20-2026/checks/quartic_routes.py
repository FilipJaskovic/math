"""Integer verification for the seven-period routing used for amicable pairs."""

from itertools import product, combinations
from math import gcd, isqrt

from bands import band, group, pairs, shift

A = 8192
a = A-1
YS = (1, 2, 4, 5, 16)
DATA = {
    29: (20, (64,5597,12717,1,1), (12043,10187,1,1,920)),
    41: (21, (6,7361,22563,1,1), (1439,31277,1,1,1442)),
    89: (24, (35004,125909,1,1,1), (89427,73571,28,1,1725)),
    101: (24, (16896,126425,1,1,1), (81541,55367,13,8191,1112)),
}


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))


def choices(m):
    return (41,89) if m % 4 == 1 else (29,101)


def vectors(q):
    return [(q+7*y, y) for y in YS]


def check_congruences():
    assert prime(a) and all(prime(q) for q in DATA)
    for m in range(1,8*A,2):
        for q in choices(m):
            t = (6*A-m)*pow(q,-1,8*A) % (8*A)
            assert all((m-i-6*a) % 8 == 0 for i in [t,-7*t])
            assert all((m+(x-7*y)*t-6*A) % (8*A) == 0 for x,y in vectors(q))
    for m in (1,3):
        q1,q2 = choices(m)
        assert not ({(1+x+y)%a for x,y in vectors(q1)}
                    & {(1+x+y)%a for x,y in vectors(q2)})
        for k in range(a):
            assert any(all(((1+x+y)*k-1)%a for x,y in vectors(q)) for q in (q1,q2))
    for q in DATA:
        directions = vectors(q)+[(1,0),(0,1)]
        assert all(x*v-u*y != 0 for (x,y),(u,v) in combinations(directions,2))
        def good(m,p,t,u):
            return (m-t-a) % p and (m-u-a) % p and all(
                (m+t*x+u*y-A) % p for x,y in vectors(q))
        for m,(t,u) in enumerate([(0,0),(1,-1),(0,-1)]):
            assert good(m,3,t,u)
        for m in range(5):
            assert any(good(m,5,t,-7*t) for t in range(5))
        for m in range(7):
            assert all(any(good(m,7,t,u) for t in range(7))
                       for u in range(1,7) if (m-u-a)%7)


def examples():
    # Seven simultaneous primes for each table. These only test the
    # arithmetic splittings, not membership in a packet law.
    samples = {
        29: (8347769816539107, 24577, 90105),
        41: (33147947227987845, 3, 196587),
        89: (7111357671456501, 3, 196587),
        101: (7552878481424283, 1, 65529),
    }
    for q,(m,t,u) in samples.items():
        assert q in choices(m) and m%2
        tests = []
        for x,y in vectors(q):
            hole = x*t+y*u
            length, rem = divmod(m+hole,A)
            assert rem == 0 and length > 3*hole+1
            tests.append((length,length-hole))
        for r in t,u:
            length, rem = divmod(m-r,a)
            assert rem == 0
            tests.append((length,r))
        for length,r in tests:
            assert 0 < r < length and a*length+r == m
            assert length%8 == 6 and prime(length-1)
        assert len({l for l,_ in tests}) == 7


def check_mass():
    for q,(k,s,u) in DATA.items():
        vs = vectors(q)
        assert all(0 < y < A*x for x,y in zip(s,u,strict=True))
        assert sum(z*(1+x+y) for z,(x,y) in zip(s,vs,strict=True)) == 1 << k
        assert gcd(*(1+x+y for x,y in vs)) & (gcd(*(1+x+y for x,y in vs))-1) == 0
        assert max(2+x+y for x,y in vs) <= 231
        # Each line gives 4(A s-u) isolated squares and u rings.
        # The following checks multiply every period by A and compare
        # all coefficients on m,t_1,t_2 without allocating the ports.
        total = [0]*3
        for i in range(2):
            bins = 4*sum(sj*v[i] for sj,v in zip(s,vs,strict=True))
            assert a*bins > max(v[i] for v in vs)
            for j in range(3):
                supply = sum(4*v[i]*((A*sj-uj)*(1 if j == 0 else v[j-1])
                                     +uj*(1 if j == 0 else -a*v[j-1]))
                             for sj,uj,v in zip(s,u,vs,strict=True))
                assert supply == A*bins*((j == 0) - (j == i+1))
                total[j] += bins*((j == 0) - (j == i+1))
        for j in range(3):
            total[j] += sum(4*z*(1 if j == 0 else v[j-1]) for z,v in zip(s,vs,strict=True))
        assert total == [4 << k,0,0]


def uneven(f,g,t):
    assert f>t and g>t
    sizes = (f,g,f,g)
    rest = (g,f,g,f)
    out = []
    whole = set()
    for i,(l,r) in enumerate(zip(sizes,rest)):
        rows = (group("u",i,t)+group("x",i,l-t)+group("u",i+1,t)+group("y",i,r))
        cols = (group("v",i,t)+group("z",i,l)+group("v",i+1,t)+group("w",i,r-t))
        whole |= pairs(rows,cols)
        out.extend(pairs(rows,cols) - band(rows,shift(cols,t-1),t))
    row1 = sum((group("u",i,t)+group("x",i,sizes[i]-t) for i in range(4)),[])
    col1 = sum((group("z",i,sizes[i]) for i in range(4)),[])
    row2 = sum((group("y",i,rest[i]) for i in reversed(range(4))),[])
    col2 = sum((group("v",i+1,t)+group("w",i,rest[i]-t) for i in reversed(range(4))),[])
    assert len(row1) == len(row2) == 2*(f+g)
    out.extend(band(row1[::-1],shift(col1[::-1],t),t))
    out.extend(band(row2[::-1],col2[::-1],t))
    assert len(out) == len(whole) and set(out) == whole


def check():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_congruences()
    check_mass()
    examples()
    print("All 28 example primes verified by trial division")
    print("All progression tests and four seven-direction balances passed")
    n = 0
    for f,g in product(range(2,13),repeat=2):
        for t in range(1,min(f,g)):
            uneven(f,g,t)
            n += 1
    print(n, "alternating four-square partitions passed")


if __name__ == "__main__":
    check()
