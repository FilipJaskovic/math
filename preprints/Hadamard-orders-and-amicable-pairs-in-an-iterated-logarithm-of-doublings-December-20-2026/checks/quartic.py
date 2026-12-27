"""Quadratic and quartic conference labels. All arithmetic is exact."""

from array import array
from itertools import product, combinations
import sys
from paley import tr, mul, kron, plus, divide, eye, packet


def block(a, b, c, d):
    return [x+y for x, y in zip(a, b, strict=True)] + [x+y for x, y in zip(c, d, strict=True)]


def scale(z, a):
    return [[z*x for x in r] for r in a]


def realify(a, anti=False):
    """Only Gaussian integers with components bounded by 1 are converted."""
    assert all(x.real in (-1, 0, 1) and x.imag in (-1, 0, 1) for r in a for x in r)
    return [[int(((z.real, z.imag), (z.imag, -z.real))[s][t]) * (-1 if t and not anti else 1)
             for z in r for t in (0, 1)] for r in a for s in (0, 1)]


def field(p):
    assert p % 8 == 5
    def times(x, y):
        a,b = x
        c,d = y
        return (a*c + 2*b*d) % p, (a*d + b*c) % p
    def powers(z):
        xs = [(1, 0)]
        while (v := times(xs[-1], z)) != (1, 0):
            xs.append(v)
        return xs
    pts = next(c for z in product(range(1, p), repeat=2) if len(c := powers(z)) == p*p-1)
    g, zero = pts[p+1]
    assert zero == 0
    logs = {pow(g, j, p): j for j in range(p-1)}
    assert len(logs) == p-1
    reps = pts[:p+1]
    exponents = [[logs.get((a*y-b*x) % p) for x,y in reps] for a,b in reps]
    # Check the two ratio permutations and the wrap convention before
    # applying any of the order-sixteen matrices.
    for i, j in product(range(p+1), repeat=2):
        if i == j:
            assert exponents[i][j] is None
            continue
        e = exponents[i][j]
        assert (exponents[j][i]-e) % (p-1) == (p-1)//2
        moved = exponents[(i+1) % (p+1)][(j+1) % (p+1)]
        assert (moved-e-1+(i == p)+(j == p)) % (p-1) == 0
        ratios = {(u-v) % (p-1): x for x,(u,v) in enumerate(
            zip(exponents[i],exponents[j],strict=True)) if x not in (i,j)}
        assert len(ratios) == p-1
        for key, x in ratios.items():
            for step, jump in ((1, 2), (2, 1)):
                y = ratios[(key+step) % (p-1)]
                diff = exponents[i][y]-exponents[j][y]-exponents[i][x]+exponents[j][x]
                assert (jump*diff) % 4 == 2
    return exponents


P = [[1,1],[1,1]]
Q = [[1,-1],[-1,1]]
H = [[1,1],[1,-1]]
J = [[0,1],[-1,0]]
Z = [[1,0],[0,-1]]
F = [[0,1],[1,0]]
T = scale(1+1j, kron(block(P,Q,Q,scale(1j,P)), H))
D = realify(scale(1+1j, kron(block(P,Q,scale(1j,Q),P),mul(J,H))))
U = [scale(1j,eye(8)), block(eye(4,0),eye(4),scale(1j,eye(4)),eye(4,0))]
d = len(D)
assert d == 16 and mul(D,tr(D)) == eye(d,d)


def sign(a):
    assert all(abs(x) == 1 for row in a for x in row)


def check_colour():
    for a in range(4):
        g = realify(scale(1j**a,T), True)
        sign(g)
        assert g == tr(g) and mul(g,g) == eye(d,d)
        assert mul(D,g) == scale(-1,mul(g,tr(D)))
        sign(divide(mul(mul(tr(D),g),D),d))
        for b,root in enumerate((-1,1j)):
            u = realify(U[b])
            assert mul(u,tr(u)) == eye(d) and mul(u,D) == mul(D,u)
            assert mul(mul(u,g),tr(u)) == realify(scale(root*1j**a,T),True)


def slots(t):
    assert t > 0 and t % 2 == 0
    n = 1 << t
    a = eye(n)
    b = eye(n,0)
    c = eye(n,0)
    for i,x in product(range(t),range(n)):
        j = 1 << i
        y = x ^ j
        b[x][y] = (-1)**((j-1 & x).bit_count())
        a[x][y] = (-1 if x & j else 1) * b[x][y]
        c[x][y] = (1 if i < t//2 else -1) * a[x][y]
    assert mul(a,tr(a)) == eye(n,t+1)
    for j,z in enumerate([b,c]):
        assert z == scale((-1)**j,tr(z))
        assert mul(z,tr(z)) == eye(n,t)
        assert mul(a,tr(z)) == scale((-1)**j,mul(z,tr(a)))
    return a,(b,c)


def verify_gram(a, weight):
    # The support and sign masks represent entire rows as Python integers.
    rows = []
    for r in a:
        assert len(r) == len(a) and all(x in (-1,0,1) for x in r)
        supp = int(''.join('1' if x else '0' for x in r), 2)
        neg = int(''.join('1' if x < 0 else '0' for x in r), 2)
        assert supp.bit_count() == weight
        rows.append((supp, neg))
    for (s,m),(t,n) in combinations(rows,2):
        hit = s&t
        assert hit.bit_count() == 2*(hit & (m^n)).bit_count()


def operators(p, b):
    length = p+1
    root = (-1,1j)[b]
    # The shift moves column vectors forward, then we transpose for packets.
    sh = eye(length*d,0)
    for i in range(length):
        u = realify(scale(root.conjugate() if i == p else 1,U[b]))
        for x,r in enumerate(u):
            sh[((i+1) % length)*d+x][i*d:(i+1)*d] = r
    diag = kron(eye(length),D)
    g = []
    for row in field(p):
        cell = [eye(d,0) if a is None else realify(scale(root**(a%4),T),True) for a in row]
        g.extend([sum(blocks,[]) for blocks in zip(*cell)])
    assert g == scale((-1)**b,tr(g))
    verify_gram(g,d*p)
    # Conjugate using the actual signed permutation.
    def commute(perm, a):
        idx = [[(j,x) for j,x in enumerate(r) if x] for r in perm]
        assert all(len(s) == 1 for s in idx)
        assert len({j for [(j,_)] in idx}) == len(a)
        assert [[x*y*a[i][j] for [(j,y)] in idx] for [(i,x)] in idx] == a
    commute(sh,g)
    commute(sh,diag)
    return g,diag,tr(sh)


def label(p,r,k,b,t=2):
    length = p+1
    assert 0<r<length
    g,delta,shift = operators(p,b)
    a,bs = slots(t)
    m = plus(kron(a,g),kron(bs[b],delta))
    # Conjugate the transpose one occupied site block at a time.
    mt = tr(m)
    mp = []
    for i in range(0,len(m),d):
        left = mul(tr(D),mt[i:i+d])
        parts = [divide(mul([row[j:j+d] for row in left],D),d) for j in range(0,len(m),d)]
        mp.extend([sum(z,[]) for z in zip(*parts)])
    verify_gram(m,d*((t+1)*length-1))
    verify_gram(mp,d*((t+1)*length-1))
    small = eye(length*d*2*k,0)
    power = delta
    for term in packet(r,k):
        small = plus(small,kron(power,kron(eye(2),term)))
        power = mul(shift,power)
    # Form the two halves row by row to avoid storing dense intermediates.
    # An entry of m or mp is expanded by its scalar times H tensor I_k.
    mask = kron(H,eye(k))
    unit = {z: [array('b', (z*x for x in v)) for v in mask] for z in (-1,0,1)}
    half = len(m)*2*k
    zero = array('b', [0])*half
    w = []
    for values, stripe in ((m, small), (scale((-1)**(b+1),mp), scale((-1)**b,tr(small)))):
        for i,row in enumerate(values):
            slot,site = divmod(i,length*d)
            start = slot*len(small)
            for u in range(2*k):
                diagonal = array('b')
                for z in row:
                    diagonal.extend(unit[z][u])
                band = zero[:]
                band[start:start+len(small)] = array('b', stripe[site*2*k+u])
                w.append(diagonal+band if values is m else band+diagonal)
    verify_gram(w,2*d*((t+1)*length-1+r))
    return w


def both(p,r,k,t=2):
    w,v = [label(p,r,k,b,t) for b in (0,1)]
    length = p+1
    nslot = 1<<t
    def group(site,c,bit,x):
        return ((site*d+c)*2+bit)*k+x
    def positions(site,c,col):
        return [group(site,c,j,(col^j)*(k//2)+x) for j in range(2) for x in range(k//2)]
    def test_graph(rows,cols):
        graph = []
        ratio = set()
        for i in rows:
            js = []
            for y,j in enumerate(cols):
                assert abs(w[i][j]) == abs(v[i][j]) == abs(w[j][i]) == abs(v[j][i])
                if w[i][j]:
                    ratio.add(w[i][j]*v[i][j])
                    assert w[i][j]*v[i][j] == -w[j][i]*v[j][i]
                    js.append(y)
            if js:
                assert len(js) == 1
                graph.append(js[0])
        if not graph:
            return False
        assert len(ratio) == 1 and sorted(graph) == list(range(k))
        for x,y in combinations(range(k),2):
            assert (x^y).bit_length() == (graph[x]^graph[y]).bit_length()
        return True
    idx = [positions(site,c,col) for site,c,col in product(range(2*nslot*length),range(d),range(2))]
    for i,rows in enumerate(idx):
        side1, a = divmod(i//(2*d),length*nslot)
        j,x = divmod(a,length)
        for u,cols in enumerate(idx):
            side2, b = divmod(u//(2*d),length*nslot)
            l,y = divmod(b,length)
            if side1 == side2:
                target = ((j^l).bit_count() == 1 or (j == l and x != y))
            else:
                target = j == l and ((y-x if not side1 else x-y)%length < r)
            assert test_graph(rows,cols) == target
    print(f"p={p}, r={r}, k={k}, order {len(w)}, every pair, mask and relative sign passed")


def check():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    check_colour()
    for t in (2,4,6):
        slots(t)
    for p in (5,13,29,37):
        for b in (0,1):
            operators(p,b)
    print("Both signed shifts and realified conference operators passed")
    both(5,2,2)
    if "--full" in sys.argv:
        both(5,4,4)


if __name__ == "__main__":
    check()
