"""Independent exact reconstruction of the local weighing matrices. Python 3.10+."""

from itertools import product
from pathlib import Path
import sys


def tr(a):
    return [list(z) for z in zip(*a, strict=True)]


def mul(a, b):
    cols = tr(b)
    return [[sum(x*y for x, y in zip(row, col, strict=True) if x and y)
             for col in cols] for row in a]


def kron(a, b):
    return [[x*y for x in row for y in sub] for row in a for sub in b]


def plus(a, b, sign=1):
    return [[x+sign*y for x, y in zip(r, s, strict=True)] for r, s in zip(a, b, strict=True)]


def divide(a, k):
    assert all(x % k == 0 for row in a for x in row)
    return [[x//k for x in row] for row in a]


def eye(n, scale=1):
    return [[scale*(i == j) for j in range(n)] for i in range(n)]


def walsh(n):
    assert n > 0 and n & (n-1) == 0
    return [[(-1)**((i & j).bit_count()) for j in range(n)] for i in range(n)]


def diagonal_mask():
    file = Path(__file__).resolve().parents[1] / 'build' / 'sections' / 'band-mask.txt'
    rows = file.read_text(encoding="ascii").splitlines()
    assert rows[0].split() == ["P", "Q", "X0", "X1"]
    p, q, x, y = ([[{"+": 1, "-": -1, "0": 0}[s] for s in row] for row in col]
                  for col in tr([r.split() for r in rows[1:]]))
    assert tr(p) == p and tr(q) == q and mul(p, p) == mul(q, q) == eye(8, 8)
    assert all(abs(a)+abs(b) == 1 for r, s in zip(x, y) for a, b in zip(r, s))
    assert mul(x, tr(y)) == mul(tr(x), y) == eye(8, 0)
    assert plus(mul(x, tr(x)), mul(y, tr(y))) == eye(8, 8)
    assert plus(mul(tr(x), x), mul(tr(y), y)) == eye(8, 8)
    assert mul(p, x) == mul(y, q) and mul(p, y) == mul(x, q)
    return p, q, x, y


def change():
    bits = list(product(range(2), repeat=3))
    f = [[(-1)**(i*j+a*c+b*d+a*b+i*a+c*d+j*c) for j, c, d in bits] for i, a, b in bits]
    assert f == tr(f) and mul(f, f) == eye(8, 8)
    check = eye(8, 0)
    for i, j in product(range(2), repeat=2):
        u = eye(2, 0)
        u[i][j] = 1
        z = divide(mul(mul(f, kron(u, walsh(4))), f), 8)
        check = plus(check, [[abs(x) for x in r] for r in z])
    assert check == [[1]*8 for _ in range(8)]
    return f


def negashift(length, step):
    return [[(-1)**((i+step)//length % 2)*((i+step) % length == j)
             for j in range(length)] for i in range(length)]


def paley(p):
    assert p % 4 == 3
    length = (p+1)//2
    def times(x, y):
        a,b = x
        c,d = y
        return (a*c-b*d) % p, (a*d+b*c) % p
    def order(x):
        y = x
        n = 1
        while y != (1, 0):
            y = times(x, y)
            n += 1
        return n
    g = next((a,b) for a,b in product(range(1, p), repeat=2) if order((a,b)) == p*p-1)
    reps = [(1,0)]
    while len(reps) < p+1:
        reps.append(times(reps[-1], g))
    def char(x):
        return 0 if x % p == 0 else (1 if pow(x, (p-1)//2, p) == 1 else -1)
    c = [[char(a*y-b*x) for x,y in reps] for a,b in reps]
    assert plus(c, tr(c)) == eye(p+1, 0)
    assert mul(c, tr(c)) == eye(p+1, p)
    h = plus(eye(p+1), c)
    shift = kron(negashift(length, 1), eye(2))
    assert mul(shift, h) == mul(h, shift)
    j = eye(p+1, 0)
    for i, (x, y) in enumerate(reps):
        candidates = [(k, z) for k, v in enumerate(reps) for z in range(1, p)
                      if times(v, (z, 0)) == (x, -y % p)]
        ((k, z),) = candidates
        j[k][i] = char(z)
    assert j == tr(j) and mul(j, j) == eye(p+1)
    # Compare the field action with the signed formulas in Conjugation.lean.
    for i, row in enumerate(j):
        a, bit = divmod(i, 2)
        image = 2*((-a-bit) % length) + bit
        twist = 1 if bit or a == 0 else -1
        assert row[image] == twist
    assert mul(mul(j, c), j) == [[-x for x in row] for row in c]
    assert mul(mul(shift, c), tr(shift)) == c
    assert mul(j, shift) == mul(tr(shift), j)
    # Both exceptional columns stay fixed. Multiplying the projective
    # determinant ratio by the norm of the generator reverses every sign.
    unit, zero = times(g, (g[0], -g[1]))
    assert zero == 0 and char(unit) == -1
    det = [[(a*y-b*x) % p for x, y in reps] for a, b in reps]
    for i, k in product(range(p+1), repeat=2):
        if i == k:
            continue
        indices = {u*pow(v, -1, p) % p: x
                   for x, (u, v) in enumerate(zip(det[i], det[k], strict=True)) if u and v}
        assert len(indices) == p-1
        for key, x in indices.items():
            y = indices[(unit*key) % p]
            assert c[i][x]*c[k][x] == -c[i][y]*c[k][y]
    sym = mul(h, j)
    assert tr(sym) == sym and mul(sym, sym) == eye(p+1, p+1)
    assert mul(shift, sym) == mul(sym, tr(shift))
    return h, sym


def packet(r, k):
    """Dyadic examples with nonconstant permutations on k/2 internal coordinates."""
    assert r in (1, 2, 4)
    q = k//2
    bits = r.bit_length()-1
    terms = []
    for z in range(r):
        clock = [(z >> j) & 1 for j in range(bits)]
        term = eye(k, 0)
        for i,j,u in product(range(2), range(2), range(q)):
            path = [i, *clock, j]
            v = u
            s = 1
            for b, (x, y) in enumerate(zip(path, path[1:])):
                v ^= ((b % 2)*x) % q
                s *= (-1)**(x*y + (v & (b+1)).bit_count())
                v ^= ((1-b%2)*y) % q
            term[q*i+u][q*j+v] = s
        terms.append(term)
    for lag in range(r):
        gram = eye(k, 0)
        for a,b in zip(terms, terms[lag:]):
            gram = plus(gram, mul(a, tr(b)))
        assert gram == eye(k, 2*r*(lag == 0))
    return terms


def evaluate(terms, length):
    n = len(terms[0]) * length
    a = eye(n, 0)
    for j, t in enumerate(terms):
        a = plus(a, kron(negashift(length, j), t))
    return a


def ordinary(p, r, k, h):
    length = (p+1)//2
    a = kron(h, eye(k))
    b = evaluate([kron(eye(2), x) for x in packet(r,k)], length)
    unexpanded = [u+v for u,v in zip(b,a)] + [u+[-z for z in v] for u,v in zip(tr(a),tr(b))]
    spread = eye(2*k, 0)
    for c in range(2):
        ids = [x for x in range(2*k) if ((x//(k//2)) ^ (x//k)) & 1 == c]
        for i, x in enumerate(ids):
            for j, y in enumerate(ids):
                spread[x][y] = walsh(k)[i][j]
    out = mul(unexpanded, kron(eye(2*length), spread))
    assert mul(out, tr(out)) == eye(4*k*length, 2*k*(length+r))
    for i, row in enumerate(out):
        side, x = divmod(i//(2*k), length)
        for j, z in enumerate(row):
            other, y = divmod(j//(2*k), length)
            assert abs(z) == (side != other or (-1)**side*(y-x) % length < r)


def diagonal(p, r, k, sym, f):
    length, q = (p+1)//2, k//2
    a = kron(sym, walsh(4))
    local = kron(eye(length), f)
    a1 = mul(kron(negashift(length, 1-r), eye(8)), divide(mul(mul(local, a), local), 8))
    assert abs_signs(a1) and a1 == tr(a1)
    assert mul(a1, a1) == eye(8*length, 8*length)
    assert mul(mul(a, local), a1) == [[8*length*z for z in row]
                                      for row in kron(negashift(length, r-1), f)]
    e = kron(f, walsh(q))
    terms = []
    for x in packet(r,k):
        expanded = mul(x,kron(eye(2),walsh(q)))
        y = [[a*b for j in range(2) for b in walsh(4)[u] for a in row[j*q:(j+1)*q]]
             for i in range(2) for u in range(4) for row in expanded[i*q:(i+1)*q]]
        assert abs_signs(y) and abs_signs(divide(mul(mul(e,y),e), 8*q))
        terms.append(y)
    assert mul(e,e) == eye(8*q,8*q)
    y0 = evaluate(terms,length)
    assert mul(y0,tr(y0)) == eye(len(y0),8*q*r)
    w = 64*q
    d0, d1 = kron(a,e), kron(a1,e)
    b0 = evaluate([kron(f, y) for y in terms],length)
    b1 = evaluate([kron(f, divide(mul(mul(e,y),e), 8*q)) for y in reversed(terms)],length)
    return w, (d0, d1, b0, b1)


def abs_signs(a):
    return all(abs(z)==1 for row in a for z in row)


def binary_rows(matrix):
    for row in matrix:
        positive, active = 0, 0
        for z in row:
            positive = (positive<<1) | (z==1)
            active = (active<<1) | (z!=0)
        yield positive, active


def verify_dense(p, r, k, w, inputs, masks):
    """Check all rows of the full symmetric label by bit-packed exact dot products."""
    h, g, x, y = masks
    a, d, b, c = inputs
    t = len(a)
    assert abs_signs(a) and abs_signs(d) and a == tr(a) and d == tr(d)
    assert all(abs(value)==((j//w-i//w) % (t//w) < r)
               for matrix in (b,c) for i,row in enumerate(matrix) for j,value in enumerate(row))
    expanded = [list(binary_rows(m)) for m in (a,d,b,c,tr(b),tr(c))]
    order = 16*t
    weight = 8*w*((p+1)//2+r)
    rows = []
    for side, i, j in product(range(2), range(8), range(t)):
        pos, act = 0, 0
        for other, z in product(range(2), range(8)):
            if side == other:
                mulsign = -g[i][z] if side else h[i][z]
                index = side
            else:
                u, v = (z,i) if side else (i,z)
                mulsign = x[u][v] or y[u][v]
                index = 2+side*2+int(not x[u][v])
            plusbits, used = expanded[index][j]
            pos = (pos<<t) | (plusbits if mulsign == 1 else plusbits ^ used)
            act = (act<<t) | used
        assert act.bit_count() == weight
        for otherpos, otheract in rows:
            common = act & otheract
            assert common.bit_count() == 2*((pos ^ otherpos) & common).bit_count()
        rows.append((pos,act))
    assert len(rows)==order
    print(f"Order {order}, weight {weight}, all {order*(order-1)//2} row pairs passed",flush=True)


def check():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    masks, f = diagonal_mask(), change()
    for p in (3,7,11,19,23,31,43):
        h, sym = paley(p)
        if p > 11:
            continue
        for r,k in ((1,2),(2,2),(2,4),(4,2)):
            if r >= (p+1)//2:
                continue
            ordinary(p,r,k,h)
            w, data = diagonal(p,r,k,sym,f)
            if (p,r,k) == (3,1,2) or "--full" in sys.argv and (p,r,k) in ((7,2,2),(7,2,4)):
                verify_dense(p,r,k,w,data,masks)
    print("Paley shifts, local matrices, sign selector and diagonal identities passed")


if __name__ == "__main__":
    check()
