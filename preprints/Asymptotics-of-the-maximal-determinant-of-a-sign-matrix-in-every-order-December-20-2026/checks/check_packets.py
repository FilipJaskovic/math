"""Sparse polynomial packets, Walsh completion, time indexing and the local selector."""

from collections import defaultdict
from functools import lru_cache
from itertools import product

from check_additive import verify_hadamard
from check_seeds import check, walsh


# A packet is a list of coefficient matrices. Each row is a dict {column: sign}.
# In the internal order the parity of an index is its color.
BASE = [[{0: 1, 1: 1}, {0: 1, 1: -1}]]


def blank(n, width):
    return [[{} for _ in range(width)] for _ in range(n)]


def read(a, i):
    return [sum(x for j, x in mat[i].items() if not j % 2) for mat in a]


def multiply(a, b):
    k = len(a[0])
    check(k == len(b[0]), "equal widths")
    out = blank(2*len(a)*len(b), k)
    for t, mat in enumerate(a):
        for i, row in enumerate(mat):
            for j, x in row.items():
                for u, other in enumerate(b):
                    r = 2*len(b)*t + len(b)*(j % 2) + u
                    out[r][i] = {l: x*y for l, y in other[j].items()}
    return out


def insert(a, b):
    k, l = len(a[0]), len(b[0])
    m = 2*len(a)+len(b)
    size = k*l
    out = blank(m, 2*size)

    def label(i, j):
        # Put the tensor color in the low bit.
        return i*l + (j ^ (i % 2))

    for i, j in product(range(k), range(l)):
        row = label(i, j)
        for t, mat in enumerate(a):
            for bit in (0, 1):
                u = t + bit*(len(a)+len(b))
                for x, val in mat[(i & ~1)+bit].items():
                    col = label(x, j)
                    sign = val*walsh(i % 2, bit)
                    out[u][row][col] = sign
                    out[m-1-u][size+col][size+row] = sign
        for t, mat in enumerate(b):
            for y, val in mat[j].items():
                col = label(i, y)
                out[len(a)+t][row][size+col] = val
                out[m-1-len(a)-t][size+col][row] = -val
    for i in range(0, k, 2):
        for j in range(0, l, 2):
            check(read(out, label(i, j))[:len(a)+len(b)] == read(a, i)+read(b, j),
                  "two prescribed reads")
    return out


def repeat(a):
    w = len(a[0])
    out = blank(2*len(a), 2*w)
    for t, mat in enumerate(a):
        for i, row in enumerate(mat):
            for copy in (0, 1):
                bit = (i % 2) ^ copy
                for b in (0, 1):
                    out[t+bit*len(a)][2*i+b] = {j+copy*w: x*walsh(b, bit)
                                                for j, x in row.items()}
    for i in range(w):
        check(read(out, 2*i) == read(a, i)*2, "repeat a read")
    return out


def verify_packet(a):
    n, w = len(a), len(a[0])
    check(w >= 2 and not w & (w-1), "dyadic width")
    columns = [[] for _ in range(w)]
    for t, mat in enumerate(a):
        colors = [[] for _ in range(w)]
        for i, row in enumerate(mat):
            check(sorted(j % 2 for j in row) == [0, 1], "row colors")
            for j, sign in row.items():
                check(abs(sign) == 1, "coefficient sign")
                colors[j].append(i % 2)
                columns[j].append((t, i, sign))
        check(all(sorted(bits) == [0, 1] for bits in colors), "column colors")
    gram = defaultdict(int)
    for col in columns:
        for t, i, x in col:
            for u, j, y in col:
                gram[t-u, i, j] += x*y
    check({key: x for key, x in gram.items() if x} == {(0, i, i): 2*n for i in range(w)},
          "Laurent Gram")
    if n*w <= 256:
        z = [[0]*(n*w) for _ in range(n*w)]
        for u, t, i in product(range(n), range(n), range(w)):
            for j, x in a[t][i].items():
                for r in range(w//2):
                    z[u*w+i][((u-t) % n)*w + 2*r+j % 2] = x*walsh(r, j//2)
        verify_hadamard(z)


def packets():
    a = multiply(BASE, BASE)
    b = insert(BASE, BASE)
    c = insert(a, b)
    for p in (BASE, a, b, c, insert(b, a), multiply(b, b), repeat(a), repeat(c)):
        verify_packet(p)


def two_times():
    for h, n in ((3, 5), (9, 2), (25, 3), (25, 15)):
        ordered = [(4*i % h)*n+u for i, u in product(range(h), range(n))]
        check(sorted(ordered) == list(range(h*n)), "time permutation")
        for i, j, u, v in product(range(h), range(h), range(n), range(n)):
            raw = 4*n*(i-j)+u-v
            high, low = divmod(16*h*n+n+raw, 4*n)
            check(high % h == (i-j) % h and low < 2*n and low % n == (u-v) % n,
                  "two-time product")
            shift = (4*i//h-4*j//h)*h*n
            check(ordered[n*i+u]-ordered[n*j+v] == raw-shift, "offset on each class")
            for m in ((h*n+1)//2, h*n-1, h*n):
                center = 16*m+(-shift) % m
                check(0 <= center+raw < 32*m and (center+raw) % m == (raw-shift) % m,
                      "shorter period offset")


@lru_cache(maxsize=4096)
def prefix(a, k, ell, b):
    # Evaluate the unique path without using the closed-form match sign.
    powers = [j for i in range(ell) for j in (i, k+i)]
    powers += list(range(ell, k)) + list(range(k+ell, k+ell+b))
    check(sorted(powers) == list(range(k+ell+b)), "all delay digits used once")
    color, reg, sign = 0, 0, 1
    for power in powers:
        bit = a >> power & 1
        sign *= walsh(color, bit)
        reg += bit*(power < k)
        color = bit
    return reg, sign


def selector(w, mu, h, large_rows):
    n = 3
    k, ell, b = (8*w-1).bit_length(), (8*mu-1).bit_length(), (h-1).bit_length()
    r, s, H = 1 << k, 1 << ell, 1 << b
    B, l, offset = r*s*H, 2000*n, 20000*n
    check(B <= 512*w*mu*h, "padding cost")
    cr, cc = (mu*h, mu) if large_rows else (mu, mu*h)
    rows = []
    for i, c, u in product(range(w), range(cr), range(n)):
        high = c//mu if large_rows else H-1
        rows.append((i, u, i+r*(c % mu+mu)+r*s*high+2*B*(u+l+offset), high))
    cols = [(j, v, j+r*(d % mu)+r*s*(d//mu)+2*B*v, d//mu)
            for j, d, v in product(range(w), range(cc), range(n))]
    check(len({t for i, u, t, c in rows}) == len(rows), "row labels")
    check(len({t+2*B*f*offset for j, v, t, d in cols for f in (0, 1)}) == 2*len(cols),
          "column labels")
    for (i, u, row, c), (j, v, col, d) in product(rows, cols):
        correction = prefix(r*s*(c if large_rows else H-1-d), k, ell, b)[1]
        alternating = 0
        for flag, first in product((1, 0), repeat=2):
            t = row-col-2*B*first*offset
            t0, a = divmod(t, 2*B)
            check(0 < t < 6*B*offset and 0 < a < B, "first interval and zero join")
            reg, sign = prefix(a, k, ell, b)
            check((reg == 0) == (i == j), "register equality test")
            slot, arg = divmod(t0-l+n, offset)
            check(slot == 1-first and arg-n == u-v, "read location")
            # Opposite test windows guarantee sensitivity to every nonzero mismatch.
            value = (1-2*(arg % 2)) * (-1 if slot and flag and not reg else 1)
            alternating += sign*correction*value*walsh(flag ^ first, 1)
        check(alternating == 2*(i == j)*(1-2*((u-v+n) % 2)), "alternating square")
    return len(rows)*len(cols)


def tensor_swaps():
    # A Walsh product with different surviving pairs on each tensor index.
    indices = list(product(range(8), range(4)))
    for i, t in indices:
        for j, u in indices:
            left = (i//2+t) % 3 != 0
            right = (j//2-u) % 5 < 3
            value = (walsh(i, j)-walsh(i ^ left, j)-walsh(i, j ^ right)
                     +walsh(i ^ left, j ^ right))*walsh(t, u)
            base = sum((-1)**(a+b)*walsh(i ^ a, j ^ b)
                       for a, b in product((0, 1), repeat=2))
            check(value == base*walsh(t, u)*left*right, "tensor pair restriction")


def main():
    packets()
    tensor_swaps()
    two_times()
    count = sum(selector(w, mu, h, flip) for w in (1, 2, 3, 5, 8, 11)
                for mu in (range(1, w+1) if w <= 5 else ((1, w) if w == 8 else (1, 3)))
                for h in (1, 2, 3, 7) for flip in (False, True))
    print(f"Packet operations, time products and {count:,} local selector squares passed")


if __name__ == "__main__":
    main()
