"""Sparse Walsh transforms over F_16 and coset closure in F_1024."""

from itertools import product

from check_additive import verify_hadamard
from check_seeds import check, determinant, walsh


def mul(x, y):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 0b10011  # X^4+X+1
    return result


def trace(x):
    answer = 0
    for _ in range(4):
        answer ^= x
        x = mul(x, x)
    check(answer in (0, 1), "trace in prime field")
    return answer


def fwht(f):
    a = f.copy()
    h = 1
    while h < len(a):
        for start in range(0, len(a), 2*h):
            for i in range(start, start+h):
                a[i], a[i+h] = a[i] + a[i+h], a[i] - a[i+h]
        h *= 2
    return a


def cell(x, X, u, v):
    return x + (X << 4) + (u << 8) + (v << 12)


def masks():
    E = range(16)
    M = [[mul(x, y) for y in E] for x in E]
    chi = [1-2*trace(x) for x in E]
    D = [d for d in E if all(trace(M[c][d]) == c % 2 for c in range(4))]
    check(len(D) == 4 and 0 not in D, "dual affine coset")
    slopes = [0, 1, 2]
    eps = [1, -1, 1]
    T = {0}
    missing = set(range(1, 16))
    while missing:
        best = max(E, key=lambda a: sum(M[X][a] in D for X in missing))
        T.add(best)
        missing = {X for X in missing if M[X][best] not in D}
    Y = set(product(T, E)) | {(u, M[c][u]) for u in E for c in slopes}
    check(len(Y) <= 128, "initial support")
    Y.update(sorted(set(product(E, repeat=2)) - Y)[:128-len(Y)])
    inv = [0] + [M[u].index(1) for u in range(1, 16)]
    pi = {(X, u): (u, X ^ M[inv[u]][D[0]]) for X in E for u in T}
    for X in range(1, 16):
        t = next(v for v in T if M[X][v] in D)
        pi[X, 0], pi[X, t] = pi[X, t], pi[X, 0]
    check(set(pi.values()) == set(product(T, E)), "swapped bijection")
    for (X, u), (a, b) in pi.items():
        check((X, u) == (0, 0) or (M[X][a] ^ M[u][b]) in D, "trace condition")

    f, ref = [0]*16**4, [0]*16**4
    for u, v in Y:
        sign = next((eps[i] for i, c in enumerate(slopes) if v == M[c][u]), 1)
        for X, x in product(E, repeat=2):
            z = cell(x, X, u, v)
            ref[z] = chi[M[x][u] ^ M[X][v]]
            if u in T:
                a, b = pi[X, u]
                f[z] = chi[M[x][a] ^ M[v][b]]
            else:
                f[z] = ref[z]*sign
    dual = [sum(trace(M[y][1 << i]) << i for i in range(4)) for y in E]
    check(len(set(dual)) == 16, "trace duality")
    physical, frequency = {}, {}
    for i, c in enumerate(slopes):
        for X, u in product(E, repeat=2):
            z = cell(M[c][X], X, u, M[c][u])
            a = cell(dual[X], dual[M[c][X]], dual[M[c][u]], dual[u])
            if not z:
                continue
            check(z not in physical and a not in frequency, "transversality")
            physical[z] = frequency[a] = i
    for function, signs in ((f, eps), (ref, [1]*3)):
        transformed = fwht(function)
        check(function[0] == 1 and transformed[0] == 256, "zero prescription")
        for a, b, y, w in product(E, repeat=4):
            z = cell(dual[a], dual[b], dual[y], dual[w])
            check(abs(transformed[z]) == 256*((a, b) in Y), "frequency support")
        check(all(function[z] == signs[i] for z, i in physical.items()), "physical lines")
        check(all(transformed[z] == 256*signs[i] for z, i in frequency.items()), "dual lines")
    # Verify a nondiagonal support bijection and the change to its complement.
    other = sorted(set(product(E, repeat=2)) - Y)
    off = [0]*16**4
    for (u, v), (a, b) in zip(sorted(Y), other, strict=True):
        for x, X in product(E, repeat=2):
            off[cell(x, X, u, v)] = chi[M[x][a] ^ M[X][b]]
    spectrum = fwht(off)
    check(all(abs(spectrum[cell(dual[a], dual[b], y, w)]) == 256*((a, b) not in Y)
              for a, b, y, w in product(E, repeat=4)), "complementary support")
    print("  All 65,536 entries and frequencies of each binary kernel")


def singular_list():
    # Two masks select signed versions of H_4 summing with H_4 to a singular sign square.
    h = [[walsh(i, j) for j in range(4)] for i in range(4)]
    summands = [h] + [[[x*(2*((mask >> (4*i+j)) & 1)-1) for j, x in enumerate(row)]
                       for i, row in enumerate(h)] for mask in (34850, 21445)]
    for mat in summands:
        verify_hadamard(mat)
    total = [[sum(m[i][j] for m in summands) for j in range(4)] for i in range(4)]
    check(determinant(total) == 0 and all(abs(x) == 1 for row in total for x in row),
          "exceptional block")
    return h, summands, total


def list_lift():
    h, summands, total = singular_list()
    eps = [1, -1, 1]
    sigma = [0, 1, -1]
    for x, y in product(range(4), repeat=2):
        a = [m[x][y] for m in summands]
        b = h[x][y]
        D = [[a[i] if i == l else sigma[(l-i) % 3]*b for l in range(3)] for i in range(3)]
        check(list(map(sum, D)) == list(map(sum, zip(*D))) == a, "line list margins")
        for z in range(4):
            active = [z == 3 or z == i for i in range(3)]
            f = 1 if z == 3 else eps[z]
            values = [eps[i]*f*b + sum(D[i][l]-eps[i]*eps[l]*b
                                       for l in range(3) if active[l]) for i in range(3)]
            check(values == (a if z == 3 else [row[z] for row in D]), "binary list")
            # Mean-zero line replacement plus the exceptional constant part.
            for scale in (16, 208):
                lhs = scale*f*b + sum((scale*active[l]-1)*(a[l]-eps[l]*b) for l in range(3))
                lhs += sum(a)-b
                check(lhs == scale*sum(values), "constant cancellation")
        for i in range(3):
            seven = D[i] + [eps[i]*b, -eps[i]*b]*2
            check(sum(seven) == a[i], "prime lift at the origin")
            ref = [b if l == i else d for l, d in enumerate(seven)]
            check(all(d-e == (l == i)*(a[i]-b) for l, (d, e) in enumerate(zip(seven, ref))),
                  "one continuing difference")
    print("  List induction, spare lines and cancellation with a singular exceptional block")


def surviving_pairs():
    # Keep whole binary fibers above an initial interval of the prime-plane times.
    E = range(16)
    n = 3
    for cut in (1, 25, 70):
        counts = {}
        for point, old in product(range(25), range(n)):
            if (4*point % 25)*n+old >= cut:
                continue
            # One coset test in F_5^2. The binary line test adds 16^2
            # independent repetitions for every retained coset and time.
            label = ((point//5-3*point) % 5, old)
            counts[label] = counts.get(label, 0) + 1
        check(sum(counts.values()) == cut and max(counts.values()) <= 5, "retained times")
    for slope in (0, 1, 2):
        binary = {}
        for x, X, u, v in product(E, repeat=4):
            key = x ^ mul(slope, X), v ^ mul(slope, u)
            binary[key] = binary.get(key, 0) + 1
        check(len(binary) == 256 and set(binary.values()) == {256}, "binary coset sizes")
    # Both pieces of the binary correction have at most two character tests.
    for a, b in product(E, repeat=2):
        for left, right in product((1, -1), repeat=2):
            check(sum(walsh(x, a) == left and walsh(x, b) == right for x in E) % 2 == 0,
                  "whole linear pairs")
    print("  Whole binary fibers, unequal prime cosets and parity after two tests")


def coset_closure():
    # Test the size bound in its range of validity, for a vertical subspace
    # and for a subspace with nontrivial first projection. Keep one point per coset.
    g = 1024
    powers = [1]
    for _ in range(g-2):
        x = powers[-1] << 1
        powers.append(x ^ 0x409 if x & g else x)  # X^10+X^3+1
    check(set(powers) == set(range(1, g)), "primitive binary polynomial")
    logs = {x: i for i, x in enumerate(powers)}

    def times(x, y):
        return powers[(logs[x]+logs[y]) % (g-1)] if x and y else 0

    def tr(x):
        ans = 0
        for _ in range(10):
            ans ^= x
            x = times(x, x)
        check(ans in (0, 1), "trace in F_2")
        return ans

    trace_table = list(map(tr, range(g)))
    slopes = (0, 1)
    for d, h, m in ((1, 128, 6), (2, 4, 7)):
        f, lam = d*h, 2*d
        check(g >= len(slopes)*4*f and g >= len(slopes)*2*(1 << m), "binary hypotheses")
        vs = range(g >> m)
        dual = [x for x in range(g) if all(trace_table[times(c, x)] == c % 2 for c in vs)]
        check(len(dual) == 1 << m and 0 not in dual, "prescribed functional")
        # In exponent coordinates each translate of the dual affine coset
        # can be represented by one Python integer.
        mask = sum(1 << logs[x] for x in dual)
        whole = (1 << (g-1))-1
        covers = [((mask >> j) | (mask << (g-1-j))) & whole for j in range(g-1)]
        missing, strip = whole, [0]
        while missing:
            j = max(range(g-1), key=lambda k: (missing & covers[k]).bit_count())
            strip.append(powers[j])
            missing &= ~covers[j]
        check(2*lam*len(strip) <= g, "hitting set size")
        dual_set = set(dual)
        check(all(any(times(x, u) in dual_set for u in strip) for x in powers), "hitting set")

        def representative(u, v):
            return u & -d, (v ^ (33*(u & (d-1)))) & -h

        cells = {representative(u, v) for u in strip for v in range(g)}
        check(len(cells)*f <= d*g*len(strip), "cost of the closed strip")
        cells.update(representative(u, times(c, u)) for u in range(g) for c in slopes)
        check(len(cells)*f <= g*(d*len(strip)+f*len(slopes)) <= g*g//2, "line closure")
        check(g*g % (2*f) == 0, "whole coset completion")
        for a in range(d):
            for b in range(h):
                check(all(representative(u ^ a, v ^ b ^ (33*a)) == (u, v) for u, v in cells),
                      "subspace invariance")
    print("  Vertical and tilted support closures in the field of order 1,024")


def main():
    masks()
    coset_closure()
    surviving_pairs()
    list_lift()
    print("Binary mask and lift checks passed")


if __name__ == "__main__":
    main()
