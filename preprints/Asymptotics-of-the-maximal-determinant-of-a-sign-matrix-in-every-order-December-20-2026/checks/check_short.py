"""Exact tests of the two skew orientations, read concatenation, pairings and patches."""

from collections import Counter
from functools import cache
from itertools import product
from math import prod
from random import Random

from check_cyclic import signs, small_skew
from check_packets import BASE, insert, multiply, read, repeat, verify_packet
from check_seeds import check, design, walsh


def chosen(packet, i, j, reverse=False, sign=1):
    """Expose the signed (i,j) coefficient sequence as a color-zero read at row zero."""
    result = []
    for block in packet[::-1] if reverse else packet:
        result.append([{(column ^ (j % 2)): sign*value*walsh(column//2, j//2)
                        for column, value in block[x ^ i].items()} for x in range(len(block))])
    return result


def joined_reads():
    # Keep one shared color bit and let each packet act on its own idle label.
    left, right = repeat(BASE), insert(BASE, BASE)
    m, n = len(left[0])//2, len(right[0])//2
    labels = list(product(range(m), range(n), range(2)))
    a = [[{2*(j//2*n+y)+j%2: z for j, z in block[2*x+c].items()}
          for x, y, c in labels] for block in left]
    b = [[{2*(x*n+j//2)+j%2: z for j, z in block[2*y+c].items()}
          for x, y, c in labels] for block in right]
    joined = multiply(a, b)
    verify_packet(joined)
    for r, (x, y, color) in enumerate(labels):
        source, first, second = read(joined, r), read(left, 2*x+color), read(right, 2*y)
        for u, v in product(range(len(left)), range(len(right))):
            check(source[2*len(right)*u+v] == first[u]*second[v], "two independent idle labels")


def windows():
    for packet in (BASE, multiply(BASE, BASE)):
        entries = signs(packet)
        nu = 2*len(packet)+1
        windows = []
        for i, j in product(range(2), repeat=2):
            def cycle(d):
                d %= nu
                if d == 0:
                    return 1-2*(i > j)
                if d <= len(entries):
                    return entries[d-1][i][j]
                return -entries[nu-d-1][j][i]

            plus = chosen(packet, i, j)
            minus = chosen(packet, j, i, reverse=True, sign=-1)
            word = minus
            for part in (plus, chosen(BASE, 0, 0, sign=cycle(0)), minus, plus):
                word = insert(part, word)
            verify_packet(word)
            seq = read(word, 0)
            check(seq[:2*nu-1] == [cycle(d) for d in range(1-nu, nu)], "both half-cycles")
            windows.append(seq)
        for left, right in product(windows, repeat=2):
            times = [2*len(right)*x+y for x, y in product(range(nu), repeat=2)]
            check(len(set(times)) == nu**2, "mixed time list")
            for x, y in product(range(1-nu, nu), repeat=2):
                at = (nu-1)*(2*len(right)+1)+2*len(right)*x+y
                u, j = divmod(at, 2*len(right))
                join, v = divmod(j, len(right))
                check(join == 0 and u == x+nu-1 and v == y+nu-1, "color-zero product window")
        # A nontrivial slot orientation even when each read has length one.
        check(len({tuple(w[:2*nu-1]) for w in windows}) > 1, "varying half-cycles")

    for nu in (3, 5, 7, 9, 15, 17, 29, 33):
        packet, widths = BASE, []
        while len(packet) <= nu:
            widths.append(read(packet, 0))
            packet = multiply(packet, BASE)
        for u, v in product(range(nu), repeat=2):
            total = 1
            for a, b in zip(widths, widths[1:]):
                n = len(a)
                mu = (nu+n-1)//n
                check(mu <= nu and nu*mu*n <= 2*nu**2, "telescoping capacity")
                z = u % n - v % n
                offset = n*((u//n) % 2-(v//n) % 2)
                total += b[(z+offset) % (2*n)] - a[z % n]
                check(total == b[(u-v) % (2*n)], "dyadic read transition")
            check(total == widths[-1][(u-v) % len(widths[-1])], "constant to last dyadic read")
    print("  Two-sided cyclic windows and constant-to-read comparisons")


@cache
def doubled(i, j, h):
    """Evaluate the h doublings recursively, before normalization."""
    if h == 0:
        return BASE_SKEW[i][j]
    a, b = divmod(i, 2)
    c, d = divmod(j, 2)
    return doubled(a, c, h-1)*walsh(b, d)+(a == c)*(d-b)


BASE_SKEW = small_skew()


@cache
def alpha(i, h):
    last = (len(BASE_SKEW) << h)-1
    return 1 if i == last else doubled(i, last, h)


def exact(i, j, h):
    return alpha(i, h)*alpha(j, h)*doubled(i, j, h)


def generic(i, j, h):
    hi, x = divmod(i, 1 << h)
    hj, y = divmod(j, 1 << h)
    base = BASE_SKEW[hi][hj] if hi != hj else 1
    return alpha(i, h)*alpha(j, h)*base*walsh(x, y)


def deletions():
    h = 3
    p = len(BASE_SKEW) << h
    q, d = p-1, 2**h+1
    a = [[exact(i, j, h) for j in range(p)] for i in range(p)]
    cell = design(a)
    v = 2*p*q+1
    cols = [1+x*q+i for x in (0, 1, p-2) for i in (1, 3, p-3)]
    yset = list(range(1, 2*(d-2)-1, 2)) + [p-3]
    j = q//2
    rows = [j*q+y for y in yset] + [q*q+q*p+j, v-1]
    check(len(set(cols)) == len(set(rows)) == d, "odd-sized product witnesses")
    check(all(prod(cell(i, k) for k in cols) == -1 for i in range(v)), "whole column deletion")
    check(all(prod(cell(i, k) for i in rows) == -1 for k in range(v)), "whole row deletion")
    for i, j in product(range(p), repeat=2):
        if i >> h != j >> h:
            check(a[i][j] == generic(i, j, h), "off-high Walsh product")
    print(f"  Non-dyadic skew order {p}, both whole-line products at Barba order {v:,}")


def tables(row, col, kind, half, h):
    """Compute actual, generic, exact first and exact second using both coordinate orders."""
    last = (len(BASE_SKEW) << h)-1
    u, r = row
    v, s = col
    gx, gy = lambda i, j: generic(i, j, h), lambda i, j: exact(i, j, h)
    if kind == "top":
        # Column tuple is (i,x); the first ordinary column coordinate in the paper is x.
        value = -(gy(v, r)-(v == r)) if s == last else (v == u)+gy(v, u)*(gy(s, r)-(s == r))
    else:
        f = 1 if r == last else gy(r, s)-(r == s)
        value = (u == v)+half*gy(u, v)*f
    pairs = ((u, v), (r, s))
    if kind == "top" and s == last:
        pairs = ((None, None), (r, v))

    def rule(first, second):
        if kind == "top" and s == last:
            return -(gy(v, r)-(v == r)) if second else -gx(v, r)
        if first and u == v:
            return 1
        a, b = (v, u) if kind == "top" else (u, v)
        c, d = (s, r) if kind == "top" else (r, s)
        t1 = gy(a, b) if first else gx(a, b)
        t2 = gy(c, d)-(c == d) if second else gx(c, d)
        sign = 1 if kind == "top" else half*(1-2*(r == last))
        return sign*t1*t2

    base, first, second = rule(0, 0), rule(1, 0), rule(0, 1)
    same = tuple(a is not None and (a >> h) == (b >> h) for a, b in pairs)
    check(rule(1, 1) == value, "full Barba orientations")
    check(all(abs(x) == 1 for x in (base, first, second, value)), "all three comparison signs")
    check((same[0] or first == base) and (same[1] or second == base), "support per equality")
    residual = value-(first+second-base)
    check(not residual or all(same), "two high equalities required")
    check(residual in (-4, -2, 0, 2, 4), "sparse leftover")
    return base, first, second, residual


def slices():
    h = 13
    k = 1 << h
    last = len(BASE_SKEW)*k-1
    # Fixed high indices include infinity and other low strings at the last label.
    endpoints = [0, 2, 17, k-1, k, 2*k+3, 9*k+5, last-k, last-2, last-1, last]
    seen = set()
    for kind, half in (("top", 1), ("bottom", 1), ("bottom", -1)):
        for u, r, v, s in product(endpoints, repeat=4):
            if (kind == "top" and last in (u, r, v)) or (kind == "bottom" and s == last):
                continue
            base, first, second, rest = tables((u, r), (v, s), kind, half, h)
            seen.add((kind, half, first != base, second != base, bool(rest)))
    for kind, half in (("top", 1), ("bottom", 1), ("bottom", -1)):
        check(any(a == kind and b == half and r for a, b, _, _, r in seen), "nonempty overlap")

    # Exhaust both linear forms on each triple. For the matching comparison
    # the competing form may also be the zero form.
    for a, b in product(range(8), repeat=2):
        classes = Counter((walsh(a, i), walsh(b, i)) for i in range(8))
        check(all(size % 2 == 0 for size in classes.values()), "common even fibers")

    rng = Random(20261220)
    rounds = 0
    for kind, half in (("top", 1), ("bottom", 1), ("bottom", -1)):
        for choice in range(3):
            # 0 = dense, 1 or 2 = one high equality and both opposite axes free.
            for test in range(18):
                rowbit = (1 if choice == 1 else 0) if choice else rng.randrange(2)
                colbit = rowbit if choice else rng.randrange(2)
                labels = [rng.randrange(15) for _ in range(4)]
                lows = [rng.randrange(k) for _ in range(4)]
                if choice:
                    pos = choice-1
                    labels[pos+2] = labels[pos]
                    if test % 2:
                        lows[pos+2] = lows[pos]
                sigrow, sigcol = [list() for _ in range(8)], [list() for _ in range(8)]
                for tau in range(3):
                    high = [3*x+rng.randrange(3) for x in labels]
                    if choice:
                        high[choice+1] = high[choice-1]
                    for x, y in product(range(8), repeat=2):
                        coords = [i*k+u for i, u in zip(high, lows)]
                        coords[rowbit] ^= x
                        coords[colbit+2] ^= 8*y
                        vals = tables(coords[:2], coords[2:], kind, half, h)
                        other = vals[choice] if choice else walsh((lows[0] ^ x), (lows[3] ^ (8*y)))
                        sigrow[x].append((vals[0], other))
                        sigcol[y].append((vals[0], other))
                for sig in (sigrow, sigcol):
                    check(all(m % 2 == 0 for m in Counter(map(tuple, sig)).values()),
                          "pairing simultaneous over times and the opposite endpoint")
                rounds += 1
    print(f"  Signed tables through the infinity cases and {rounds} time-independent pairings")


def clear_lines(data, n, rows, cols, rng):
    """Finish the star correction in the presence of unrelated exceptional strips."""
    mat = [[data[i, j] for j in range(n)] for i in range(n)]
    for i, j in product(range(n), repeat=2):
        if i in rows[1:] or j in cols[1:]:
            mat[i][j] += rng.randrange(-4, 5)
    for row in mat:
        row[cols[0]] += sum(row) % 2
    for j in range(n):
        mat[rows[0]][j] += sum(row[j] for row in mat) % 2

    def even():
        check(all(sum(z) % 2 == 0 for z in mat+list(zip(*mat))), "two strip parities")

    even()
    check(all(i in rows or j in cols or not mat[i][j] for i, j in product(range(n), repeat=2)),
          "support of the final discrepancy")
    for indices in (rows, cols):
        target = indices[0]
        for i in indices[1:]:
            # Remove twice an integer vector, then transfer one ternary row.
            z = [x % 2 for x in mat[i]]
            check(sum(z) % 2 == 0, "even ternary support before transfer")
            mat[i] = [0]*n
            mat[target] = [x+y for x, y in zip(mat[target], z)]
        mat = list(map(list, zip(*mat)))
        even()
    check(all(not x % 2 for row in mat for x in row), "cross removable by single lines")


def stars():
    # Keep the entire signed correction in a sparse matrix, in units of two.
    rng = Random(2601)
    for size in (2, 4, 8, 16, 32, 64):
        w = size//2
        n = 4*size
        rows, cols = rng.sample(range(n), n), rng.sample(range(n), n)
        vals = [rng.choice((-1, 1)) for _ in range(size)]
        data = Counter({(rows[i], cols[i]): vals[i] for i in range(size)})

        def patch(r, s, c, d, z, left, right):
            check(r != s and c != d and abs(z) == abs(left) == abs(right) == 1, "signed patch")
            for x, u in ((r, 1), (s, left)):
                for y, v in ((c, 1), (d, right)):
                    data[x, y] -= z*u*v

        for bit in (0, 1):
            pairs = []
            for p in range(w):
                i, j = 2*p+bit, size+p
                eps = rng.choice((-1, 1))
                delta = (1-2*bit)*vals[i]*eps
                pairs.append((rows[i], rows[j], cols[i], cols[j]))
                patch(*pairs[-1], vals[i], eps, delta)
            for pair in ((0, 1), (2, 3)):
                check(len({x[b] for x in pairs for b in pair}) == 2*w, "independent matched pairs")
        check(all(data[rows[size+i], cols[size+i]] == 0 for i in range(w)), "auxiliaries cancel")
        check(sum(abs(x) for x in data.values()) == 2*size, "two stars per pair")

        for flip in (False, True):
            centers, leaves = (cols, rows) if flip else (rows, cols)
            active = [(centers[size+i], leaves[2*i:2*i+2]) for i in range(w)]
            while len(active) > 1:
                check(sum(len(L) for _, L in active) == size, "constant total leaves")
                next_level = []
                for (u, a), (v, b) in zip(active[::2], active[1::2]):
                    for c, d in zip(a[::2], a[1::2]):
                        z = data[c, u] if flip else data[u, c]
                        other = data[d, u] if flip else data[u, d]
                        check(abs(z) == abs(other) == 1, "two nonzero leaves")
                        if flip:
                            patch(c, d, u, v, z, other*z, -1)
                        else:
                            patch(u, v, c, d, z, -1, other*z)
                    next_level.append((v, a+b))
                active = next_level
            center, L = active[0]
            check(all(abs(data[leaf, center] if flip else data[center, leaf]) == 1 for leaf in L),
                  "all signed leaves transferred")
        # Every patch leaves parity unchanged at both ends.
        for point in range(n):
            check(sum(data[point, y] for y in range(n)) % 2 == (point in rows[:size]), "row parity")
            check(sum(data[x, point] for x in range(n)) % 2 == (point in cols[:size]), "column parity")
        check(len({i for (i, j), z in data.items() if z and j not in cols[:size]}) == size,
              "only final column leaves")
        check(sum(abs(z) for z in data.values()) == 2*size, "only the two final star centers")
        # The last centers on the two sides absorb the transferred stars.
        clear_lines(data, n, [rows[size+w-1], *rows[-2:]], [cols[size+w-1], *cols[-3:]], rng)
    print("  Signed matching, both orientations of disjoint-star merging and final strips")


def main():
    joined_reads()
    windows()
    deletions()
    slices()
    stars()
    print("Short-sum checks passed")


if __name__ == "__main__":
    main()
