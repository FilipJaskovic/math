"""Exact small models of the array mixing, free pairs and border normalization."""

from fractions import Fraction as F
from itertools import product

from check_additive import verify_hadamard
from check_seeds import check, dot, walsh


def paley(p):
    residues = {i*i % p for i in range(1, p)}
    a = [[1 if i == j or (i-j) % p in residues else -1 for j in range(p)] + [1]
         for i in range(p)] + [[-1]*p+[1]]
    verify_hadamard(a)
    return a


def tensor_with_walsh(mat, k):
    return [[x*walsh(i, j) for x in row for j in range(k)] for row in mat for i in range(k)]


def local_order(n):
    if n & (n-1):
        return paley(n-1)
    return [[walsh(i, j) for j in range(n)] for i in range(n)]


def compress(row):
    """Apply the unnormalized Walsh transpose to reserved coordinates."""
    n = len(row)
    result = [sum(walsh(i, j)*x for j, x in enumerate(row)) for i in range(n)]
    check(sorted(map(abs, result)) == [0]*(n-1)+[n], "one surviving coordinate")
    return next((i, x//n) for i, x in enumerate(result) if x)


def rounded_variance(widths):
    # After the last mixer the squared magnitude is h/mean.
    mean = F(sum(widths), len(widths))
    check(sum(F(h, mean) for h in widths) == len(widths), "reserved row norm")
    return sum((h-mean)**2/mean for h in widths)


def array():
    # Build order 16380 from a 60-square and pass it up to another level.
    # Check all reserved coordinates of the first level, then just margins.
    b, c, Q, L = 8, 32, 8, 23
    special = 60
    verify_hadamard(paley(special-1))
    for depth in range(3):
        m = special+4
        n = b*c*m-4
        z = F(n, b*c)
        t = Q*((z-L)//Q)
        s = n-b*c*t
        check(t == m-24 and n % Q == special % Q == 4, "nested orders")
        increments = {(i, j): m-t for i in range(b) for j in range(c)}
        increments[0, 0] = special-t
        check(sum(increments.values()) == s, "increment total")
        energy = sum(x*x for x in increments.values())/z
        check(energy >= F(s*s, n), "extra square replacement")
        check(sum((x+t-z)**2 for x in increments.values())/z <= energy, "scale residual")
        selected = set()
        directional = [0, 0]
        for flip in (False, True):
            rows, cols = (c, b) if flip else (b, c)
            u, v = [4]+[8]*(rows-1), [8]*rows
            U, V = sum(u), sum(v)
            D = (s-U-V)//rows
            check(U in (60, 252) and (s-U-V) % (rows*Q) == 0, "prime sums and residue")
            check(rounded_variance(u)+rounded_variance(v) == F(16*(rows-1), U),
                  "width variance")
            spread = paley(cols-1)
            placement = [[j for j in range(cols) if j % 5 == sl] for sl in range(5)]
            for i in range(rows):
                total = sum(increments[(j, i) if flip else (i, j)] for j in range(cols))
                check(total == D+u[i]+v[i], "ordinary batch count")

            for offset, widths in enumerate((u, v), 1):
                start = 0
                mixer = local_order(sum(widths))
                verify_hadamard(mixer)
                for i, h in enumerate(widths):
                    choices = placement[(i+offset) % 5]
                    j = choices[(i//5) % len(choices)]
                    cell = (j, i) if flip else (i, j)
                    check(cell not in selected and cell != (0, 0), "five disjoint slices")
                    selected.add(cell)
                    check(m % (Q*h) == 0 and m-Q*h < t+h <= m, "least tensor multiple")
                    if depth == 0:
                        step = m//h
                        reserved = list(range(0, m, step))
                        order = [z for z in range(m) if z % step]+reserved
                        check(sorted(order) == list(range(m)) and len(order)-h >= t,
                              "reserved indices fit the extra part")
                        # Use nonsymmetric factors, so the two orientations matter.
                        left = paley(h-1)
                        tensor = tensor_with_walsh(left, step)
                        if flip:
                            tensor = list(zip(*tensor))
                        backwards = list(zip(*left))
                        for x, y in product(range(t), range(cols)):
                            strip = [spread[y][j]*(tensor[r][x] if flip else tensor[x][r])
                                     for r in reserved]
                            values = [dot(strip, row) for row in left]
                            nz = x//step
                            check(abs(values[nz]) == h and sum(map(abs, values)) == h,
                                  "singleton concentration")
                            if any(dot(strip, row) for k, row in enumerate(backwards) if k != nz):
                                directional[flip] += 1
                            check(all(abs(a) == 1 for a in mixer[start+nz]), "reserved signs")
                    start += h
        check(len(selected) == 2*(b+c), "reservation count")
        check(all(value % Q == 0 and 0 < value <= 5*L for key, value in increments.items()
                  if key not in selected and key != (0, 0)), "integral unused cells")
        if depth == 0:
            check(all(directional), "reversed transform detected in both orientations")
        special = n
    print("  Three nested 8 by 32 arrays and both directions with nonsymmetric factors")


def outer():
    # Four group indices and four labels. Difference 3 carries the
    # retained support, and 0,1,2 are the three free pairs per group.
    L, m = 4, 8
    pi, widths = [1, 3, 0, 2], [4, 8, 8, 4]
    groups = range(L)
    B = 20
    A = B*L + sum(widths)
    M = L*L*m
    n = M+A
    U = paley(sum(widths)-1)
    edges = [(i, j) for i in groups for j in groups if i ^ j != 3]
    increments = {(i, j): (B+widths[i]-16 if i == j else 8) for i, j in edges}
    check(sum(increments.values()) == A and rounded_variance(widths) == F(8, 3),
          "free-pair totals")
    H = {order: local_order(order) for order in (8, 16, 20)}
    a = [[0]*n for _ in range(n)]
    cursor = M
    reserve = [[] for _ in groups]
    other = [[] for _ in groups]
    sum_cubes = 0

    def coordinates(i, freq, pos, start):
        if pos < m:
            return [((L*i+label)*m+pos, walsh(label, freq)) for label in groups]
        return [(start+pos-m, 2)]

    for i, j in product(groups, repeat=2):
        inc = increments.get((i, j), 0)
        freq = ((i ^ j)+1) % L
        order = m+inc
        sum_cubes += order**3
        cols, rows = list(range(order)), list(range(order))
        if j == pi[i]:
            step = order//widths[i]
            cols = [y for y in cols if y % step] + list(range(0, order, step))
            reserve[i] = list(range(cursor+inc-widths[i], cursor+inc))
        if i == pi[j]:
            step = order//widths[j]
            rows = [y for y in rows if y % step] + list(range(0, order, step))
        other[i] += [c for c in range(cursor, cursor+inc) if c not in reserve[i]]
        for x, y in product(range(order), repeat=2):
            val = H[order][rows[x]][cols[y]]
            for r, u in coordinates(i, freq, x, cursor):
                for c, v in coordinates(j, freq, y, cursor):
                    check(a[r][c] == 0, "disjoint physical entries")
                    a[r][c] = u*v*val
        cursor += inc
    check(cursor == n and all(len(row) == B for row in other), "regular extra lists")
    check(all(abs(x) == 1 for row in a[:M] for x in row[:M]), "primary signs")
    check(sum(x*x for row in a[M:] for x in row[M:]) == L*L*sum(x*x for x in increments.values()),
          "extra square cost")
    check(sum(dot(x, y)**2 for x in a for y in a) == L**4*sum_cubes, "local scales")

    # The reverse edge has the same order and the transposed tensor.
    # Permute the extra coordinates to identify each edge with its reverse.
    starts = {}
    cursor = M
    for edge in edges:
        starts[edge] = cursor
        cursor += increments[edge]
    reverse = list(range(n))
    for (i, j), start in starts.items():
        for u in range(increments[i, j]):
            reverse[start+u] = starts[j, i]+u
    check(sorted(reverse) == list(range(n)), "reverse permutation")
    for mat in (a, [[a[reverse[y]][x] for y in range(n)] for x in range(n)]):
        for r, row in enumerate(mat[:M]):
            i = r//(L*m)
            for batch in zip(*other, strict=True):
                values = [row[c] for c in batch]
                check(all(abs(x) == 2*(j == i) for j, x in enumerate(values)), "ordinary batch")
                check(all(abs(dot(values, signs)) == 2 for signs in H4), "Walsh mixing")
            check(all(row[c] == 0 for j in groups if i != j for c in reserve[j]),
                  "single primary group")
            nz, sign = compress([row[c]//2 for c in reserve[i]])
            source = sum(widths[:i])+nz
            check(all(abs(x*sign) == 1 for x in U[source]), "reserved signs")
    for D in (1, 2, 3, 9):
        check(F((n+D)**2, n)-(n+2*D) == F(D**2, n), "trace correction")
    print("  Free and retained pairs, both extra strips, fourth moment and border trace")


def two_lists():
    # Keep differences 12..15 for the retained space. Use two different
    # planes for the two sets of exceptional widths. There is only one
    # diagonal order that is not divisible by the packet modulus.
    L, q, m = 16, 8, 64
    U, V, B = 132, 192, 768
    A = L*B+U+V
    u = [12]+[8]*(L-1)
    v = [8, 16]*(L//2)
    check(sum(u) == U and sum(v) == V and (A-U-V) % (q*L) == 0, "list congruences")
    check(rounded_variance(u)+rounded_variance(v) == F(15*16, 132)+F(256, 12),
          "two widths")
    mixers = [paley(131), tensor_with_walsh(paley(11), 16)]
    verify_hadamard(mixers[1])
    groups = range(L)

    def cycle(i, first, second):
        return i ^ (first if bool(i & first) == bool(i & second) else second)

    targets = [[cycle(i, 1, 2) for i in groups], [cycle(i, 4, 8) for i in groups]]
    edges = {(i, j) for i in groups for j in groups if i ^ j < 12}
    mean = F(A, len(edges))
    inc = {e: q*round(mean/q) for e in edges}
    occupied = set()
    for widths, perm in zip((u, v), targets):
        check(sorted(perm) == list(groups), "cycle permutation")
        for i, j in enumerate(perm):
            pair = {(i, j), (j, i)}
            check(pair <= edges and not occupied & pair, "disjoint cycle orientations")
            occupied |= pair
            step = q*widths[i]
            order = step*round((m+mean)/step)
            check(order-m >= widths[i], "reserved columns fit")
            inc[i, j] = inc[j, i] = order-m
            check(order//widths[i] % q == 0, "tensor divisor")
    for i in groups:
        inc[i, i] = B+u[i]+v[i]-sum(inc.get((i, j), 0) for j in groups if j != i)
    check(sum(inc.values()) == A and min(inc.values()) > 0, "increment total")
    check({key for key, x in inc.items() if (m+x) % q} == {(0, 0)}, "one special cell")
    check((m+inc[0, 0]) % 4 == 0, "special order")
    for transpose in (False, True):
        for i in groups:
            total = sum(inc.get((j, i) if transpose else (i, j), 0) for j in groups)
            check(total-u[i]-v[i] == B, "equal regular batches")
            for widths, perm, mixer in zip((u, v), targets, mixers):
                edge = (perm[i], i) if transpose else (i, perm[i])
                h = widths[i]
                step = (m+inc[edge])//h
                left, right = local_order(h), local_order(step)
                offset = sum(widths[:i])
                for x in range(m):
                    row = [left[x//step][j]*right[x % step][0] for j in range(h)]
                    response = [dot(row, r) for r in left]
                    check(sum(abs(x) for x in response) == h and abs(response[x//step]) == h,
                          "concentration on the rectangular tensor")
                    check(all(abs(x) == 1 for x in mixer[offset+x//step]), "final signs")
    print("  Two disjoint cycles, both list orientations and the unique exceptional order")


def subdivision():
    # Keep one binary frequency and split the old indices with a
    # non-dyadic, nonsymmetric factor. The remaining local order is one.
    B, ell = 4, 12
    small = paley(ell-1)
    groups = list(product(range(B), range(ell)))
    L = len(groups)
    n = L**2
    for i, s in groups:
        free = [(j, t) for j, t in groups if i ^ j != 3]
        frequencies = {((i ^ j)+1, t) for j, t in free}
        check(len(free) == len(frequencies) == 3*L//4, "free label bijection")
        check((i, s) in free and all(f for f, _ in frequencies), "free diagonal")

    def blocks(side):
        # The observed endpoint has binary group i and label u, with
        # subdivision s and label x. Build a bit string for each opposite group.
        for (i, s), (u, x) in product(groups, repeat=2):
            row = 0
            for j, t in groups:
                k = (i ^ j)+1
                if k == B:
                    # Binary character zero carries the old ell by ell factors.
                    if side:
                        signs = [small[t][s]*small[y][x] for _, y in groups]
                    else:
                        signs = [small[s][t]*small[x][y] for _, y in groups]
                else:
                    modulus = walsh(u, k)*small[x][t]
                    signs = [modulus*walsh(v, k)*small[y][s] for v, y in groups]
                    check(sum(signs) == 0, "orthogonal to old constants")
                row = (row << L) | sum(1 << r for r, sign in enumerate(signs) if sign < 0)
            yield row

    rows, cols = (list(blocks(side)) for side in (False, True))
    check(len(rows) == len(cols) == n == 2304, "refined size")
    # Blocks were appended in reverse bit order, labels in increasing bit order.
    def bit(i):
        return (L-1-i//L)*L+i % L

    for j, col in enumerate(cols):
        mask = 1 << bit(j)
        check(col == sum(1 << bit(i) for i, row in enumerate(rows) if row & mask),
              "transposed endpoints")
    for mat in (rows, cols):
        for i, x in enumerate(mat):
            check(all((x ^ y).bit_count() == n//2 for y in mat[:i]), "refined Gram")
    print("  All entries and both Grams of order 2,304 with factor 12")


H4 = local_order(4)


def main():
    array()
    outer()
    two_lists()
    subdivision()
    print("Mixing checks passed")


if __name__ == "__main__":
    main()
