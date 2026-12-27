"""Permutation rounds, unequal packet periods and the restoration of deleted positions."""

from fractions import Fraction as F
from itertools import permutations, product
from random import Random

from check_additive import verify_hadamard
from check_packets import BASE, insert, multiply
from check_seeds import check, dot, walsh


def rounds(perm, depth):
    """Route i to perm[i] in the fixed symmetric schedule at the given depth."""
    m = len(perm)
    if m <= 1:
        return [[] for _ in range(2*depth)]
    inverse = [0]*m
    for i, j in enumerate(perm):
        inverse[j] = i
    colors = [-1]*m
    # If m is odd, start at the singleton on the input side.
    for i in reversed(range(m)):
        if colors[i] != -1:
            continue
        colors[i] = 0
        stack = [i]
        while stack:
            j = stack.pop()
            neighbors = [j ^ 1] if (j ^ 1) < m else []
            if (perm[j] ^ 1) < m:
                neighbors.append(inverse[perm[j] ^ 1])
            for k in neighbors:
                if colors[k] == -1:
                    colors[k] = 1-colors[j]
                    stack.append(k)
                check(colors[k] != colors[j], "alternating colors")
    if m % 2:
        check(colors[-1] == colors[inverse[-1]] == 0, "both singletons are even")
    first = [i for i in range(0, m, 2) if colors[i]]
    last = [i for i in range(0, m, 2) if colors[inverse[i]]]
    inside = [[] for _ in range(2*(depth-1))]
    for bit in (0, 1):
        block = [perm[i]//2 for i in range(m) if colors[i] == bit]
        for out, layer in zip(inside, rounds(block, depth-1), strict=True):
            out.extend(2*i+bit for i in layer)
    return [first]+inside+[last]


def schedule(p):
    depth = (len(p)-1).bit_length()
    route = rounds(p, depth)
    values = list(range(len(p)))
    result = []
    for h, layer in enumerate(route):
        d = 2**min(h, 2*depth-1-h)
        check(len(set(layer) | {i+d for i in layer}) == 2*len(layer), "disjoint swaps")
        check(all((i ^ (i+d)) == d for i in layer), "single bit in all swaps")
        for i in layer:
            values[i], values[i+d] = values[i+d], values[i]
        result.append((d, layer))
    check(all(values[j] == i for i, j in enumerate(p)), "permutation")
    return result


def z(packet, u, i, v, j):
    row = packet[(u-v) % len(packet)][i]
    return sum(value*walsh(label >> 1, j >> 1)
               for label, value in row.items() if not (label ^ j) & 1)


def periods():
    # Compare an order-96 signed permutation of Z(3) x H4 against Z(6) x H2.
    short = insert(BASE, BASE)
    unit = [[{j+2*k: x for j, x in row.items()} for k in range(4) for row in BASE[0]]]
    long = multiply(unit, short)
    a, D, q, n = 2, 16, 8, 3
    labels, size = a*D, a*D*n
    entries = range(size)
    A, H = [], []
    for i in entries:
        u, k = divmod(i, labels)
        c, l = divmod(k, a*q)
        row, ref = [], []
        for j in entries:
            v, r = divmod(j, labels)
            d, s = divmod(r, a*q)
            row.append(z(short, u, k % q, v, r % q)*walsh(k//q, r//q))
            ref.append(z(long, u+n*c, l % q, v+n*d, s % q)*walsh(l//q, s//q))
        A.append(row)
        H.append(ref)
    verify_hadamard(A)
    verify_hadamard(H)

    rng = Random(163)
    for X in (A, list(zip(*A))):
        p = list(entries)
        rng.shuffle(p)
        order = list(entries)
        # Reconstruct the permuted rows by adding the individual differences
        # along each source trajectory in the old time coordinates.
        correction = [[0]*size for _ in entries]
        for displacement, layer in schedule(p):
            for i in layer:
                j = i+displacement
                for source, target in ((i, j), (j, i)):
                    u, k = divmod(source, labels)
                    shift, new = divmod(k+target-source, labels)
                    for y in entries:
                        v, r = divmod(y, labels)
                        index = ((u-v+shift) % n)*labels+new
                        value = X[index][r]-X[((u-v) % n)*labels+k][r]
                        correction[order[source]][y] += value
                order[i], order[j] = order[j], order[i]
        signs = [rng.choice((-1, 1)) for _ in entries]
        for i, j in product(entries, repeat=2):
            change = (signs[i]-1)*X[i][j]+signs[i]*correction[i][j]
            check(change == signs[i]*X[p[i]][j]-X[i][j], "signed row differences")
    for k, l in product(range(labels), repeat=2):
        windows = {}
        for u, v in product(range(n), repeat=2):
            i, j = labels*u+k, labels*v+l
            val = A[i][j]-H[i][j]
            check(val == windows.setdefault(u-v, val), "different-period alignment")


    batches(A, H, a, D, n)
    batches(list(zip(*A)), list(zip(*H)), a, D, n)
    print("  Unequal label counts with both tensor orientations and multiple batches")


def batches(A, H, a, D, n):
    """Test Lemma 8.2 with varying even counts, including empty labels."""
    w, w0 = 8, 2
    labels = a*D
    times = range(n)
    counts = {(i, j): (3*i+2*j) % (1+w//2)
              for i in range(w) for j in range(len(A))}
    axis = 1
    for k in range(labels):
        parts = {}
        for l in range(labels):
            def window(X):
                return tuple(X[k+max(s, 0)*labels][l+max(-s, 0)*labels]
                             for s in range(1-n, n))
            parts.setdefault((window(A), window(H)), []).append(l)
        check(sum(map(len, parts.values())) == labels, "read partition")
        covered = set()
        for (f, g), columns in parts.items():
            for base in range(0, w, w0):
                rows, cols = {}, {}
                for i, u in product(range(base, base+w0), times):
                    left = k+labels*u
                    for c in range(counts[i, left]):
                        batch, slot = divmod(c, w0)
                        rows.setdefault(batch, []).append((i, u, slot, left, c))
                    for l in columns:
                        right = l+labels*u
                        repeat, index = divmod(l, a)
                        for d in range(counts[i, right]):
                            batch, slot = divmod(d*D+repeat, w0*D)
                            cols.setdefault(batch, []).append((i, u, slot, index, right, d))
                for line in rows.values():
                    check(len({x[:3] for x in line}) == len(line), "distinct row slots")
                for line in cols.values():
                    check(len({x[:4] for x in line}) == len(line), "distinct column slots")
                for line, other in product(rows.values(), cols.values()):
                    for (i, u, _, r, c), (j, v, _, z, s, d) in product(line, other):
                        loc = n-1+u-v
                        sign = walsh(axis, z)
                        value = (i == j)*sign*(f[loc]-g[loc])
                        check(sign*value == (i == j)*(A[r][s]-H[r][s]), "tensor sign")
                        if i == j:
                            key = (i, r, c, s, d)
                            check(key not in covered, "one batch per matching pair")
                            covered.add(key)
        expected = sum(counts[i, k+labels*u]*sum(counts[i, j] for j in range(len(A)))
                       for i in range(w) for u in times)
        check(len(covered) == expected, "all matching pairs covered")


def conditional():
    packet = multiply(BASE, BASE)
    times = list(product(range(2), repeat=2))
    Z = {(u, v): z(packet, *u, *v) for u, v in product(times, repeat=2)}
    for perm in ([1, 3, 0, 2], [6, 3, 7, 5, 0, 4, 2, 1]):
        M = len(perm)
        group = range(M)
        pairs = list(product(group, repeat=2))
        points = list(product(pairs, range(4), times))
        support = {d for d in group if (d*d+3*d+5) % 7 in (2, 3, 4, 5)}
        check(0 < len(support) < M, "proper support")

        # Each local matrix is H4 times Z(2), with two column orders.
        # Only the first order has a nonzero alternating square at 0,1.
        chosen = ([0, 2, 1, 3], [1, 0, 2, 3])

        def entry(pi, active, row, col):
            (y, l), r, u = row
            (yp, lp), c, v = col
            d = y ^ yp
            return walsh(l ^ lp, pi[d])*walsh(r, chosen[d in active][c])*Z[u, v]

        full = [[entry(perm, support, i, j) for j in points] for i in points]
        verify_hadamard(full)
        verify_hadamard(list(zip(*full)))
        # Count actual time reads up to sign over all internal labels.
        reads = set()
        for i, j in product(points, repeat=2):
            if i[2][0] or j[2][0]:
                continue
            row = (i[0], i[1], (1, i[2][1]))
            reads.add(entry(perm, support, i, j)*entry(perm, support, row, j))
        check(reads == {-1, 1}, "the two nonconstant and constant reads up to sign")

        # Telescope the comparisons through the routed images, restricting
        # swaps by the two endpoint signs. Include inactive differences too.
        current = list(group)
        steps = []
        for e, layer in schedule(perm):
            after = [x ^ e if x in layer or x ^ e in layer else x for x in current]
            active = {d for d in support if after[d] != current[d]}
            steps.append((current, active, e))
            current = after
        check(current == perm, "permutation of the images")
        for a, b in product(pairs, repeat=2):
            d = a[0] ^ b[0]
            idx = a[1] ^ b[1]
            for u, v in product(times if M == 4 else times[:1], times):
                total = 0
                for pi, active, e in steps:
                    for side in (-1, 1):
                        left = walsh(a[1], e) == side
                        right = walsh(b[1], e) == -side
                        total -= sum((-1)**(r+c)*entry(pi, active, (a, r*left, u), (b, c*right, v))
                                     for r, c in product(range(2), repeat=2))
                expected = (d in support)*Z[u, v]*(walsh(idx, perm[d])-walsh(idx, d))
                check(total == expected, "restricted local matrices and all image changes")
    print("  Conditional local matrices of orders 256 and 1024 and all swap differences")


def restore():
    # The leading 4 by 4 part of the old matrix is a Hadamard matrix.
    # Give the two strips independent signs to check both orientations.
    b, T = 4, 4
    M = [[walsh(i, j) for j in range(T)] + [(-1)**i] for i in range(T)]
    M.append([1, 1, -1, 1, -1])
    indices = list(product(range(b), range(b), range(T)))
    new = [[walsh(x ^ u, y ^ v)*M[i][j] for u, v, j in indices] + [M[i][-1]]
           for x, y, i in indices]
    new.append([M[-1][i] for x, y, i in indices]+[b*M[-1][-1]])
    primary = len(indices)
    for mat, old in ((new, M), (list(zip(*new)), list(zip(*M)))):
        for i in range(T):
            for row, x in zip(mat[:-1], indices):
                check(sum(row[i:primary:T]) == b*old[x[2]][i], "constant block")
            check(sum(mat[-1][i:primary:T]) == b*b*old[-1][i], "strip")
        for i, row in enumerate(mat[:-1]):
            for j, col in enumerate(mat[:-1]):
                r, s = indices[i][2], indices[j][2]
                expected = b*b*T*(i == j)+dot(old[r], old[s])-T*(r == s)
                check(dot(row, col) == expected, "restored Gram on the complement")
    for d in (1, 3, 5):
        old, extended = T+d, b*b*T+d
        overlap2 = F((b*T+d)**2, old*extended)
        check(1-overlap2 == F(T*d*(b-1)**2, old*extended) <= F(d, old), "rotation")
        check(F(T, old) >= F(T*T, old*old), "last-stage projection")


def rounding():
    for powers in ([13, 7, 10], [16, 7, 10, 13, 16, 19, 22, 25]):
        factors = [2**k for k in powers]
        a = 28
        for offset in (0, 4, 8, 100):
            N = a*(factors[0]**2-2025)
            for b in factors[1:]:
                N *= b*b
            N += offset
            P, d = factors[0]**2, 0
            for i, b in enumerate(factors[1:]):
                X = F(N, a)
                for larger in factors[i+2:]:
                    X /= larger**2
                last = i == len(factors)-2
                ell = 48 if last else 1
                check(not last or ell % 16 == 0, "subdivision is a packet multiple")
                step = 2**(4+2*i)*ell**2
                ideal = (X-P)/(b*b-1)
                T = step*((ideal//step-1) if last else (1-(-ideal//step)))
                check(0 < T < P-d and T % step == 0, "retained subset is primary")
                check(T % (16*ell**2) == 0, "local order keeps packet factor")
                d = P-T
                P = b*b*T+d
                check(P % 16 == 0, "successive residue preserved")
                signed = (X-P if last else P-X)
                check(1 <= signed/(step*(b*b-1)) < 2, "one to two rounding steps")
            check(0 < N-a*P and (N-a*P) % 16 == N % 16, "positive final increment")


def main():
    count = 0
    for m in range(1, 9):
        for p in permutations(range(m)):
            schedule(p)
            count += 1
    periods()
    conditional()
    restore()
    rounding()
    print(f"All {count:,} permutations through size eight, unequal periods and restoration passed")


if __name__ == "__main__":
    main()
