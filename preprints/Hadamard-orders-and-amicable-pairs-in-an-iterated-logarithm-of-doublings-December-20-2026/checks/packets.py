"""Construct packets and check all coefficient identities with exact arithmetic."""

from collections import Counter
from itertools import combinations, product
from random import Random


def negative_mask(signs):
    return sum((value < 0) << index for index, value in enumerate(signs))


def check_hadamard(rows):
    order = len(rows)
    assert all(0 <= bits < (1 << order) for bits in rows)
    assert all(2 * (a ^ b).bit_count() == order for a, b in combinations(rows, 2))


# A coefficient is the sparse list of (row, column, sign) entries.
# The colour of either index is its parity.
ONE = [[(0, 0, 1), (0, 1, 1), (1, 0, 1), (1, 1, -1)]]


def width(packet):
    return len(packet[0]) // 2


def copies(packet, k):
    d = width(packet)
    assert k % d == 0
    return [[(i+off, j+off, sign) for off in range(0, k, d) for i, j, sign in a]
            for a in packet]


def selected(a, b, colour):
    return [(i, j, x*y) for i, m, x in a if m % 2 == colour
            for n, j, y in b if m == n]


def multiply(v, w):
    k = max(width(v), width(w))
    return [selected(a, b, c)
            for a in copies(v, k) for c in range(2) for b in copies(w, k)]


def insert(v, w):
    k, l = width(v), width(w)
    unit = copies(ONE, k)[0]

    def index(i, j):
        # High to low inside each colour: first tensor colour, then both old lists.
        # The outer block is added below. The low bit is the sum of the colours.
        return ((i & 1)*(k//2) + (i >> 1))*l + (j ^ (i & 1))

    def outside(colour):
        return [[(index(i, t), index(j, t), x)
                 for i, j, x in selected(unit, a, colour) for t in range(l)]
                for a in v]

    middle = [[(index(t, i), index(t, j), x)
               for i, j, x in b for t in range(k)] for b in w]
    top = outside(0)+middle+outside(1)
    d = k*l
    answer = []
    for t, a in enumerate(top):
        if len(v) <= t < len(v)+len(w):
            answer.append([(i, j+d, x) for i, j, x in a]
                          + [(j+d, i, -x) for i, j, x in top[-1-t]])
        else:
            answer.append(a+[(j+d, i+d, x) for i, j, x in top[-1-t]])
    return answer


def pair_up(packet):
    # Two interlaced copies. The old colour stays in bit zero.
    return [[(2 * (i & ~1) + 2 * p + (i & 1), 2 * (j & ~1) + 2 * p + (j & 1), x)
             for i, j, x in a for p in range(2)] for a in packet]


def paired(packet):
    k = width(packet)
    assert k % 4 == 0
    expected = {(i, c) for i in range(k) for c in range(2)}
    for a in packet:
        entries = {(i, j) for i, j, x in a}
        assert len(a) == len(entries) == 2 * k
        assert all(abs(x) == 1 and (i ^ 2, j ^ 2) in entries for i, j, x in a)
        assert {(i, j % 2) for i, j in entries} == expected
        assert {(j, i % 2) for i, j in entries} == expected
    return packet


def sandwich_transpose(a):
    # B a^T B / 2 with B acting on pair bits within each colour.
    counts = Counter()
    for i, j, x in a:
        for r in (j, j ^ 2):
            for s in (i, i ^ 2):
                sign = (-1 if r & j & 2 else 1) * (-1 if i & s & 2 else 1)
                counts[r, s] += sign * x
    assert all(v in (0, 2, -2) for v in counts.values())
    return [(r, s, v // 2) for (r, s), v in counts.items() if v]


def grow(packet):
    paired(packet)
    k = width(packet)
    cap = copies(ONE, k)[0]
    outer = [selected(selected(cap, a, c), cap, d)
             for c in range(2) for a in packet for d in range(2)]
    center = [(i, j, -1 if i & j & 2 else 1) for i in range(k) for j in (i, i ^ 2)]
    full = []
    for t, a in enumerate(outer):
        if t == 2 * len(packet):
            full.append([(i, j + k, x) for i, j, x in center] +
                        [(i + k, j, x) for i, j, x in center])
        full.append(a + [(i + k, j + k, -x) for i, j, x in sandwich_transpose(outer[-1-t])])
    # The next colour is the sum of the old colour and the pair bit.
    def recolour(i):
        return i ^ ((i >> 1) & 1)

    return paired([[(recolour(i), recolour(j), x) for i, j, x in a] for a in full])


def scramble(packet, rng):
    # Independent signed permutations preserving pairs and colours.
    k = width(packet)
    def index_map():
        result = [0] * k
        for c in (0, 1):
            perm = list(range(k // 4))
            rng.shuffle(perm)
            for i, j in enumerate(perm):
                bit = rng.randrange(2)
                for p in (0, 1):
                    result[4*i + 2*p + c] = 4*j + 2*(p ^ bit) + c
        return result, rng.choices((-1, 1), k=k)

    rows, u = index_map()
    cols, v = index_map()
    return [[(rows[i], cols[j], u[i] * v[j] * x) for i, j, x in a] for a in packet]


def double_to(packet, target):
    while len(packet) < target:
        packet = multiply(packet, ONE)
    assert len(packet) == target
    return packet


def verify(packet, dense=True):
    """Check all lags of V*V. Optionally materialize the ordinary matrix."""
    k, n = width(packet), len(packet)
    expected = {(i, c) for i in range(k) for c in (0, 1)}
    columns = []
    for coefficient in packet:
        assert len(coefficient) == 2*k and all(abs(x) == 1 for i, j, x in coefficient)
        assert {(i, j%2) for i, j, x in coefficient} == expected
        assert {(j, i%2) for i, j, x in coefficient} == expected
        entries = [[] for _ in range(k)]
        for i, j, x in coefficient:
            entries[i].append((j, x))
        columns.append(entries)
    for h in range(n):
        gram = Counter()
        for a, b in zip(packet[h:], columns):
            for i, j, x in a:
                for r, y in b[i]:
                    gram[j*k+r] += x*y
        if h == 0:
            for i in range(k):
                gram[i*k+i] -= 2*n
        assert not any(gram.values())
    print(f"Checked all {n} Gram coefficients for width {k} (order {k*n:,})")
    if not dense:
        return

    # Transpose coefficients first, as in the column-only evaluation lemma.
    words = [[[0]*n for _ in range(k)] for _ in range(k)]
    for t, a in enumerate(packet):
        for j, i, x in a:
            for b in range(j % 2, k, 2):
                words[i][b][t] += x*(-1)**((j & b) >> 1).bit_count()
    assert all(abs(x) == 1 for row in words for word in row for x in word)
    masks = [negative_mask(x for word in row for x in word[t:]+word[:t])
             for row in words for t in range(n)]
    check_hadamard(masks)
    print(f"  Every row pair of the expanded order {n*k:,} passed.")

    if n*k <= 100:
        # Keep shifts 1,...,n on the cycle of length 2n+1.
        v = 2*n + 1
        rows = []
        for row in words:
            blocks = [[0] + word + [0]*n for word in row]
            for t in range(v):
                rows.append([x for block in blocks for x in block[-t:]+block[:-t]])
        for i, row in enumerate(rows):
            assert sum(x*x for x in row) == n*k
            for j in range(k):
                assert row[j*v + i%v] == 0
                for a in range(v):
                    if a != i%v:
                        assert abs(row[j*v+a]) + abs(rows[i//v*v+a][j*v+i%v]) == 1
        assert all(sum(x*y for x, y in zip(a, b)) == 0 for a, b in combinations(rows, 2))
        print(f"  Every block and row product of the order-{k*v} tournament array passed.")


def pair_blocks():
    for flip, x, y in product((0, 2), (-1, 1), (-1, 1)):
        entries = [(0, flip, x), (2, 2 ^ flip, y)]
        image = sandwich_transpose(entries)
        assert sorted(i for i, j, s in image) == [0, 2]
        assert sorted(j for i, j, s in image) == [0, 2]
        assert all(abs(s) == 1 for i, j, s in image)
        assert sorted(sandwich_transpose(image)) == entries
    print("All eight signed permutations passed the pair-bit conjugation test.")


def assembly():
    three = insert(ONE, ONE)
    two = multiply(ONE, ONE)
    for b, r, c, w, u, v, base, first, second, third in (
            (1, 1, 1, 1, 1, 1, ONE, ONE, ONE, ONE),
            (1, 2, 2, 1, 1, 1, ONE, two, two, two),
            (3, 1, 1, 1, 1, 1, three, ONE, ONE, ONE),
            (1, 2, 1, 3, 1, 1, ONE, multiply(three, ONE), ONE, two),
            (1, 1, 1, 1, 3, 1, ONE, ONE, three, ONE),
            (1, 1, 1, 1, 1, 3, ONE, ONE, ONE, three)):
        first = insert(double_to(first, (1 << (r-1))*w), ONE)
        left = multiply(multiply(base, ONE), first)
        # Three products with two successive insertions.
        middle = insert(double_to(second, (2 << r)*u), left)
        packet = insert(double_to(third, (2 << r)*c*v), middle)
        assert len(packet) == 4 * (b*(1+(w << r)) + ((u+c*v) << r))
        verify(packet, dense=False)
        # Two terms, one of them a shifted product.
        shifted = insert(third, double_to(ONE, len(third) // v))
        right = double_to(multiply(second, shifted), (2 << r)*c*u*(1+2*v))
        packet = insert(right, left)
        assert len(packet) == 4 * (b*(1+(w << r)) + (c*u*(1+2*v) << r))
        verify(packet, dense=False)


def triangular(packet):
    """Test prefix preservation in both directions at every coefficient."""
    k = width(packet)
    assert k >= 2 and k & (k-1) == 0
    for a in packet:
        for c, d in product((0, 1), repeat=2):
            graph = [(i >> 1, j >> 1) for i, j, _ in a if i % 2 == c and j % 2 == d]
            assert len(graph) == len({x for x, _ in graph}) == len({y for _, y in graph}) == k//2
            # The first bit of disagreement must be unchanged.
            assert all((x ^ u).bit_length() == (y ^ v).bit_length()
                       for (x, y), (u, v) in combinations(graph, 2))
    return packet


def ordered_rules():
    two = multiply(ONE, ONE)
    three = insert(ONE, ONE)
    five = grow(pair_up(ONE))
    eleven = insert(five, ONE)
    assert len(eleven) == 11
    for packet in (ONE, two, three, copies(three, 32), pair_up(three),
                   five, eleven, insert(ONE, five), insert(three, five),
                   grow(pair_up(three)), grow(multiply(five, pair_up(three))),
                   grow(grow(five)), multiply(eleven, three)):
        verify(triangular(packet), dense=False)
    print("All seven packet rules passed the triangular support tests.")


def check():
    pair_blocks()
    ordered_rules()
    rng = Random(8847)
    one = paired(pair_up(ONE))
    three = paired(pair_up(insert(ONE, ONE)))
    five = grow(one)
    nine = grow(multiply(one, one))
    for obj in (five, nine, grow(five), grow(scramble(three, rng)),
                grow(multiply(scramble(five, rng), one)), grow(grow(five))):
        verify(obj)
    for i in range(12):
        v = grow(multiply(scramble(one, rng), scramble(five, rng)))
        if i < 2:
            verify(v)
        result = grow(multiply(scramble(v, rng), scramble(nine, rng)))
        assert width(result) == 32 and len(result) == 2953
    print("Verified pairing and support through 12 randomized products of length 2953")
    assembly()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    check()
