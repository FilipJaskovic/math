"""Exhaustive test for a 16 by 16 solution of the two-frame lemma."""

from collections import defaultdict
from itertools import combinations, product

import transfer

K = tuple(map(tuple, transfer.seed()[0]))
N = len(K)
I = range(N)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def skew_matrices():
    """Switch row zero to + off the diagonal. Sort tied unused indices."""
    rows = [(0,) + (1,) * (N - 1)]

    def extend(groups):
        i = len(rows)
        if i == N:
            yield tuple(rows)
            return
        sizes = (groups[0] - 1,) + groups[1:]
        left = tuple(-r[i] for r in rows) + (0,)
        need = (N - 2) // 2 - left.count(1)  # Orthogonality to row zero
        for plus in product(*(range(g + 1) for g in sizes)):
            if sum(plus) != need:
                continue
            row = left + sum(((1,) * p + (-1,) * (g - p)
                              for g, p in zip(sizes, plus)), ())
            if any(dot(r, row) for r in rows[1:]):
                continue
            rows.append(row)
            yield from extend(tuple(t for g, p in zip(sizes, plus)
                                    for t in (p, g - p) if t))
            rows.pop()

    yield from extend((N - 1,))


def transform(m, action):
    p, s = action
    return tuple(tuple(s[i] * s[j] * m[p[i]][p[j]] for j in I) for i in I)


def maps(m):
    """Signed permutations taking K to m. Normalize the first sign to +."""
    def extend(p, s):
        i = len(p)
        if i == N:
            yield p, s
            return
        for j in I:
            if j in p:
                continue
            t = m[0][i] * K[p[0]][j] if i else 1
            if all(m[h][i] == s[h] * t * K[p[h]][j] for h in range(1, i)):
                yield from extend(p + (j,), s + (t,))
    yield from extend((), ())


def neg(a):
    return tuple(-x for x in a)


def canonical(m):
    """Identify a matrix with its negative."""
    return m if next(x for x in m[0] if x) > 0 else tuple(map(neg, m))


def check_skew():
    cases = 0
    for m in skew_matrices():
        cases += 1
        assert any(next(maps(a), None) is not None for a in (m, tuple(map(neg, m))))
    assert cases == 38
    print(f"All {cases} normalized skew matrices reduce to K up to sign.")
    group = tuple(maps(K))
    assert all(transform(K, g) == K for g in group)
    return group


def weighing(stabilizer):
    """Symmetric S with zero diagonal, S^2 = 4I and SK = KS."""
    choices = {}
    seen = set()
    for i in I:
        choices[i] = []
        for support in combinations((j for j in I if j != i), 4):
            for positive in combinations(support, 2):
                # (SK)_ii = 0 forces two agreements with K on this support.
                row = [0] * N
                for j in support:
                    row[j] = K[i][j] if j in positive else -K[i][j]
                row = tuple(row)
                if i == 0:
                    if row in seen:
                        continue
                    for p, s in stabilizer:
                        image = tuple(row[p[j]] * s[j] for j in I)
                        seen.update((image, neg(image)))
                sk = tuple(sum(row[h] * K[h][j] for h in support) for j in I)
                choices[i].append((row, sk, support))

    rows = [None] * N

    def extend(options):
        if not options:
            yield tuple(rows)
            return
        i = min(options, key=lambda a: len(options[a]))
        for row, sk, _ in options[i]:
            rest = {}
            for j, values in options.items():
                if i == j:
                    continue
                new = []
                for r, t, (a, b, c, d) in values:
                    if row[j] != r[i] or sk[j] != -t[i]:
                        continue
                    if row[a]*r[a] + row[b]*r[b] + row[c]*r[c] + row[d]*r[d]:
                        continue
                    if sk[a]*r[a] + sk[b]*r[b] + sk[c]*r[c] + sk[d]*r[d] == 4*K[i][j]:
                        new.append((r, t, (a, b, c, d)))
                if not new:
                    break
                rest[j] = new
            else:
                rows[i] = row
                yield from extend(rest)

    yield from extend(choices)


def reduced(group):
    subgroup = [g for g in group if g[0][0] == 0]
    seen, reps = set(), []
    for z in weighing(subgroup):
        if canonical(z) in seen:
            continue
        reps.append(z)
        seen.update(canonical(transform(z, g)) for g in group)
    assert len(seen) == 5292 and len(reps) == 31
    print(f"{len(seen)} weighing matrices up to sign in {len(reps)} classes.")
    return reps


def columns(z):
    """First nonzero entry positive. Both signs of the second column follow."""
    masks = tuple(sum(1 << i for i in I if row[i]) for row in z)
    for indices in combinations(I, 8):
        mask = sum(1 << i for i in indices)
        # Every component of Za must be even.
        if any((m & mask).bit_count() % 2 for m in masks):
            continue
        for signs in product((1, -1), repeat=7):
            a = [0] * N
            for i, t in zip(indices, (1,) + signs):
                a[i] = t
            za = tuple(dot(row, a) for row in z)
            if all(abs(za[i]) == 2 * abs(a[i]) for i in I) and not dot(za, a):
                yield mask, tuple(a), za


def colors(z):
    rows = list(columns(z))
    vectors = [a for _, a, _ in rows]
    by_support = defaultdict(list)
    for i, (mask, _, _) in enumerate(rows):
        by_support[mask].append(i)
    candidates = []
    for i, (mask, a, _) in enumerate(rows):
        ka = tuple(dot(r, a) for r in K)
        for j in by_support[((1 << N) - 1) ^ mask]:
            if dot(ka, vectors[j]) == 0:
                candidates.append((i, j, 1))
    # A vertex (i,j,s) represents the pair (vectors[i], s * vectors[j]).
    candidates += [(i, j, -1) for i, j, _ in candidates]
    if not candidates:
        return 0
    # Compute the four vector pairings once. Index the table by left argument.
    table = []
    for _, a, za in rows:
        ak = tuple(-dot(r, a) for r in K)
        akz = tuple(-dot(r, za) for r in K)
        table.append([(dot(a, b), dot(ak, b), dot(za, b), dot(akz, b)) for b in vectors])

    def compatible(left, right):
        i, j, s = left
        p, q, t = right
        vals = table[i][p]
        if vals[0] or abs(vals[1]) != 8:
            return False
        for r, sign in enumerate((1, 1, -1, -1)):
            scale = sign * s * t
            if vals[r] != scale * table[j][q][r]:
                return False
            if table[i][q][r] != scale * table[j][p][r]:
                return False
        return True

    classes = []
    for pair in candidates:
        for group in classes:
            if not any(compatible(pair, old) for old in group):
                group.append(pair)
                break
        else:
            classes.append([pair])
    return len(classes)


def check():
    group = check_skew()
    counts = [colors(z) for z in reduced(group)]
    print(f"{len(counts)} cases. At most {max(counts)} colours.")
    assert max(counts) <= 13 < N


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    check()
