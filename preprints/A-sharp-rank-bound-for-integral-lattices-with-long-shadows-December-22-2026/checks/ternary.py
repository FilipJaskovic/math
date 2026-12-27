"""Small instances of the squarefree product and the ternary projection."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")


def add(x, y):
    return tuple((a + b) % 3 for a, b in zip(x, y))


def scale(a, x):
    return tuple(a * u % 3 for u in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y)) % 3


def sums(labels):
    out = [(0,) * len(labels[0])]
    for g in labels:
        out += [add(x, g) for x in out]
    return out


def top(labels):
    """Square each row and extract the coefficient on all 2t positions."""
    coeff = {0: 1}
    for row in zip(*labels):
        for _ in range(2):
            new = Counter()
            for used, c in coeff.items():
                for j, a in enumerate(row):
                    if a and not used >> j & 1:
                        new[used | 1 << j] += c * a
            coeff = {k: v % 3 for k, v in new.items() if v % 3}
    return coeff.get((1 << len(labels)) - 1, 0)


def check_monomials(labels):
    t = len(labels[0])
    all_bits = (1 << len(labels)) - 1
    # Distinct subset sums detect independence over F₃ since every residue is 0 or ±1.
    bases = []
    for cols in combinations(range(len(labels)), t):
        vectors = [labels[i] for i in cols]
        if len(set(sums(vectors))) == 2**t:
            bases.append(sum(1 << i for i in cols))
    assert bases
    for s in range(all_bits + 1):
        rank = max((s & mask).bit_count() for mask in bases)
        assert s.bit_count() <= 2 * rank
        assert min((s ^ mask).bit_count() for mask in bases) <= t


def check_small(t):
    space = list(product(range(3), repeat=t))
    points = [g for g in space if g < scale(-1, g)]
    # For rank two, allow parallel positions. For rank three use all simple lists.
    choose = combinations_with_replacement if t == 2 else combinations
    good = set()
    for core in choose(points, 2 * t):
        if top(core):
            good.add(core)
            assert set(sums(core)) == set(space)
            check_monomials(core)
    tested = 0
    upper = 11 if t == 2 else len(points)
    for n in range(4 * t - 2, upper + 1):
        for labels in choose(points, n):
            # In dimension at most three it suffices to check points, hyperplanes
            # and zero. The lists are nonzero and the length checks zero.
            if t == 3 and n - max(Counter(labels).values()) < 6:
                continue
            if min(sum(bool(dot(a, g)) for g in labels) for a in points) < 2:
                continue
            assert any(c in good for c in combinations(labels, 2 * t))
            tested += 1
    assert tested and good
    print("Ternary rank", t, "lists meeting the support bounds", tested,
          "nonzero squarefree coefficients", len(good))


def fourier(weights, chi):
    # The basis 1, omega of the ring of Eisenstein integers.
    counts = [0, 0, 0]
    for x, coeff in weights.items():
        counts[-dot(chi, x)] += coeff
    a, b, c = counts
    return a-c, b-c


def check_fibers(labels, t):
    group = list(product(range(3), repeat=t))
    zero = group[0]
    lifts = sums(labels)
    assert len(set(sums(labels[:t]))) == 2**t
    for i in range(len(labels)):
        assert len(set(sums(labels[:i] + labels[i + 1:]))) == 3**t

    # A model of the two moment identities. The b moment has total zero
    # but is nonzero on the zero fiber. Use the unequal lift counts to
    # assign two signed entries to each c fiber, with common total one.
    db = [2 if x[0] == 0 else -1 for x in group]
    assert db[0] and not sum(db)
    alphas = [u for u in group if fourier(dict(zip(group, db)), u) != (0, 0)]
    assert len(alphas) == 2 and zero not in alphas
    multiplicity = Counter(lifts)
    assert len(set(multiplicity.values())) > 1
    dc = [(s, w) for s in group for w in (multiplicity[s], 1-multiplicity[s])]
    assert all(sum(w for y, w in dc if y == s) == 1 for s in group)

    cost, matrices, operators = 0, {}, {}
    for chi in group:
        selected = sum(1 << i for i, g in enumerate(labels) if i < t or not dot(chi, g))
        cost += 2*t + selected.bit_count()
        f = Counter()
        for u, s in enumerate(lifts):
            original = (-1)**u.bit_count()
            selector = (-1)**(u & selected).bit_count()
            f[s] += original * selector
        assert fourier(f, chi) != (0, 0)

        # The operator on b can be computed either with both entries per
        # c fiber or after compression. Take E_b = I and P_b = diag(db).
        mat = [[f[add(x, h)] for h in group] for x in group]
        matrices[chi] = list(zip(*mat))
        rows = [[f[add(x, h)] for h, _ in dc] for x in group]
        op = [[d * sum(u*v*w for u, v, (_, w) in zip(row, col, dc))
               for col in rows] for d, row in zip(db, rows)]
        assert op == [[d * sum(u*v for u, v in zip(row, col))
                       for col in mat] for d, row in zip(db, mat)]
        operators[chi] = op
    assert 3 * cost == (9*t + len(labels) - t) * 3**t

    trials = 0
    for chi in group:
        for alpha in alphas:
            psi = add(chi, alpha)
            trace = sum(sum(u*v for u, v in zip(row, col)) for row, col in
                        zip(operators[chi], zip(*operators[psi])))
            square = sum(sum(u*d*v for u, d, v in zip(row, db, col))**2
                         for row in matrices[chi] for col in matrices[psi])
            assert trace == square and trace > 0
            trials += 1
    return len(group) * len(lifts), trials


def main():
    for c in range(-5, 6, 2):
        for s in (-1, 1):
            if abs(c - s) > 4 or abs(c) == 3 and c != 3 * s:
                continue
            assert (c*c - 1) * (5*s - c) == (16*s if abs(c) == 3 else 0)
    check_small(2)
    check_small(3)
    # Parallel and nonparallel columns, with orientations varied.
    a = [(1, 0), (0, 1), (1, 1), (1, 2)]
    b = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1),
         (1, 2, 1), (2, 1, 1)]
    n, trials = check_fibers(a * 2 + a[:1], 2)
    m, more = check_fibers(b + [scale(-1, g) for g in b], 3)
    print("Cubic selector,", n + m, "character-weighted bit lifts and", trials + more,
          "positive traces")


if __name__ == "__main__":
    main()
