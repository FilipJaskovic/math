"""Rebuild the 7+8+8 frame from a separate Golay model and interchange
a four with an external part twice, using actual norm-three parts throughout.
"""

from collections import defaultdict
from itertools import combinations, permutations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

colors = run_path(str(Path(__file__).with_name("colors.py")))
frame = run_path(str(Path(__file__).with_name("frames.py")))
model = colors["model"]
parity = frame["dot"]
syndrome = frame["syndrome"]
PARAMETER = {frame["mask"](h): h for h in range(32)}
assert len(PARAMETER) == 32


def add(*rows):
    return tuple(map(sum, zip(*rows)))


def scale(n, v):
    return tuple(n * a for a in v)


def half(v):
    assert not any(a % 2 for a in v)
    return tuple(a // 2 for a in v)


def subtract(x, *rows):
    return add(x, scale(-1, add(*rows)))


def original_axes():
    """Use the two pairs of points over each projected sign."""
    families, code, pairs = colors["sections"]()
    labels = [
        p
        for p in permutations(range(1, 8))
        if all(not syndrome(z for i, z in enumerate(p) if w >> i & 1) for w in code)
    ]
    assert len(labels) == 168
    axes = {}
    for i, z in enumerate(labels[0]):
        axes[z] = (0,) + tuple(
            2 * a * (j in pairs[i]) for j, a in enumerate(colors["base"])
        )
    for family, offset in zip(families, (8, 16)):
        (center,) = [p for j, d, _, _, p in family if j == 4 and d == 0]
        axes[offset] = half(center)
        for i, z in enumerate(labels[0]):
            differences = [
                subtract(p, axes[z], axes[offset])
                for j, d, _, bit, p in family
                if (j, d, bit) == (2, 1, 1 << i)
            ]
            x, y = differences
            assert x == scale(-1, y)
            axes[offset + z] = x
    for i, x in axes.items():
        for j, y in axes.items():
            assert model["dot"](x, y) == (i == j)
    assert add(*(scale(w, axes[i]) for i, w in enumerate(frame["W"], 1))) == model["W"]
    return [axes[i] for i in range(1, 24)]


def coordinates(p, axes):
    # Use four times the Euclidean coordinates in the new basis.
    result = []
    for x in axes:
        t = sum(a * b for a, b in zip(p, x)) + p[0] * x[0]
        assert t % 4 == 0
        result.append(t // 2)
    return tuple(result)


def describe(p):
    assert not any(x % 2 for x in p)
    H = PARAMETER[tuple(i for i, x in enumerate(p, 1) if x % 4)]
    S = syndrome(i for i, x in enumerate(p, 1) if (x // 4) % 2)
    return H, S


def points():
    axes = original_axes()
    by_mask = {}
    parts = set()
    shell = set()
    for p in model["vectors"](model["golay"]()[0], False):
        y = coordinates(p, axes)
        H, S = describe(y)
        assert S == by_mask.setdefault(H, S)
        if any(p):
            shell.add(y)
            if model["dot"](p, model["W"]) == 3:
                parts.add(y)
    assert len(parts) == 275 and len(shell) == 4600
    assert set(by_mask) == set(range(32)) - {24}
    F = [by_mask[h] ^ frame["canonical"](h) for h in (1, 2, 4, 8, 16)]
    for H in range(32):
        diff = syndrome(x for j, x in enumerate(F) if H >> j & 1)
        assert not parity(H ^ 24, diff)
        assert all(parity(H, col) == (diff >> i & 1) for i, col in enumerate(F))
        if H in by_mask:
            assert diff ^ frame["canonical"](H) == by_mask[H]
    return parts


def product(x, y):
    value = sum(a * b for a, b in zip(x, y))
    assert value % 16 == 0
    return value // 16


def projection(x, basis):
    values = [sum(a * b for a, b in zip(x, u)) for u in basis]
    numerator = add(*(scale(c, u) for c, u in zip(values, basis)))
    return half(half(half(half(numerator))))


def lines(v, parts):
    triples = [p for p in combinations(v, 3) if add(*p) in parts]
    assert len(triples) == 7
    assert {frozenset(s) for p in triples for s in combinations(p, 2)} == {
        frozenset(s) for s in combinations(v, 2)
    }
    return triples


def verify_axes(v, A, B):
    basis = [*v, *A.values(), *B.values()]
    assert len(basis) == 23
    assert all(
        sum(a * b for a, b in zip(x, y)) == 16 * (i == j)
        for i, x in enumerate(basis)
        for j, y in enumerate(basis)
    )
    assert add(*v, scale(2, A[None]), scale(2, B[None])) == scale(4, frame["W"])


def interchange(v, A, B, line, parts):
    """From (a,b,w) to (c,b,a+e), recovering both families afresh."""
    c = add(*(x for x in v if x not in line))
    b = scale(2, B[None])
    small = add(scale(2, A[None]), *line)
    U = (*line, A[None], *(A[x] for x in line))
    output = []
    new_axes = None
    mixed = []
    for external in (c, b):
        groups = defaultdict(list)
        for p in parts:
            if product(p, small) == 1 and product(p, external) == 2:
                groups[projection(p, U)].append(p)
        assert len(groups) == 7 and set(line) <= groups.keys()
        if new_axes is None:
            new_axes = tuple(groups)
        assert set(new_axes) == groups.keys()
        E = {None: half(external)}
        for r in new_axes:
            p, q = sorted(groups[r])
            assert add(p, q) == add(external, scale(2, r))
            E[r] = subtract(p, r, E[None])
            if r not in line:
                assert all(abs(product(scale(2, r), x)) == 1 for x in U[3:])
            if external == b:
                if r in line:
                    assert E[r] in (B[r], scale(-1, B[r]))
                else:
                    # Check the full four-pair relation, not only
                    # the projection onto the current seven positions.
                    for z in (p, q):
                        assert product(z, B[None]) == 1
                        assert all(
                            abs(product(scale(2, z), x)) == 1 for x in A.values()
                        )
                        mixed.append(z)
                    assert projection(E[r], [A[x] for x in v if x not in line]) == E[r]
        output.append(E)
    assert len(mixed) == 8
    verify_axes(new_axes, *output)
    return new_axes, *output, mixed


def main():
    parts = points()
    e = [tuple(4 * (i == j) for j in range(23)) for i in range(23)]
    v = e[:7]
    A = dict(zip((None, *v), e[7:15]))
    B = dict(zip((None, *v), e[15:23]))
    verify_axes(v, A, B)
    count = 0
    masks = set()
    for X, Y, t in ((A, B, 8), (B, A, 16)):
        for line in lines(v, parts):
            plane = {v.index(x) + 1 for x in line}
            (h,) = [p for p in range(1, 8) if all(not parity(p, g) for g in plane)]
            u, C, D, first = interchange(v, X, Y, line, parts)
            assert {describe(p)[0] for p in first} == {t}
            masks.add(t)
            for next_line in lines(u, parts):
                *_, second = interchange(u, D, C, next_line, parts)
                for p in second:
                    H, _ = describe(p)
                    assert H & 7 == h
                    assert projection(p, v) == C[None]
                    masks.add(H)
                count += 1
    assert count == 98 and len(frame["span"](masks)) == 32
    print(
        "Golay frame, norm-three parts",
        len(parts),
        "double interchanges",
        count,
        "mask span",
        len(frame["span"](masks)),
    )


if __name__ == "__main__":
    main()
