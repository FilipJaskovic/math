"""Check the odd minimum on the eight paths starting with a triple."""

from itertools import product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

data = run_path(str(Path(__file__).with_name("paths.py")))
model = run_path(str(Path(__file__).with_name("geometry.py")))
R, dot, basis = (model[name] for name in ("R", "dot", "basis"))
offsets = [[7 * (x + y) for x, y in zip(c, model["W"])] for c in model["offsets"]]

# Add four to every entry. The i-th word works up to the last move of path i.
witnesses = """6334454455354553344234454756
7643345345554343423555444456
5244352414455333423455544453
5244352414455333423455544453
7553446426553343534443554544
6454556533154343344454554654
6554355545245354523344466354
6424344544354335332434562424"""


def sphere(v):
    """Enumerate Y of norm 343 in v+14 K_0."""
    minima = [((x + 7) % 14 - 7) ** 2 for x in v]
    budget = 343 - sum(minima)
    if budget < 0:
        return
    opts = []
    for i, (c, r) in enumerate(zip(v, minima), 1):
        possible = []
        for z in range(-18, 19):
            if (z - c) % 14 == 0 and z * z - r <= budget:
                possible.append((z, z * z - r, i if (z - c) // 14 % 2 else 0))
        opts.append(possible)
    y = [0] * 23

    def visit(i, eta, left):
        if i == 23:
            if not eta and not left:
                yield tuple(y)
            return
        for z, cost, change in opts[i]:
            if cost <= left:
                y[i] = z
                yield from visit(i + 1, eta ^ change, left - cost)

    yield from visit(0, 0, budget)


def count(tags, chosen):
    """Use the newest direction with nonzero coefficient, up to sign."""
    total = 0
    for coeff in product(range(7), repeat=len(chosen)):
        if coeff[-1] not in (1, 2, 3):
            continue
        shift = [dot(c, coeff) for c in zip(*chosen)]
        for v in offsets:
            for y in sphere([x + t for x, t in zip(shift, v)]):
                assert dot(y, y) == 343
                total += 1
                assert any(abs(dot(y, z)) != 196 for z in tags)
    return total


def path(batches, digits):
    a = tuple(int(c) - 4 for c in digits)
    assert len(a) == 28 and abs(sum(a)) == 7 and dot(a, a) == 35
    assert all(dot(a, r) % 7 == 0 for r in data["B"])
    tags = []
    chosen = []
    counts = []
    for batch in batches[:-1]:
        for m in batch:
            x = tuple(1 - 2 * (m >> i & 1) for i in range(28))
            assert all(not dot(x, v) for v in data["A"])
            assert dot(a, x) % 7 == 0
            tags.append([dot(r, x) for r in R])
        chosen.append(tags[-len(batch)])
        assert len(basis(chosen)) == len(basis(tags)) == len(chosen)
        if len(tags) + 5 <= 12:
            counts.append(count(tags, chosen))
    return counts


if __name__ == "__main__":
    counts = [
        path(v, w) for v, w in zip(data["paths"](), witnesses.splitlines(), strict=True)
    ]
    assert counts == [
        [0, 108],
        [0, 88],
        [0, 80],
        [0, 96],
        [0, 96],
        [0, 92],
        [0, 88],
        [0, 88, 656, 4528],
    ]
    print(
        "Eight common witnesses of norm 35. None of",
        sum(map(sum, counts)),
        "candidates permits norm 21.",
    )
