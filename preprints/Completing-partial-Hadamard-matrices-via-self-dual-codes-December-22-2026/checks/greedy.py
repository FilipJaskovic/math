"""Follow every greedy choice, computing each new code over F_7 directly."""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

norms = run_path(str(Path(__file__).with_name("deficits.py")))
data = norms["data"]
base = data["base"]
B, A, dot, basis = (data[key] for key in ("B", "A", "dot", "basis"))
perp = base["perpendicular"]
R = base["R"]


def sign(m):
    return tuple(1 - 2 * (m >> i & 1) for i in range(28))


def next_code(code, mask):
    """Adjoin the specified row to its perpendicular space in the current code."""
    x = sign(mask)
    f = [dot(x, c) % 7 for c in code]
    i = next(i for i, t in enumerate(f) if t)
    inv = pow(f[i], -1, 7)
    out = [x]
    for j, c in enumerate(code):
        if j != i:
            out.append([(a - f[j] * inv * b) % 7 for a, b in zip(c, code[i])])
    assert len(basis(out)) == 14 and len(basis(code + out)) == 15
    assert all(dot(y, z) % 7 == 0 for y in out for z in out)
    return out


def best(code, candidates):
    groups = defaultdict(list)
    for m in candidates:
        x = sign(m)
        f = base["projective"](tuple(dot(x, r) % 7 for r in code))
        groups[f].append(m)
    largest = max(map(len, groups.values()))
    return [v for v in groups.values() if len(v) == largest]


def witnesses():
    for line in Path(__file__).with_name("greedy.dat").read_text().splitlines():
        a = tuple(int(c) - 4 for c in line)
        assert len(a) == 28 and abs(sum(a)) == 7 and dot(a, a) == 35
        assert all(dot(a, r) % 7 == 0 for r in B)
        yield a


def visit(code, candidates, history, words, hist, terminal, tests):
    if not candidates:
        hist[tuple(map(len, history))] += 1
        match = 0x72971f0 in history[0] and 0x351275e in history[-1]
        if match:
            assert [sorted(step) for step in history] == [
                [0x72971f0, 0x7ff1600, 0xe46b4d4],
                [0x0f25bd4, 0x658fa26, 0xf32991a],
                [0x351275e, 0xbacc256, 0xd646f82],
            ]
        terminal.add(frozenset(m for batch in history for m in batch))
        return int(match)
    hits = 0
    for extra in best(code, candidates):
        assert all(perp(m, n) for m, n in combinations(extra, 2))
        steps = history + [extra]
        masks = [m for batch in steps for m in batch]
        rows = [sign(m) for m in masks]
        nxt = next_code(code, extra[0])
        assert len(basis(B + nxt)) == 14 + len(steps)
        assert len(basis(data["extension"](A + rows) + nxt)) == 14
        assert all(dot(x, r) % 7 == 0 for x in rows + A for r in nxt)
        smaller = [m for m in candidates if all(perp(m, n) for n in extra)]
        # Keep a common norm-35 witness up to each leaf.
        common = [a for a in words if all(dot(a, r) % 7 == 0 for r in nxt)]
        assert common
        t = 5 + len(masks)
        if t == 11:
            assert tuple(map(len, steps)) == (3, 3)
            tags = [[dot(r, x) for r in R] for x in rows]
            chosen = [tags[0], tags[3]]
            assert len(basis(chosen)) == len(basis(tags)) == 2
            tests.append(norms["count"](tags, chosen))
        elif t == 12:
            assert smaller
        else:
            assert t == 8 or t >= 13
        hits += visit(nxt, smaller, steps, common, hist, terminal, tests)
    return hits


if __name__ == "__main__":
    candidates = [base["bits"](x) for x in base["candidates"]()]
    assert len(set(candidates)) == len(candidates) == 133051
    hist = Counter()
    terminal = set()
    tests = []
    assert visit(B, candidates, [], list(witnesses()), hist, terminal, tests) == 1
    assert hist == {
        (3, 5): 1,
        (3, 4, 1): 1,
        (3, 4, 1, 1): 2,
        (3, 4, 2): 10,
        (3, 4, 2, 2): 1,
        (3, 4, 4): 10,
        (3, 3, 3): 15,
        (3, 3, 3, 2): 1,
        (3, 3, 3, 6): 1,
        (3, 3, 5): 17,
    }
    assert len(terminal) == 57 and len(tests) == 21 and sum(tests) == 1800
    sizes = Counter()
    for profile, n in hist.items():
        sizes[5 + sum(profile)] += n
    assert sizes == {13: 2, 14: 27, 16: 29, 20: 1}
    print(
        sum(hist.values()),
        "paths,",
        len(terminal),
        "terminal sets, counts",
        sorted(sizes.items()),
    )
    print("All 21 eleven-row stages exclude norm 21 in a further 1800 candidate tests")
    old = set(map(base["bits"], A))
    leaves = [tuple(sorted(old | masks)) for masks in terminal]
    run_path(str(Path(__file__).with_name("terminal.py")))["uniform"](leaves)
