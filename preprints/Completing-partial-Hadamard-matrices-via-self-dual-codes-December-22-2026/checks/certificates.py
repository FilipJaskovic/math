"""Check agreement of the TeX certificates, input data and computed rows."""

from itertools import combinations
from pathlib import Path
import re
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O.")

here = Path(__file__).resolve().parent


def script(name):
    return run_path(str(here / (name + ".py")))


def section(name):
    return (here.parent / "build" / "sections" / (name + ".tex")).read_text(encoding="utf-8")


def recovery():
    # Finish the recovery before computing any reference Hadamard rows.
    blind = script("five_rows")
    recovered = blind["recover"]()
    verify = script("verify")
    rows = re.findall(r"(?m)^\s*((?:[0-5]{4} ){6}[0-5]{4})", section("paley"))
    printed = [x.replace(" ", "") for x in rows]
    assert len(printed) == 23 and printed == verify["TABLE"].splitlines()
    R = [tuple(int(d) - 2 for d in x) for x in printed]
    reduced, pivots = script("search28")["rref"](R)
    assert pivots == list(range(14)) and reduced == blind["B"]
    gains = script("gains")
    H = verify["paley"]()
    masks = list(map(gains["bits"], H))
    assert set(recovered[0]) == set(masks[:5])
    assert set(recovered[-1]) == set(masks)
    print("Printed 23 by 28 block, systematic generator and recovered endpoint agree.")


def tables():
    paths = script("paths")
    dot, R = paths["dot"], paths["base"]["R"]
    sign = script("search28")["sign"]
    local = [int(x, 16) for x in re.findall(r"\b[0-9a-f]{7}\b", section("local"))]
    assert len(local) == 12
    for rank, batch in enumerate((local[:3], local[3:]), 1):
        extra = list(map(sign, batch))
        assert all(not dot(x, y) for x, y in combinations(paths["A"] + extra, 2))
        assert len(paths["basis"]([[dot(row, x) for row in R] for x in extra])) == rank

    table = section("paths")
    printed = re.findall(r"\\texttt\{([0-9a-f ]+)\}\s*&\s*\$([0-9,]+)\$", table)
    assert len(printed) == 8
    for (steps, counts), batches in zip(printed, paths["paths"](), strict=True):
        assert [int(v, 16) for v in steps.split()] == [batch[0] for batch in batches]
        expected = [5]
        for batch in batches:
            expected.append(expected[-1] + len(batch))
        assert expected == list(map(int, counts.split(",")))
    assert ",".join(map(str, paths["witness"])) in table.replace(" ", "").replace("\n", "")

    # Invert the manuscript's construction of each norm-35 witness.
    chars = script("geometry")
    words = [paths["witness"]]
    words += [tuple(int(v) - 4 for v in row) for row in script("deficits")["witnesses"].split()]
    words += list(script("greedy")["witnesses"]())
    assert len(words) == 58
    for a in words:
        image = [dot(row, a) for row in paths["A"] + R]
        assert all(not (x % 7) for x in image)
        assert abs(image[0]) == 7 and image[1:5] == [7] * 4
        w = [x // 7 for x in image[5:]]
        assert dot(w, w) == 15
        delta = [x - y for x, y in zip(w, chars["W"])]
        [offset] = [z for z in chars["offsets"] if all(
            (v - c) % 2 == 0 for v, c in zip(delta, z)
        )]
        syndrome = 0
        for i, (v, c) in enumerate(zip(delta, offset), 1):
            if (v - c) // 2 % 2:
                syndrome ^= i
        assert syndrome == 0
        assert [dot(col, image) // 28 for col in zip(*(paths["A"] + R))] == list(a)
    print("Both rank witnesses, 33 printed steps and 58 shortest-lift certificates agree.")


def gram_determinant(rows):
    # Fraction-free elimination. Positive definiteness gives nonzero leading pivots.
    A = [[sum(x*y for x, y in zip(u, v)) for v in rows] for u in rows]
    prev = 1
    for k in range(len(rows) - 1):
        now = A[k][k]
        assert now > 0
        for i in range(k + 1, len(rows)):
            for j in range(k + 1, len(rows)):
                value, rem = divmod(A[i][j]*now - A[i][k]*A[k][j], prev)
                assert rem == 0
                A[i][j] = value
        prev = now
    return A[-1][-1]


def designs():
    data = section("designs")
    O = script("outer")
    assert tuple(re.findall(r"\\texttt\{(\d+)\}", data)) == O["WORDS"]
    rows = re.findall(r"(?:Q_p|b_[123])&([0{}+-]+)&\(([^)]+)\)&([0{}+-]+)&\(([^)]+)\)", data)
    assert len(rows) == 4
    block = script("block")
    cuts = section("slices").replace(" ", "")
    for h, q in enumerate((19, 27)):
        p = (q+1)//4
        X, Y = O["designs"]("0", p)
        for i, row in enumerate(rows):
            seq = tuple({"0": 0, "+": 1, "-": -1}[c] for c in row[2*h] if c in "0+-")
            assert seq == tuple(Y[0][i*p:(i+1)*p])
            shifts = tuple(sum(a*b for a, b in zip(seq, seq[k:]+seq[:k]))
                           for k in range(1, p//2+1))
            assert shifts == tuple(map(int, row[2*h+1].split(",")))
        C = block["outside"][q]
        assert str(q)+"&"+",".join(map(str, C)) in cuts
        T = [i for i in range(q) if i not in C]
        G = block["ranks"]["seed_core"](q)
        assert gram_determinant([[1]*len(T)] + [[G[i][j] for j in T] for i in C]) > 0
    print("Both design tables, five words and the complementary Gram determinants agree.")


if __name__ == "__main__":
    recovery()
    tables()
    designs()
