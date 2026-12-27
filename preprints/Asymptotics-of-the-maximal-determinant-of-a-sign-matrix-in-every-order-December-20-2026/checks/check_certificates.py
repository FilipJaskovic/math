"""Decode the two certificates printed in the paper. Check the full order-1792 core."""

import re
from itertools import product
from pathlib import Path

from check_additive import verify_hadamard
from check_seeds import check, determinant, fixed_seed


def read_sums():
    source = Path(__file__).resolve().parents[1] / "build" / "sections" / "seeds.tex"
    proof = source.read_text(encoding="utf-8").split(r"\label{prop:shortsums}")[1]
    words = re.findall(r"\\mathtt\{([0-9a-f]+)\}", proof.split(r"\end{proof}")[0])
    check(list(map(len, words)) == [4]*3+[7]*36, "certificate word counts")
    data = [int(x, 16) for x in words]
    w4 = fixed_seed(2)[0]
    small = [[[w4[i][j]*(1-2*((u >> (4*i+j)) & 1)) for j in range(4)]
              for i in range(4)] for u in data[:3]]
    large = []
    for k in range(3, len(data), 4):
        u = data[k:k+4]
        large.append([[1-2*((u[i % 4] >> (7*(j % 4)+(i//4-j//4) % 7)) & 1)
                       for j in range(28)] for i in range(28)])
    for d, terms in ((2, small), (3, large)):
        w = fixed_seed(d)[0]
        for a in terms:
            verify_hadamard(a)
        check([[sum(a[i][j] for a in terms) for j in range(len(w))]
               for i in range(len(w))] == w, "sum of short certificate")
    return small, large


def chart(q):
    """Use polynomial arithmetic over F2, independently of any logarithm tables."""
    modulus = {2: 3, 4: 7, 8: 11}[q]

    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x >= q:
                x ^= modulus
            y >>= 1
        return z

    directions = []
    for x, y in product(range(q), repeat=2):
        if x == 0:
            directions.append(q if y else None)
        else:
            slopes = [a for a in range(q) if mul(a, x) == y]
            check(len(slopes) == 1, "unique slope")
            directions.append(slopes[0])
    check(all(directions.count(i) == q-1 for i in range(q+1)), "direction sizes")
    return directions


def lift(d, terms, q):
    w, frame, target = fixed_seed(d)
    m, n = len(w), len(w)*q*q
    opposite = [[-x for x in row] for row in terms[0]]
    padded = terms + [terms[0], opposite]*((q+1-len(terms))//2)
    directions = chart(q)

    # Each packed row has one bit per negative sign. Include the border in
    # the row inner products but check its nullspace property separately.
    def pack(row):
        return sum(1 << i for i, x in enumerate(row) if x < 0)

    def core(pieces, diagonal):
        words = [[pack(row) for row in x] for x in pieces + [diagonal]]
        return [sum(words[k if k is not None else -1][i] << (b*m)
                    for b, k in enumerate(directions[a ^ t] for t in range(q*q)))
                for a in range(q*q) for i in range(m)]

    rows = core(padded, w)
    check(len(rows) == n, "core order")
    border = list(map(pack, zip(*(frame*(q*q)))))
    check(len(border) == d and all((x ^ y).bit_count()*2 == n
          for i, x in enumerate(border) for y in border[:i]), "border frame")
    check(all((r ^ c).bit_count()*2 == n for r in rows for c in border), "WY=0")
    extended = [x | (pack(frame[i % m]) << n) for i, x in enumerate(rows)]
    for i, x in enumerate(extended):
        for j, y in enumerate(extended[:i]):
            kernel = (2*((i % m)//2 == (j % m)//2) if d == 2
                      else 4*((i % m)//4 == (j % m)//4)-1)
            check(n+d-2*(x ^ y).bit_count() == kernel, "lifted Gram off diagonal")
    if n <= 64:
        matrix = [[0]*d+[1-2*((r >> j) & 1) for j in range(n)] for r in border]
        matrix += [frame[i % m]+[1-2*((r >> j) & 1) for j in range(n)] for i, r in enumerate(rows)]
        for corner in (0, 1, -1):
            for i, j in product(range(d), repeat=2):
                matrix[i][j] = corner
            check(determinant(matrix)**2 == n**(n+d)*target, "corner determinant")

    r = len(terms)
    split = []
    for i in range(r):
        block = [terms[i] if j == i else terms[0] if (j-i) % r <= r//2 else opposite
                 for j in range(r)]
        pair = [terms[0], opposite] if i <= r//2 else [opposite, terms[0]]
        block += pair*((q+1-r)//2)
        v = core(block, terms[i])
        for k, x in enumerate(v):
            check(all((x ^ y).bit_count()*2 == n for y in v[:k]), "split summand")
        split.append(v)

    # Count disagreements with the target independently in all n columns.
    # Bit j of every counter is stored in the packed word planes[j].
    expected = [(1 << n)-1 if (r//2 >> j) & 1 else 0 for j in range(r.bit_length())]
    for t, x in enumerate(rows):
        planes = [0]*len(expected)
        for v in split:
            carry = v[t] ^ x
            for j, old in enumerate(planes):
                planes[j], carry = old ^ carry, old & carry
        check(planes == expected, "split sum")
    print(f"  {r} Hadamard summands, q={q}, full bordered Gram at order {n+d}")


def main():
    small, large = read_sums()
    for q in (2, 4, 8):
        lift(2, small, q)
    lift(3, large, 8)
    print("Short certificates and exact affine lifts passed")


if __name__ == "__main__":
    main()
