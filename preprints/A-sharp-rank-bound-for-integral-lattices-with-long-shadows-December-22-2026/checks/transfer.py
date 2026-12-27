"""Finite checks for the quaternion gluing and the sign transfer."""

from itertools import product
from math import gcd

if not __debug__:
    raise SystemExit("Run without -O so that all assertions are checked.")


def quaternion(m):
    # Independent exhaustive residue solver for the small test moduli.
    a, b, c = next(
        (a, b, c)
        for a, b, c in product(range(m), repeat=3)
        if (2 + a * a + b * b + c * c) % m == 0 and gcd(m, gcd(a, gcd(b, c))) == 1
    )
    return ((1, -a, -b, -c), (a, 1, -c, b), (b, c, 1, -a), (c, -b, a, 1))


def dot(v, w):
    return sum(a * b for a, b in zip(v, w))


def tensor(m, j):
    p = quaternion(m)
    t = ((1,),)
    for _ in range(j):
        t = tuple(tuple(a * b % m for a in row for b in sub) for row in p for sub in t)
    for i, v in enumerate(t):
        for k, w in enumerate(t):
            assert (dot(v, w) - (-1) ** j * (i == k)) % m == 0
    return t


def check_glue():
    for m in range(2, 65):
        tensor(m, 1)
    cases = 0
    for m, j in [(m, 1) for m in range(2, 11)] + [(2, 2)]:
        t = tensor(m, j)
        for v in product(range(m), repeat=len(t)):
            a = sum(x != 0 for x in v)
            if not a:
                continue
            b = sum(dot(row, v) % m != 0 for row in t)
            assert a * b >= 2**j and (a + b) ** 2 >= 4 * 2**j
            cases += 1
    # In a splitting respecting the coordinate copies, each connected
    # component of the matrix support must stay together. Project a word
    # with a single input coordinate to see this.
    sizes = []
    for m in (2, 3, 4, 5, 6, 9, 15, 24):
        t = tensor(m, 3)
        n = len(t)
        graph = [set() for _ in range(2 * n)]
        for i, row in enumerate(t):
            for j, a in enumerate(row):
                if a:
                    graph[i].add(n + j)
                    graph[n + j].add(i)
        remaining = set(range(2 * n))
        components = []
        while remaining:
            todo = [remaining.pop()]
            size = 0
            while todo:
                size += 1
                for j in graph[todo.pop()]:
                    if j in remaining:
                        remaining.remove(j)
                        todo.append(j)
            components.append(size)
        assert min(components) ** 2 >= 4 * 2**3
        assert len(components) ** 2 * 4 * 2**3 <= (2 * n) ** 2
        sizes.append(min(components))
    print(
        f"Quaternion graphs: {cases} nonzero words, eight tensor cubes, smallest blocks {sizes}"
    )


def ternary(rows, expected):
    code = {(0,) * 12}
    for v in rows:
        code = {
            tuple((a + t * b) % 3 for a, b in zip(w, v)) for w in code for t in range(3)
        }
    assert len(code) == 3**6 and (1,) * 12 in code
    assert all(dot(x, y) % 3 == 0 for x in code for y in rows)
    # Minimum lift at each coordinate is 0 or +/-1. Changing parity costs
    # three at a nonzero coordinate and nine at zero.
    weights = [sum(x != 0 for x in v) for v in code]
    mu = min(w if w % 2 else w + (3 if w else 9) for w in weights)
    lines = [
        v
        for v in product((-1, 1), repeat=12)
        if v[0] == 1 and sum(v) == 0 and tuple(x % 3 for x in v) in code
    ]
    assert all(dot(v, w) == 0 for i, v in enumerate(lines) for w in lines[:i])
    d, r = (9 - mu) // 6, 11 - len(lines)
    assert (mu, d, r) == expected
    assert 8 * d <= r <= 23 * d


def square_modulus(q):
    # m=q^2, E=<1>+(q R^n intersect 1^perp). Its words are constant
    # modulo q and have sum 0 modulo m. Size q*q^(n-1)=m^(n/2).
    # All sign words are constant. Optimize odd lifts by DP on the sum
    # modulo 2m. Representatives in [-m,m] suffice for each coordinate.
    m = q * q
    n = 4 * m
    assert q**n == m ** (n // 2)
    costs = []
    for a in range(q):
        dp = {0: 0}
        for _ in range(n):
            new = {}
            for s, w in dp.items():
                for x in range(a - m, m + 1, q):
                    t = (s + x) % (2 * m)
                    new[t] = min(new.get(t, n * m * m + 1), w + x * x)
            dp = new
        costs.append(dp[m])
    mu = min(costs)
    assert mu == q**3
    d, r = (m * m - mu) // (2 * m), n - 1
    assert 8 * d == n - 1 - (4 * mu // m - 1) and 8 * d <= r <= 23 * d
    return (m, d, r)


def check_signs():
    squares = {i * i % 11 for i in range(1, 11)}
    paley = [(1,) * 12] + [
        (1,) + tuple(1 if (i - j) % 11 in squares else -1 for j in range(11))
        for i in range(11)
    ]
    ternary(paley, (9, 0, 0))
    triples = [tuple(int(i // 3 == j) for i in range(12)) for j in range(4)]
    triples += [
        tuple(a * b for a in row for b in (1, -1, 0))
        for row in ((1, 0, 1, 1), (0, 1, -1, 1))
    ]
    ternary(triples, (3, 1, 8))
    print(
        "Sign transfer: two ternary codes and nonfree examples (m,d,r)",
        [square_modulus(q) for q in (3, 5, 7)],
    )


if __name__ == "__main__":
    check_glue()
    check_signs()
