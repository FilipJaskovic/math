"""Exhaust binary projection choices, including repeated labels and twists."""

from itertools import combinations_with_replacement

if not __debug__:
    raise SystemExit("Run without -O so the exact checks are enabled.")


def span(basis):
    words = {0}
    for v in basis:
        words |= {w ^ v for w in words}
    return words


def columns(words, n):
    return [sum((w >> i & 1) << j for j, w in enumerate(words)) for i in range(n)]


def cost(words, n):
    """Minimum degree from every character needed to represent a point mass."""
    distance = {0: 0}
    for g in columns(words, n):
        for x, d in tuple(distance.items()):
            distance[x ^ g] = min(distance.get(x ^ g, n + 1), d + 1)
    assert len(distance) == len(words)
    return max(distance.values())


def circuits(code, n):
    relations = [
        v for v in range(1, 1 << n) if all((v & x).bit_count() % 2 == 0 for x in code)
    ]
    blocks = [v for v in relations if not any(w != v and w & ~v == 0 for w in relations)]
    used = 0
    slack = 0
    for v in blocks:
        assert not used & v
        used |= v
        length = v.bit_count()
        slack += length - 3 * (length % 2)
    assert span(blocks) == set(relations) | {0}
    return slack


def check(labels):
    n = len(labels)
    code = span(columns(labels, 3))
    ordinary = True
    strongest = 0
    for mask in range(1 << n):
        t = mask.bit_count()
        allowed = [x for x in code if x & ~mask == 0]
        dim = len(allowed).bit_length() - 1
        assert len(allowed) == 1 << dim
        radius = cost(allowed, n)
        assert radius <= dim
        assert radius <= len({x.bit_count() for x in allowed}) - 1
        if all((mask ^ x).bit_count() <= t for x in code):
            assert 2 * t >= n + dim
        if mask in code:
            ordinary &= t <= 2 * radius
            strongest = max(strongest, 4 * t - 2 * radius - 2 * n)
    if ordinary:
        assert circuits(code, n) == strongest
    return ordinary, ordinary and strongest == 0


def main():
    count = masks = split = tight = 0
    for n in range(1, 8):
        for labels in combinations_with_replacement(range(1, 8), n):
            a, b = check(labels)
            count += 1
            masks += 1 << n
            split += a
            tight += b
    print("Nonzero label multisets in F2^3, lengths 1 to 7:", count)
    print("Twists, circuit decompositions, zero circuit bound:", masks, split, tight)


if __name__ == "__main__":
    main()
