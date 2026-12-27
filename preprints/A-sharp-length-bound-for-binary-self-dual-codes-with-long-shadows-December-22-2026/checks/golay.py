#!/usr/bin/env python3
"""Check the Hamming quotient, all its isometries, and the Golay extension."""

from collections import Counter
from itertools import permutations
from math import comb


def dot(x, y):
    return (x & y).bit_count() % 2


def span(rows):
    words = [0]
    for v in rows:
        words += [x ^ v for x in words]
    assert len(set(words)) == len(words)
    return words


def frames(space):
    """Enumerate ordered hyperbolic bases of a split binary quadratic space."""
    if len(space) == 1:
        yield ()
        return
    singular = [x for x in space if x and x.bit_count() % 4 == 0]
    assert len(singular) == {64: 35, 16: 9, 4: 2}[len(space)]
    for x in singular:
        partners = [y for y in singular if dot(x, y)]
        assert len(partners) == len(space) // 4
        for y in partners:
            perp = [z for z in space if not (dot(x, z) or dot(y, z))]
            for tail in frames(perp):
                yield (x, y) + tail


def move(x, images):
    return sum(1 << images[i] for i in range(len(images)) if (x >> i) & 1)


def check_actions(quadratics, phi, frame, all_frames):
    # The six images determine the action on the even part. The odd
    # all-ones class is fixed by every action.
    source = set()
    for rows in permutations(range(1, 16), 4):
        # The values of the linear map on the 16 points, in binary order.
        images = [0]
        for row in rows:
            images += [x ^ row for x in images]
        if len(set(images)) < 16:
            continue
        perm = tuple(v - 1 for v in images[1:])
        action = tuple(phi[move(q, perm)] for q in quadratics)
        assert action not in source
        source.add(action)
    target = {tuple(move(x, p) for x in frame) for p in permutations(range(7))}
    assert len(source) == 20160 and len(target) == 5040
    assert len(source & target) == 2520
    swap = (1, 0, 2, 3, 4, 5, 6)
    other = {tuple(move(x, swap) for x in f) for f in source}
    assert not source & other and source | other == all_frames
    print("All 40320 quotient isometries covered by GL(4,2) and one target swap.")


def construct():
    even = [x for x in range(128) if x.bit_count() % 2 == 0]
    all_frames = set(frames(even))
    assert len(all_frames) == 40320
    frame = min(all_frames)
    linear = [sum(((v >> i) & 1) << (v - 1) for v in range(1, 16)) for i in range(4)]
    pairs = [(0, 1), (2, 3), (0, 2), (1, 3), (0, 3), (1, 2)]
    quad = [linear[i] & linear[j] for i, j in pairs]
    rows = [32767] + linear + quad
    basis = [v | w << 15 for v, w in zip(rows, (127, 0, 0, 0, 0) + frame)]
    words = span(basis)
    shift = 127 << 15
    phi = {c & 32767: c >> 15 for c in words}
    hamming = {v for v in range(1 << 15) if not any(dot(v, x) for x in linear)}
    assert len(words) == len(phi) == 2048 and set(phi) == hamming
    assert {v for v, w in phi.items() if not w} == set(span(linear))
    assert all(not dot(a, b) for a in words for b in basis)
    assert all(dot(shift, x) == x.bit_count() // 2 % 2 for x in words)

    for x, y in phi.items():
        delta = x.bit_count() - y.bit_count()
        assert delta >= 0 and delta % 4 == 0
    triples = [w for v, w in phi.items() if v.bit_count() == 3]
    assert sorted(triples) == [v for v in range(128) if v.bit_count() == 3]
    for x in range(1, 128):
        j = x.bit_count()
        assert sum(dot(x, y) for y in triples) == j * comb(7 - j, 2) + comb(j, 3) >= 15
    assert Counter(c.bit_count() for c in words) == {
        0: 1,
        6: 77,
        8: 330,
        10: 616,
        12: 616,
        14: 330,
        16: 77,
        22: 1,
    }
    assert Counter((c ^ shift).bit_count() for c in words) == {
        7: 352,
        11: 1344,
        15: 352,
    }
    print(
        "2048 graph words, 2048 shadow words and all 127 nonzero functionals checked."
    )
    coset_weights(basis, shift)
    check_actions(quad, phi, frame, all_frames)
    return words, shift


def coset_weights(basis, shift):
    """Breadth-first search in the quotient by the self-dual code."""
    def syndrome(v):
        return sum(dot(v, b) << i for i, b in enumerate(basis))

    columns = [syndrome(1 << i) for i in range(22)]
    distance = {0: 0}
    queue = [0]
    for v in queue:
        for column in columns:
            neighbor = v ^ column
            if neighbor not in distance:
                queue.append(neighbor)
                distance[neighbor] = distance[v] + 1
    assert len(distance) == 2048
    assert max(distance.values()) == 7
    assert {v for v, d in distance.items() if d == 7} == {syndrome(shift)}
    print("Coset minimum weights", sorted(Counter(distance.values()).items()))


def extension(words, shift):
    subcode = [c | ((c.bit_count() // 2 % 2) * 3 << 22) for c in words]
    extended = subcode + [x ^ shift ^ (1 << 22) for x in subcode]
    assert len(set(extended)) == 4096
    assert Counter(x.bit_count() for x in extended) == {
        0: 1,
        8: 759,
        12: 2576,
        16: 759,
        24: 1,
    }
    for i in range(24):
        for j in range(i):
            mask = (1 << i) | (1 << j)
            kept, shadow = Counter(), Counter()
            for v in extended:
                bucket = shadow if (v & mask).bit_count() == 1 else kept
                bucket[(v & ~mask).bit_count()] += 1
            assert kept == Counter(c.bit_count() for c in words)
            assert shadow == Counter((c ^ shift).bit_count() for c in words)
    print("All 276 pairs of deleted coordinates give the predicted two enumerators.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    extension(*construct())
