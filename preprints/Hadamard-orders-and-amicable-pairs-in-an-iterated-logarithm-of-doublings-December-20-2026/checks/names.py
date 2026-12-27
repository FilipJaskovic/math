"""An exact small model of the name and loop calculations.

Take a=5, L=2, r=1, eleven disjoint squares and two complementary
ports on each. There are four slot bits, two sides and 32 copies.
The example tests the graph mechanics only. No field is used.
"""

from collections import Counter
from itertools import product

PERIOD = 2
DIM = 4
SLOTS = 1 << DIM
M = (DIM+1)*PERIOD+1
COPIES = 32
PORTS = 2*M
LAMBDA = 2*COPIES*SLOTS*4
ROLES = list(product(range(M), range(SLOTS), range(2), range(PERIOD)))


def name(role):
    square, slot, side, i = role
    pool = 2*(slot.bit_count()%2) + side
    return 3*pool + (square+i)%(2 if pool == 3 else 3)


def neighbours(role, marked=None):
    """List neighbours relative to the zero copy of this role."""
    square, slot, side, i = role
    for bit in (0, 1):
        port = 2*square + bit
        shift = 0 if marked == port else port+1
        # The two complementary width-one bands.
        yield 0, (square,slot,1-side,i^bit)
        # A complete atom square includes the omitted matching.
        for j in range(PERIOD):
            yield shift, (square,slot,side,j)
            for k in range(DIM):
                yield shift, (square,slot^(1<<k),side,j)


def histogram(names, marked=None):
    counts, loops = Counter(), Counter()
    for role in ROLES:
        g = names[role]
        edges = list(neighbours(role,marked))
        assert len(edges) == len(set(edges)) == 2*M
        assert sum(names[other] == g for _, other in edges) == 2
        for delta, other in edges:
            assert 0 <= delta < COPIES
            counts[g,names[other]] += COPIES
            if delta == 0 and role == other:
                loops[g] += COPIES
    return counts, loops


def check():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    assert LAMBDA & (LAMBDA-1) == 0 and PORTS < COPIES
    names = {role:name(role) for role in ROLES}
    original, loops = histogram(names)
    assert not loops
    for g in range(M):
        assert original[g,g] == 2*COPIES*sum(v == g for v in names.values())
        assert sum(original[g,h] for h in range(M)) == M*original[g,g]
        assert all(original[g,h] == original[h,g] for h in range(M))
    for marked in range(PORTS):
        moved, extra = histogram(names,marked)
        assert moved == original
        loops.update(extra)
    assert all(loops[g] == original[g,g] for g in range(M))

    # These permutations of the eleven names act transitively on ordered
    # unequal pairs, enough to check the uniform real means in the proof.
    uniform = Counter()
    for a,b in product(range(1,M),range(M)):
        for (g,h),count in original.items():
            uniform[(a*g+b)%M,(a*h+b)%M] += count
    assert len(uniform) == M*M and set(uniform.values()) == {M*(M-1)*LAMBDA}

    # Mixed differences cancel all neighbours other than the two selected roles.
    x,y = (0,0,0,0), (0,0,1,0)
    left,right = [0,2], [3,5]
    mixed = Counter()
    for i,j in product(range(2),repeat=2):
        changed = dict(names)
        changed[x],changed[y] = left[i],right[j]
        changes,_ = histogram(changed)
        for key,z in changes.items():
            mixed[key] += (-1)**(i+j)*z
    expected = Counter()
    for i,j in product(range(2),repeat=2):
        expected[left[i],right[j]] = expected[right[j],left[i]] = (-1)**(i+j)*COPIES
    assert mixed == expected
    # The changed neighbours in the singleton test give one unit, not COPIES.
    hits = [(d,t) for d,t in neighbours(x) if t == y]
    assert hits == [(0,y)]
    print(f"{COPIES*len(ROLES)} atoms, {PORTS} loop placements and mixed differences passed")


if __name__ == "__main__":
    check()
