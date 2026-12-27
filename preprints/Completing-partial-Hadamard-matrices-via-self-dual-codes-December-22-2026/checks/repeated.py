"""Parity and multiplicity obstructions at the repeated local prime."""
from itertools import product

if not __debug__:
    raise SystemExit("Run without -O.")


def weights(p):
    q = 4*p-1
    # Return p times the distance of q^2 k/p to the nearest multiple of 8p.
    dist = [min((s*k*q*q) % (8*p*p) for s in (1, -1)) for k in (1, 2, 3)]
    assert dist == {7: [55, 110, 165], 5: [39, 78, 83]}[p]
    assert all(v > k*p*p for k, v in enumerate(dist, 1))
    print("Index", p, "scaled distances", dist)


def splits(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in splits(n-i, k-1):
                yield (i,)+rest


def gram(x, y, cut):
    a, b = sum(x[:cut]), sum(y[:cut])
    return (108*sum(r*s for r, s in zip(x, y)) - 10*sum(x)*sum(y)
            - 27*(a*(sum(y)-b)+b*(sum(x)-a)))


def types():
    witnesses = []
    for k in (3, 4):
        rem = list(splits(13, k))
        for cut in range(1, k):
            for t in splits(14, k):
                a = sum(t[:cut])
                if a % 2 == 0 or a > 7 or (a == 7 and 2*cut > k):
                    continue
                if any(t[i-1] < t[i] for i in range(1, k) if i != cut):
                    continue
                g = gram(t, t, cut)
                if g % 7:
                    continue
                for f in rem:
                    m = tuple(r+s for r, s in zip(t, f))
                    if 0 in m:
                        continue
                    b = tuple(r-s for r, s in zip(t, f))
                    if gram(b, b, cut)*7 == g == 14*gram(t, b, cut):
                        witnesses.append((cut, t, m))
    assert witnesses == [(1, (3, 6, 4, 1), (7, 12, 7, 1))]
    print("Multiplicity solutions with at least three types:", witnesses)
    for u, v, w in product(range(-2, 3), repeat=3):
        value = 7*(-4+6*(u % 2)+4*(v % 2)+(w % 2))
        if 6*u-10*v-13*w == value:
            assert u*u+v*v+w*w > 4
    print("All 125 triples tested. Every solution has square at least five.")


if __name__ == "__main__":
    weights(5)
    weights(7)
    types()
