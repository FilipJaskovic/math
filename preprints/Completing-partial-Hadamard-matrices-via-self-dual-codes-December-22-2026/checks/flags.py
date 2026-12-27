"""Nearest endpoints at width 20, Paley weights and the timing formula for two positions."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise SystemExit("Run without -O to enable exact checks.")

source = run_path(str(Path(__file__).with_name("twenty.py")))
orth = source["orth"]


def line(u, v):
    return frozenset([v]+[source["projective"]([(a+k*b) % 5 for a, b in zip(u, v)])
                            for k in range(5)])


def main():
    groups = source["neighbours"]()
    heavy = [k for k in groups if len(groups[k]) >= 3]
    examined, successful = set(), set()
    sizes, profiles, starts = Counter(), Counter(), Counter()
    for u, v in combinations(heavy, 2):
        plane = line(u, v)
        assert len(plane) == 6
        if plane in examined:
            continue
        examined.add(plane)
        rows = [x for t in plane for x in groups.get(t, ())]
        if len(rows) < 18:
            continue
        sizes[len(rows)] += 1
        # A completion can omit at most two lines from the entire pool.
        # This direct check also works if a pool has unexpected size.
        bad = [(x, y) for x, y in combinations(rows, 2) if not orth(x, y)]
        for skipped in combinations(rows, len(rows)-18):
            if all(x in skipped or y in skipped for x, y in bad):
                assert not skipped
                endpoint = frozenset(rows)
                assert endpoint not in successful
                successful.add(endpoint)
                profile = tuple(sorted(len(groups.get(t, ())) for t in plane))
                profiles[profile] += 1
                starts.update(profile)
    assert sizes == {18: 360, 20: 81}
    assert profiles == {(0, 0, 0, 6, 6, 6): 36, (0, 2, 2, 4, 4, 6): 324}
    assert starts == {0: 432, 2: 648, 4: 648, 6: 432}
    six = [frozenset(groups[i]) for i in sorted(groups) if len(groups[i]) == 6]
    assert len(six) == 27
    single = [e for e in successful if sum(t <= e for t in six) == 1]
    used = set()
    for batch in six:
        used.update(min((e for e in single if batch <= e and used.isdisjoint(e)), key=sorted))
    assert len(used) == 27*18
    print("Width 20: 27 completions disjoint outside the two initial lines")
    print("Width 20, planes of weight at least 18", sorted(sizes.items()))
    print("Retained completions by profile", sorted(profiles.items()))
    print("Shortest paths by first gain", sorted(starts.items()))


def weights():
    data = run_path(str(Path(__file__).with_name("gains.py")))
    dot, normalize = data["dot"], data["projective"]
    points = {normalize(v) for v in product(range(7), repeat=3) if any(v)}
    freq = Counter(normalize([dot(u, v) for u in data["R"][:3]]) for v in data["H"][5:])
    assert Counter(freq[v] for v in points) == {0: 37, 1: 17, 2: 3}
    profiles = [sorted(freq[v] for v in points if dot(u, v) % 7 == 0) for u in points]
    assert [row for row in profiles if sum(row) >= 9] == [[0, 0, 1, 1, 1, 2, 2, 2]]
    print("Width 28: projective weights 37 zeros, 17 ones, 3 twos")


def timing():
    """Compare with all flags in F_5^4, one local endpoint of each profile."""
    profiles = [(0, 2, 2, 4, 4, 6), (0, 0, 0, 6, 6, 6)]
    direct, formula = Counter(), Counter()
    pts = sorted({source["projective"](v) for v in product(range(5), repeat=4) if any(v)})
    local = [[v for v in pts if not any(v[j:j+2])] for j in (0, 2)]
    wt = {v: w for L, A in zip(local, profiles) for v, w in zip(L, A)}
    hyperplanes = [frozenset(v for v in pts if sum(a*b for a, b in zip(u, v)) % 5 == 0)
                   for u in pts]
    planes = {line(u, v) for u, v in combinations(pts, 2)}
    assert len(planes) == 806 and len(hyperplanes) == 156
    for A in planes:
        wa = sum(wt.get(v, 0) for v in A)
        for H in hyperplanes:
            if A <= H:
                wh = sum(wt.get(v, 0) for v in H)
                for v in A:
                    w = wt.get(v, 0)
                    direct[w, wa-w, wh-wa, 36-wh] += 1
    times = list(combinations(range(4), 2))
    for L, M in product(times, repeat=2):
        multiplicity, used = 1, 0
        for j in range(4):
            s = (j in L)+(j in M)
            used += s
            if used > j+1:
                break
            multiplicity *= (5**(j+1-used)*4**s - int(s == 0))//4
        else:
            for a, b in product(*profiles):
                gains = [0]*4
                for (i, k), w in ((L, a), (M, b)):
                    gains[i] += w
                    gains[k] += 18-w
                formula[tuple(gains)] += multiplicity
    assert direct == formula and sum(direct.values()) == 29016
    assert [max(x[i] for x in direct) for i in range(4)] == [6, 18, 24, 36]
    print("Two positions: all 29016 flags agree with the timing formula")


if __name__ == "__main__":
    main()
    weights()
    timing()
