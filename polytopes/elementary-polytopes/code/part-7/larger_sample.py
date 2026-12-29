"""
larger_sample.py -- the larger search for g_2 = 1 (p7-sec-one, after p7-thm-one-census), a part of it.

The search itself (131358 types, made with programs and records that are not included here) found
1252 types with at least ten vertices and at least ten facets that have only flips: no removal move
with q >= 1, and neither the type nor its polar is a connected sum.  They are the hardest cases
for the reduction and are stored in data/larger-search-only-flips.tsv.xz: the construction that
gave the type, the facets, and rational coordinates of the vertices (`-` for 87 types that were
constructed combinatorially, as gluings and wedges).

For each type the program checks g_2 = 1 and that it has only flips.  If there are coordinates, it
checks with exact integer arithmetic that every facet of the list spans a hyperplane that has all
other vertices strictly on one side, and that the 2-faces of every facet of the list that lie in a
second facet of the list form a closed surface; since the facets of a polytope are connected
through 2-faces, the list is then complete.  Then the type is reduced
(fast_primes.py); the expected result is one member of the class D of the product of two triangles.

Run:  python3 larger_sample.py [MAXSUM] [STEP OFFSET]
      types with f_0 + f_3 <= MAXSUM (default 40), every STEP-th one starting with OFFSET
Expected last line: `all: g_2 = 1, only flips, coordinates correct, reduced to D: True`.
"""
import lzma
import os
import sys
import time
from fractions import Fraction
from itertools import combinations
from math import lcm

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp  # noqa: E402
from paths import data_file  # noqa: E402


def normal(rows):
    """a non-zero integer form that vanishes on the rows (vectors of length 5), if it is unique"""
    M, piv = [list(map(Fraction, r)) for r in rows], []
    r = 0
    for c in range(5):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                M[i] = [x - M[i][c] * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    if r != 4:
        return None
    free = next(c for c in range(5) if c not in piv)
    v = [Fraction(0)] * 5
    v[free] = Fraction(1)
    for i, c in enumerate(piv):
        v[c] = -M[i][free]
    d = lcm(*[x.denominator for x in v])
    return [int(x * d) for x in v]


def coordinates_ok(facets, pts):
    H = []
    for p in pts:
        q = [Fraction(x) for x in p.split(",")] + [Fraction(1)]
        d = lcm(*[x.denominator for x in q])
        H.append([int(x * d) for x in q])                       # last coordinate positive
    for F in facets:
        h = normal([H[i] for i in F])
        if h is None:
            return False
        s = [sum(a * b for a, b in zip(h, x)) for i, x in enumerate(H) if i not in F]
        if not (all(x > 0 for x in s) or all(x < 0 for x in s)):
            return False
    # every 2-face lies in two facets: the ridges of each facet close up
    sets = [frozenset(F) for F in facets]
    ridges = {}
    for A, B in combinations(sets, 2):
        R = A & B
        if len(R) >= 3 and normal_rank([H[i] for i in R]) == 3:
            ridges.setdefault(R, set()).update((A, B))
    if any(len(v) != 2 for v in ridges.values()):
        return False
    for F in sets:                    # Euler: the ridges in F bound a 3-polytope
        mine = [R for R, v in ridges.items() if F in v]
        edges = {R & S for R, S in combinations(mine, 2) if len(R & S) == 2}
        if len(F) - len(edges) + len(mine) != 2 or any(
                sum(e <= R for R in mine) != 2 for e in edges) or any(
                sum(e <= R for e in edges) != len(R) for R in mine):
            return False
    return True


def normal_rank(rows):
    M, r = [list(map(Fraction, x)) for x in rows], 0
    for c in range(5):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            if M[i][c]:
                t = M[i][c] / M[r][c]
                M[i] = [x - t * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def main():
    a = [int(x) for x in sys.argv[1:]]
    maxsum = a[0] if a else 40
    step, off = (a[1], a[2]) if len(a) > 2 else (1, 0)
    D = fp.Decomposer()
    target = D.outcome(fp.product_of_triangles())
    t0, n, ncoord, bad = time.time(), 0, 0, []
    with lzma.open(data_file("larger-search-only-flips.tsv.xz"), "rt") as fh:
        for ln, line in enumerate(fh):
            source, fac, pts = line.rstrip("\n").split("\t")
            facets = [[int(x) for x in F.split(",")] for F in fac.split()]
            f0 = max(map(max, facets)) + 1
            if f0 + len(facets) > maxsum or ln % step != off:
                continue
            n += 1
            S = fp.from_lists(f0, facets)
            ok = fp.g2(S) == 1 and not fp.has_reducing_step(S)
            if pts != "-":
                ncoord += 1
                ok = ok and coordinates_ok(facets, pts.split())
            if not (ok and D.outcome(S) == target):
                bad.append(ln + 1)
    print(f"{n} types with f0 + f3 <= {maxsum}, {ncoord} with coordinates, {time.time() - t0:.0f} s")
    print("bad lines:", bad)
    print("all: g_2 = 1, only flips, coordinates correct, reduced to D:", not bad)


if __name__ == "__main__":
    main()
