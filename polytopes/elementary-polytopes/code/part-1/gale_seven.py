"""
gale_seven.py -- the 4-polytopes with 7 vertices that are not pyramids, enumerated through
their Gale diagrams, without any data file.  This is the computer step in the proof of
Theorem 1.4, case (f0, f3) = (7, 7): the only elementary type among them with 7 facets is P_7.

Method (Section 7, "Gale diagrams", facts (G1)-(G3)).  A Gale diagram of such a polytope
consists of 7 non-zero vectors in the plane.  Its cofacets are
    the pairs of vectors on opposite rays, and
    the triples of vectors with 0 in the interior of their triangle,
so they depend only on the distribution of the vectors on the rays and on the cyclic order of
the rays.  k different lines through 0 have the same pattern as the k diameters of a regular
2k-gon: 2k rays, numbered cyclically by t = 0, ..., 2k-1, with ray t+k opposite to ray t.  So
every Gale diagram is equivalent to a distribution of the 7 vectors on these 2k rays, k <= 7,
in which every line carries a vector and every open half-plane contains at least two vectors
(G3).  The script lists all these distributions up to rotation and reflection, reads off the
cofacets, and identifies combinatorial types (canonical form under the 7! relabellings).  From
the cofacets: f3 = number of cofacets, f03 = sum of (7 - |cofacet|), g2 = f03 - 3(f0 + f3) + 10.

Run (plain Python 3, no SageMath, no data):
    python3 gale_seven.py
    python3 gale_seven.py compare     also compares with the 7-vertex file of [Fir20]
                                      (needs ./fetch_data.sh or FIRSCHING_DIR)
Expected output:
    distributions satisfying (G3), up to rotation and reflection: 50
    combinatorial types: 24
    elementary (g2 = 0): 9
    elementary with 7 facets: 1
      (f0, f3) = (7, 7), f03 = 32, facets 0123 0124 01345 02346 12356 12456 3456 ...
    elementary with 8 facets: 2
  and with "compare":
    [Fir20]: 31 types with 7 vertices, 7 pyramids, 24 non-pyramids
    the 24 non-pyramids of [Fir20] are the 24 types found here: True
The facet list of the type with 7 facets is that of P_7 in Section 7 after a relabelling; the
script checks this ("is P_7: True").
Runtime: about 2 seconds; with "compare" about 5 seconds (single thread).
"""
import itertools
import os
import sys
from fractions import Fraction

N = 7
PERMS = list(itertools.permutations(range(N)))

# the facets of P_7 as in Section 7
P7_FACETS = ["12456", "12356", "02346", "01345", "3456", "0124", "0123"]


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for a in range(total + 1):
        for rest in compositions(total - a, parts - 1):
            yield (a,) + rest


def cofacets(mult, k):
    """mult[t] = number of vectors on ray t of the 2k rays.  Returns the list of cofacets
    (sets of vector labels 0..6), or None if the distribution is not a Gale diagram of a
    polytope that is not a pyramid."""
    R = 2 * k
    if any(mult[t] + mult[t + k] == 0 for t in range(k)):
        return None                               # this would be a pattern of fewer lines
    # (G3).  An open half-plane whose boundary line is in general position contains the rays
    # t+1, ..., t+k for some t; one whose boundary is the line of the rays t, t+k contains the
    # rays t+1, ..., t+k-1, which is the stronger condition.
    for t in range(R):
        if sum(mult[(t + s) % R] for s in range(1, k)) < 2:
            return None
    ray = [t for t in range(R) for _ in range(mult[t])]
    cof = []
    for a, b in itertools.combinations(range(N), 2):
        if (ray[a] - ray[b]) % R == k:
            cof.append(frozenset((a, b)))
    for tri in itertools.combinations(range(N), 3):
        ts = sorted({ray[i] for i in tri})
        if len(ts) < 3:
            continue
        gaps = (ts[1] - ts[0], ts[2] - ts[1], (ts[0] - ts[2]) % R)
        if all(g < k for g in gaps):              # all three angles < pi: 0 in the open triangle
            cof.append(frozenset(tri))
    return cof


def canonical(sets):
    """Canonical form of a family of subsets of {0..6} under relabelling."""
    best = None
    for p in PERMS:
        key = tuple(sorted(tuple(sorted(p[i] for i in s)) for s in sets))
        if best is None or key < best:
            best = key
    return best


def enumerate_types():
    types = {}
    count = 0
    for k in range(1, N + 1):
        R = 2 * k
        seen = set()
        for mult in compositions(N, R):
            rep = min(tuple(mult[(s * t + r) % R] for t in range(R))
                      for r in range(R) for s in (1, -1))
            if rep in seen:
                continue
            seen.add(rep)
            cof = cofacets(rep, k)
            if cof is None:
                continue
            count += 1
            facets = [frozenset(range(N)) - c for c in cof]
            key = canonical(facets)
            types.setdefault(key, (k, rep))
    return count, types


def invariants(key):
    f3 = len(key)
    f03 = sum(len(F) for F in key)
    return f3, f03, f03 - 3 * (N + f3) + 10


def show(key):
    return " ".join(sorted("".join(str(i) for i in F) for F in key))


# ---------- comparison with [Fir20]: facets from rational coordinates, plain Python ----------

def det(M):
    M = [row[:] for row in M]
    n = len(M)
    d = Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            q = M[r][c] / M[c][c]
            if q:
                M[r] = [x - q * y for x, y in zip(M[r], M[c])]
    return d


def facets_of(points):
    """Facets (as vertex sets) of the convex hull of points in R^4, all of which are vertices."""
    n = len(points)
    hom = [list(p) + [Fraction(1)] for p in points]
    found = set()
    for S in itertools.combinations(range(n), 4):
        signs = [det([hom[i] for i in S] + [hom[j]]) for j in range(n)]
        if all(s == 0 for s in signs):
            continue                               # the four points are affinely dependent
        if all(s >= 0 for s in signs) or all(s <= 0 for s in signs):
            found.add(frozenset(j for j in range(n) if signs[j] == 0))
    return found


def compare(types):
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from firsching import parse
    from paths import firsching_file
    fir = []
    with open(firsching_file(N)) as fh:
        for line in fh:
            if not line.strip():
                continue
            f, f03, pts = parse(line)
            pts = [[Fraction(x) for x in p] for p in pts]
            F = facets_of(pts)
            assert len(F) == f[3] and sum(len(G) for G in F) == f03, "facets do not match the file"
            fir.append(F)
    pyr = [F for F in fir if any(sum(1 for G in F if v in G) == len(F) - 1 for v in range(N))]
    non = [F for F in fir if F not in pyr]
    print(f"[Fir20]: {len(fir)} types with 7 vertices, {len(pyr)} pyramids, {len(non)} non-pyramids")
    keys = {canonical(F) for F in non}
    print("the", len(non), "non-pyramids of [Fir20] are the", len(types), "types found here:",
          len(keys) == len(non) and keys == set(types))


if __name__ == "__main__":
    count, types = enumerate_types()
    print("distributions satisfying (G3), up to rotation and reflection:", count)
    print("combinatorial types:", len(types))
    elem = [key for key in types if invariants(key)[2] == 0]
    print("elementary (g2 = 0):", len(elem))
    for m in (7, 8):
        sel = [key for key in elem if invariants(key)[0] == m]
        print(f"elementary with {m} facets:", len(sel))
        for key in sel:
            f3, f03, g2 = invariants(key)
            k, rep = types[key]
            print(f"  (f0, f3) = ({N}, {f3}), f03 = {f03}, facets {show(key)}; "
                  f"{k} lines, vectors on the rays: {rep}")
    seven = [key for key in elem if invariants(key)[0] == 7]
    p7 = canonical([frozenset(int(c) for c in F) for F in P7_FACETS])
    print("is P_7:", len(seven) == 1 and seven[0] == p7)
    print("all types by (f3, g2):",
          sorted((x, sum(1 for key in types if invariants(key)[::2] == x))
                 for x in {invariants(key)[::2] for key in types}))
    if len(sys.argv) > 1 and sys.argv[1] == "compare":
        compare(types)
