"""
linear_invariants.py -- paragraph "Invariants" of p7-sec-two: among 67 linear functions of the
type only the constants and f_0 + f_3 are constant along flips, on the prime classes with g_2 = 2
with at most MAXSIZE members.

The 67 features of a structure: f_0, f_3, f_1, f_2; the numbers of vertices by degree, of facets
and 2-faces by size, of edges by the number of facets; of incidences and ridges by the types of
the two sides; sums of squares; ... (list `names`).  The differences of the feature vectors along
all flips of type I in these classes are collected; a linear function is constant along flips iff
it vanishes on them.  (rank of the features with the constant 1) - (rank of the differences) =
dimension of the invariant linear functions modulo the linear identities among the features.

  python3 linear_invariants.py [MAXSIZE=700]

Needs output/state_g2.pkl (census_classes.py 2).
Expected output for MAXSIZE = 1000: `26 classes (size <= 1000), 22184 flips of type I, 19481
different difference vectors, 67 features`, `rank of the feature vectors (with the constant 1):
31; rank of the differences along flips: 29`, `=> linear invariants modulo identities: 2 (...);
new ones: 0`, and the same ranks 31 and 29 modulo 2, 3 and 5.
Runtime: 40 seconds for MAXSIZE = 1000.
"""
import os, sys, pickle, itertools
from fractions import Fraction
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp, invariants as inv
from paths import output_file
PC = int.bit_count
MAXSIZE = int(sys.argv[1]) if len(sys.argv) > 1 else 700
CAPD, CAPS, CAP2, CAPE = 12, 10, 7, 9
names = (["f0", "f3", "f1", "f2"] + [f"vertices of degree {d}" for d in range(4, CAPD)] + [f"vertices of degree >= {CAPD}"]
         + [f"facets with {k} vertices" for k in range(4, CAPS)] + [f"facets with >= {CAPS} vertices"]
         + [f"2-faces with {k} vertices" for k in range(3, CAP2)] + [f"2-faces with >= {CAP2} vertices"]
         + [f"edges in {r} facets" for r in range(3, CAPE)] + [f"edges in >= {CAPE} facets"]
         + ["incidences simple vertex - tetrahedron", "incidences simple vertex - other facet",
            "incidences other vertex - tetrahedron", "ridges between two tetrahedra", "ridges tetrahedron - other facet",
            "edges between two simple vertices", "edges simple - non-simple", "sum of deg^2", "sum of size^2",
            "sum over 2-faces of size^2", "sum over edges of (number of facets)^2", "f02", "pairs (vertex, 2-face) with vertex simple"]
         + [f"incidences vertex of degree {'>= 7' if d == 7 else d} - facet with {'>= 7' if k == 7 else k} vertices" for d in (4, 5, 6, 7) for k in (4, 5, 6, 7)]
         + [f"ridges between facets with {a} and {b} vertices (6 = at least 6)" for a in (4, 5, 6) for b in (4, 5, 6) if a <= b])

def feat(S):
    n, facets = S; m = len(facets)
    deg = [sum(1 for F in facets if F >> v & 1) for v in range(n)]
    tf = inv.two_faces(S)
    x = [n, m, 0, len(tf)]
    cd = Counter(min(d, CAPD) for d in deg); x += [cd[d] for d in range(4, CAPD + 1)]
    cs = Counter(min(PC(F), CAPS) for F in facets); x += [cs[k] for k in range(4, CAPS + 1)]
    c2 = Counter(min(PC(c), CAP2) for c in tf); x += [c2[k] for k in range(3, CAP2 + 1)]
    ed = []
    for u in range(n):
        for w in range(u + 1, n):
            bb = 1 << u | 1 << w; a = -1; k = 0
            for F in facets:
                if F & bb == bb: a &= F; k += 1
            if k and a == bb: ed.append((u, w, k))
    x[2] = len(ed)
    ce = Counter(min(k, CAPE) for _, _, k in ed); x += [ce[r] for r in range(3, CAPE + 1)]
    st = sum(1 for F in facets if PC(F) == 4 for v in range(n) if F >> v & 1 and deg[v] == 4)
    so = sum(1 for F in facets if PC(F) > 4 for v in range(n) if F >> v & 1 and deg[v] == 4)
    ot = sum(1 for F in facets if PC(F) == 4 for v in range(n) if F >> v & 1 and deg[v] > 4)
    rtt = rto = 0
    for a, b in itertools.combinations(facets, 2):
        if PC(a & b) >= 3:
            t = (PC(a) == 4) + (PC(b) == 4)
            rtt += t == 2; rto += t == 1
    ess = sum(1 for u, w, k in ed if deg[u] == 4 and deg[w] == 4)
    esn = sum(1 for u, w, k in ed if (deg[u] == 4) != (deg[w] == 4))
    x += [st, so, ot, rtt, rto, ess, esn, sum(d * d for d in deg), sum(PC(F) ** 2 for F in facets),
          sum(PC(c) ** 2 for c in tf), sum(k * k for _, _, k in ed), sum(PC(c) for c in tf),
          sum(1 for c in tf for v in range(n) if c >> v & 1 and deg[v] == 4)]
    J = Counter()
    for F in facets:
        k = min(PC(F), 7)
        for v in range(n):
            if F >> v & 1: J[(min(deg[v], 7), k)] += 1
    x += [J[(d, k)] for d in (4, 5, 6, 7) for k in (4, 5, 6, 7)]
    R = Counter()
    for a, b in itertools.combinations(facets, 2):
        if PC(a & b) >= 3:
            R[tuple(sorted((min(PC(a), 6), min(PC(b), 6))))] += 1
    x += [R[(a, b)] for a in (4, 5, 6) for b in (4, 5, 6) if a <= b]
    assert len(x) == len(names)
    return tuple(x)

D = pickle.load(open(output_file("state_g2.pkl"), "rb"))[0]
diffs = set(); nfl = 0; ncl = 0; X = set()
for cl in D.classes:
    if cl["size"] > MAXSIZE or cl["g2"] != 2: continue
    ncl += 1
    for k in cl["members"]:
        S = fp.from_canon(k); a = feat(S); X.add(a + (1,))
        for mv in fp.moves(S):
            if mv[0] == "I":
                b = feat(mv[2]); nfl += 1
                diffs.add(tuple(q - p for p, q in zip(a, b)))
print(f"{ncl} classes (size <= {MAXSIZE}), {nfl} flips of type I, {len(diffs)} different difference vectors, {len(names)} features")
def rank_p(rows, p):
    M = [[v % p for v in d] for d in rows]; r = 0
    for c in range(len(M[0])):
        q = next((i for i in range(r, len(M)) if M[i][c]), None)
        if q is None: continue
        M[r], M[q] = M[q], M[r]
        iv = pow(M[r][c], -1, p)
        for i in range(r + 1, len(M)):
            if M[i][c]:
                f = M[i][c] * iv % p; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r
def rank(rows):
    M = [[Fraction(v) for v in d] for d in rows]; r = 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            if M[i][c] != 0:
                f = M[i][c] / M[r][c]; M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r
rX = rank(sorted(X)); rD = rank(sorted(diffs))
print(f"rank of the feature vectors (with the constant 1): {rX}; rank of the differences along flips: {rD}")
print(f"=> linear invariants modulo identities: {rX - rD} (known: 1, f0 + f3, f03, but only classes with g2 = 2 are used, where f03 = 3(f0 + f3) - 8, i.e. 2 known); new ones: {rX - rD - 2}")
for p in (2, 3, 5):
    print(f"mod {p}: rank of features {rank_p(sorted(X), p)}, of differences {rank_p(sorted(diffs), p)} "
          f"(difference = number of independent invariants mod {p}, including the known ones)")
