"""Independent exact check (Theorem 3.2, after (3)) of the certificates for the 126
non-flag-peelable 4-polytopes with <= 9 vertices (data/vertex-orders.tsv).  Pure Python,
Fractions; shares no code with flag_peeling.py, peel_minus_one.py, vertex_orders.py.
For every row, with the points of Firsching's list
(or, for side 'dual', the vertices of the polar): (A) they are the vertices of a 4-polytope and NG, from
the vertex-facet incidences, equals the NG of the file; (B) the order is a beneath-beyond order: the first
five points are affinely independent, for i > 5 the facet hyperplanes of conv(v_1..v_{i-1}) through v_i
have independent normals, and 20 + sum(4 - k_i) = NG + 1; (C) the type is not flag-peelable, and it is
flag-peelable after removing one incidence.
Usage: python3 check_nine.py"""
import os, sys, itertools
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import firsching

def rank(rows):
    M = [list(r) for r in rows]; r = 0
    if not M: return 0
    for c in range(len(M[0])):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            if M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == len(M): break
    return r

def det(M):
    n = len(M)
    if n == 1: return M[0][0]
    return sum((-1) ** j * M[0][j] * det([row[:j] + row[j + 1:] for row in M[1:]]) for j in range(n) if M[0][j] != 0)

def hyperplane(P4):
    """(a, c) with a.x = c through four points of Q^4, or None if they are affinely dependent."""
    M = [list(p) + [Fr(1)] for p in P4]
    h = [(-1) ** j * det([row[:j] + row[j + 1:] for row in M]) for j in range(5)]
    if all(x == 0 for x in h[:4]): return None
    return h  # h[0..3].x + h[4] = 0

def facets(pts):
    """dict: normalized hyperplane -> frozenset of indices on it, for the facets of conv(pts)."""
    out = {}
    for S in itertools.combinations(range(len(pts)), 4):
        h = hyperplane([pts[i] for i in S])
        if h is None: continue
        vals = [sum(a * x for a, x in zip(h[:4], p)) + h[4] for p in pts]
        if all(v >= 0 for v in vals): pass
        elif all(v <= 0 for v in vals): h = [-x for x in h]; vals = [-v for v in vals]
        else: continue
        lead = next(x for x in h if x != 0)
        key = tuple(x / abs(lead) for x in h)
        out[key] = frozenset(i for i, v in enumerate(vals) if v == 0)
    return out

def fi_vertices(N, F):      # N: set of vertices of one facet; F: list of facets (vertex sets)
    if len(N) <= 3: return True
    if len(N) >= 5: return False
    for u in N:
        rest = N - {u}
        face = frozenset.intersection(*[f for f in F if rest <= f])
        if u not in face: return True
    return False

def fi_facets(N, F):        # N: set of facet indices through one vertex
    if len(N) <= 3: return True
    if len(N) >= 5: return False
    for j in N:
        inter = frozenset.intersection(*[F[k] for k in N if k != j])
        if not inter <= F[j]: return True
    return False

def peelable(n, F, removed=None):
    nb_v = {i: {j for j, f in enumerate(F) if i in f and (i, j) != removed} for i in range(n)}
    nb_f = {j: {i for i in f if (i, j) != removed} for j, f in enumerate(F)}
    alive_v, alive_f = set(range(n)), set(range(len(F)))
    while alive_v or alive_f:
        done = False
        for i in list(alive_v):
            if fi_facets(nb_v[i] & alive_f, F):
                alive_v.discard(i); done = True; break
        if not done:
            for j in list(alive_f):
                if fi_vertices(frozenset(nb_f[j] & alive_v), F):
                    alive_f.discard(j); done = True; break
        if not done: return False
    return True

def rows():
    """(label, side, NG, points in the stored order) for the rows of data/vertex-orders.tsv"""
    for label, side, NG, order in firsching.orders():
        pts = [tuple(Fr(x) for x in p) for p in firsching.realization(label)[2]]
        if side == "dual":
            c = [sum(p[k] for p in pts) / len(pts) for k in range(4)]
            H = facets([tuple(a - b for a, b in zip(p, c)) for p in pts])
            pts = sorted(tuple(-x / h[4] for x in h[:4]) for h in H)
        assert sorted(order) == list(range(len(pts)))
        yield label, side, NG, [pts[k] for k in order]

if __name__ == "__main__":
    bad = 0; sides = {}; removable = []; labels = []
    for label, side, NG, pts in rows():
        labels.append(label); sides[side] = sides.get(side, 0) + 1
        n = len(pts); Fd = facets(pts); F = list(Fd.values())
        isvert = all(rank([[1] + list(pts[k]) for k in frozenset.intersection(*[f for f in F if i in f])]) == 1 for i in range(n))
        mu = sum(len(f) for f in F)
        okA = isvert and 4 * (n + len(F)) - mu == NG and len(set(pts)) == n
        fv = firsching.realization(label)[0]
        okA = okA and (n, len(F)) == ((fv[0], fv[3]) if side == "primal" else (fv[3], fv[0]))
        okB = rank([[1] + list(p) for p in pts[:5]]) == 5
        total = 20
        for i in range(5, n):
            on = [h for h in facets(pts[:i]) if sum(a * x for a, x in zip(h[:4], pts[i])) + h[4] == 0]
            if rank([h[:4] for h in on]) < len(on): okB = False
            total += 4 - len(on)
        okB = okB and total == NG + 1
        p0 = peelable(n, F)
        cnt = sum(1 for j, f in enumerate(F) for i in f if peelable(n, F, (i, j)))
        removable.append(cnt)
        okC = (not p0) and cnt > 0
        if not (okA and okB and okC):
            bad += 1; print("FAIL", label, okA, okB, okC, total, NG)
    print("rows", len(labels), "sides", sides, "failures", bad, "min/max removable incidences", min(removable), max(removable))
    print("by number of vertices:", {k: sum(1 for l in labels if l.startswith(k)) for k in ("8/", "9/")}, "distinct labels", len(set(labels)))
