"""
removal_moves.py -- library: removal moves on vertex-facet incidences (p7-sec-moves), and a geometric
check of them.  Part of the first implementation.

A structure is (verts, facets) with facets a tuple of frozensets of vertex labels.

  move I at a simple vertex v (v in exactly 4 facets F_1..F_4):
      neighbours u_1..u_4 = the second vertex of the four edges F_a & F_b & F_c;
      new facets: F - v for the F_i with >= 5 vertices (tetrahedra at v disappear),
                  T = {u_1,..,u_4}, all facets not through v unchanged.
      q = number of tetrahedra at v (c in the code); a flip if q = 0.
  move II at a simplex facet T: move I in the dual structure.
  canon: canonical form of the incidence graph (Sage, Graph.canonical_label).
  structure_of: vertex-facet incidences of the convex hull of rational points (Sage, Polyhedron).

Used by primes_decompose.py and the scripts that import it, by census_incidences.py and
gyrobifastigium_class.py.

  python3 removal_moves.py validate N

compares moves I and II with the geometric operations (convex hull of the remaining vertices;
one facet inequality dropped, when the result is bounded) at Firsching's realizations of N random
types with g_2 = 1 or 2 and 7 or 8 vertices (seed 1).
Expected output for N = 200: `validated: 173 moves I (conv of the remaining vertices) and 1783
moves II (inequality dropped, bounded cases) on 200 types: all agree`.  Runtime: 8 seconds.
"""
import itertools
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import firsching_file  # noqa: E402


# ----------------------------------------------------------------------------- combinatorics
def dual(S):
    verts, facets = S
    return (tuple(range(len(facets))),
            tuple(frozenset(j for j, F in enumerate(facets) if v in F) for v in verts))


def f03(S):
    return sum(len(F) for F in S[1])


def g2(S):
    return f03(S) - 3 * (len(S[0]) + len(S[1])) + 10


def simple_vertices(S):
    verts, facets = S
    deg = Counter(v for F in facets for v in F)
    return [v for v in verts if deg[v] == 4]


def move_I(S, v):
    """Remove the simple vertex v.  Returns (new structure, c) or None if S is the simplex."""
    verts, facets = S
    at = [F for F in facets if v in F]
    assert len(at) == 4
    if len(verts) == 5:
        return None
    nb = []
    for tr in itertools.combinations(at, 3):
        e = frozenset.intersection(*tr)
        assert len(e) == 2 and v in e, (e, v)
        nb.append(next(iter(e - {v})))
    T = frozenset(nb)
    assert len(T) == 4
    new = [F for F in facets if v not in F]
    c = 0
    for F in at:
        if len(F) >= 5:
            new.append(F - {v})
        else:
            c += 1
    assert T not in new
    new.append(T)
    return (tuple(x for x in verts if x != v), tuple(new)), c


def moves(S):
    """All moves: list of (kind, node, new structure, c)."""
    out = []
    for v in simple_vertices(S):
        r = move_I(S, v)
        if r:
            out.append(("I", v, r[0], r[1]))
    D = dual(S)
    for t in simple_vertices(D):
        r = move_I(D, t)
        if r:
            out.append(("II", t, dual(r[0]), r[1]))
    return out


def canon(S):
    from sage.all import Graph
    verts, facets = S
    G = Graph()
    vn = [("v", v) for v in verts]
    fn = [("f", j) for j in range(len(facets))]
    G.add_vertices(vn + fn)
    for j, F in enumerate(facets):
        for v in F:
            G.add_edge(("v", v), ("f", j))
    H = G.canonical_label(partition=[vn, fn])
    return (len(verts), len(facets), tuple(sorted(H.edges(labels=False))))


# ----------------------------------------------------------------------------- data
def structure_of(pts):
    from sage.all import QQ, Polyhedron
    P = Polyhedron(vertices=[[QQ(x) for x in p] for p in pts], base_ring=QQ)
    M = P.incidence_matrix()
    nV, nF = M.nrows(), M.ncols()
    V = [tuple(v.vector()) for v in P.vertex_generator()]
    return (tuple(range(nV)), tuple(frozenset(i for i in range(nV) if M[i, j]) for j in range(nF))), V


def census(gs=(1, 2), nmin=7, nmax=8):
    """The types of [Fir20] with nmin..nmax vertices and g_2 in gs: (name, points)."""
    from firsching import parse
    for n in range(nmin, nmax + 1):
        for ln, l in enumerate(open(firsching_file(n))):
            if l.strip():
                f, f03_, pts = parse(l)
                if f03_ - 3 * (f[0] + f[3]) + 10 in gs:
                    yield f"{n}-{ln + 1}", pts


def validate(N):
    from sage.all import QQ, Polyhedron
    items = list(census())
    random.seed(1)
    random.shuffle(items)
    nI = nII = 0
    for name, pts in items[:N]:
        S, V = structure_of(pts)
        # move I, geometric: conv(V - v)
        for v in simple_vertices(S):
            r = move_I(S, v)
            Q = Polyhedron(vertices=[V[i] for i in S[0] if i != v], base_ring=QQ)
            idx = {V[i]: i for i in S[0]}
            FQ = set(frozenset(idx[tuple(x.vector())] for x in f.vertices()) for f in Q.facets())
            assert FQ == set(r[0][1]), (name, v)
            assert Q.n_vertices() == len(S[0]) - 1
            nI += 1
        # move II, geometric: drop the inequality of a simplex facet (if the result is bounded)
        P = Polyhedron(vertices=[[QQ(x) for x in p] for p in pts], base_ring=QQ)
        ine = list(P.inequality_generator())
        D = dual(S)
        for t in simple_vertices(D):
            r = move_I(D, t)
            R = Polyhedron(ieqs=[list(h.vector()) for k, h in enumerate(ine) if k != t], base_ring=QQ)
            if not R.is_compact():
                continue
            SR = dual(r[0])
            # compare vertex-facet incidences up to relabelling: use canonical forms
            MR = R.incidence_matrix()
            SR2 = (tuple(range(MR.nrows())),
                   tuple(frozenset(i for i in range(MR.nrows()) if MR[i, j]) for j in range(MR.ncols())))
            assert canon(SR) == canon(SR2), (name, t)
            nII += 1
    print(f"validated: {nI} moves I (conv of the remaining vertices) and {nII} moves II "
          f"(inequality dropped, bounded cases) on {min(N, len(items))} types: all agree")


if __name__ == "__main__":
    assert sys.argv[1] == "validate"
    validate(int(sys.argv[2]))
