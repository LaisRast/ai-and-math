"""
Incidence Jacobian and infinitesimal moduli of a polytope (exact, over QQ).  Library for
flag_peeling.py, peel_minus_one.py and vertex_orders.py.

Homogeneous coordinates: a realization of a d-polytope is a pair (V, H) with
  * v_i in R^{d+1} for every vertex   (v_i = (x_i, 1)),
  * h_j in R^{d+1} for every facet    (h_j = (a_j, b_j) with a_j.x + b_j >= 0 on P),
subject to the equations <h_j, v_i> = 0 for every incident pair (i, j).  The rank of the Jacobian J
of these equations is the rank of the Jacobian of the centered equations of Section 2.1: the
two models differ by the rescalings of the v_i and the h_j, which are free parameters.
The kernel of J contains the directions from rescaling and from gl(d+1); analyze(P) returns the
f-vector, NG = d (f_0 + f_{d-1}) - f_{0,d-1}, the corank of J and dim ker J minus the dimension of
the span of these directions.
"""

from sage.all import QQ, Polyhedron, matrix, vector, identity_matrix, ZZ  # noqa: F401


def homogeneous_data(P):
    """Vertices and facet functionals of a full-dimensional Sage polyhedron, in
    homogeneous coordinates, plus the vertex-facet incidences."""
    assert P.is_compact() and P.is_full_dimensional(), "need a full-dimensional polytope"
    V = [vector(QQ, list(v.vector()) + [1]) for v in P.vertex_generator()]
    H = []
    for ineq in P.inequality_generator():
        b, *a = list(ineq.vector())         # Sage: b + a.x >= 0
        H.append(vector(QQ, a + [b]))
    inc = [(i, j) for j in range(len(H)) for i in range(len(V)) if H[j] * V[i] == 0]
    return V, H, inc


def jacobian(V, H, inc):
    d1 = len(V[0])
    nV, nH = len(V), len(H)
    ncols = (nV + nH) * d1
    rows = {}
    for r, (i, j) in enumerate(inc):
        for k in range(d1):
            rows[(r, i * d1 + k)] = H[j][k]                 # d/dv_i <h_j, v_i>
            rows[(r, (nV + j) * d1 + k)] = V[i][k]          # d/dh_j <h_j, v_i>
    return matrix(QQ, len(inc), ncols, rows, sparse=True)


def gauge(V, H):
    d1 = len(V[0])
    nV, nH = len(V), len(H)
    ncols = (nV + nH) * d1
    gens = []
    for i in range(nV):                                     # rescale v_i
        g = {i * d1 + k: V[i][k] for k in range(d1)}
        gens.append(g)
    for j in range(nH):                                     # rescale h_j
        g = {(nV + j) * d1 + k: H[j][k] for k in range(d1)}
        gens.append(g)
    for a in range(d1):                                     # gl(d+1): E = e_a e_b^T
        for b in range(d1):
            g = {}
            for i in range(nV):                             # E v  -> row a gets v[b]
                if V[i][b] != 0:
                    g[i * d1 + a] = V[i][b]
            for j in range(nH):                             # -E^T h -> row b gets -h[a]
                if H[j][a] != 0:
                    g[(nV + j) * d1 + b] = g.get((nV + j) * d1 + b, 0) - H[j][a]
            gens.append(g)
    M = matrix(QQ, len(gens), ncols, {(r, c): x for r, g in enumerate(gens) for c, x in g.items()}, sparse=True)
    return M


def analyze(P, check_gauge=True):
    """Return a dict with f-vector, NG count, kernel dim, gauge dim and moduli."""
    P = Polyhedron(vertices=[list(v) for v in P.vertices()], base_ring=QQ) if P.base_ring() != QQ else P
    d = P.dim()
    V, H, inc = homogeneous_data(P)
    J = jacobian(V, H, inc)
    G = gauge(V, H)
    if check_gauge:
        assert (J * G.transpose()).is_zero(), "gauge directions must be tangent"
    rank = J.rank()
    ker = J.ncols() - rank
    g = G.rank()
    f = P.f_vector()
    NG = d * (len(V) + len(H)) - len(inc)
    return dict(
        dim=d,
        f=tuple(f[1:-1]),
        f0_facets=len(inc),
        NG=NG,
        NG_moduli=NG - d * (d + 2),
        ker=ker,
        gauge=g,
        moduli=ker - g,
        corank=len(inc) - rank,   # 0 <=> incidence equations independent (smooth point, dim = NG)
    )
