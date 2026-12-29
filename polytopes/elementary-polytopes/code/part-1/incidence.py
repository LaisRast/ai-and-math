"""
Helper library (4-polytopes, exact over QQ with Sage) for stresses_db.py, stress_map_rank.py.

data(pts)        -> dict with vertices, facets (vertex index sets), f-vector, g2, NG
corank(pts)      -> exact corank c of the incidence Jacobian (= number of incidence stresses)
stresses(pts)    -> basis of the incidence stress space, as dicts {(i, j): omega_ij}
"""


def g2_from(f0, f3, f03):
    return f03 - 3 * (f0 + f3) + 10


# ----------------------------------------------------------------------------- exact
def data(pts):
    from sage.all import QQ, Polyhedron, vector
    P = Polyhedron(vertices=[[QQ(x) for x in p] for p in pts], base_ring=QQ)
    assert P.dim() == 4
    V = [vector(QQ, list(v.vector()) + [1]) for v in P.vertex_generator()]
    H = []
    for ineq in P.inequality_generator():
        b, *a = list(ineq.vector())
        H.append(vector(QQ, a + [b]))
    inc = [(i, j) for j in range(len(H)) for i in range(len(V)) if H[j] * V[i] == 0]
    facets = [frozenset(i for i in range(len(V)) if H[j] * V[i] == 0) for j in range(len(H))]
    f = tuple(P.f_vector()[1:-1])
    f03 = len(inc)
    return dict(P=P, V=V, H=H, inc=inc, facets=facets, f=f, f03=f03,
                g2=g2_from(f[0], f[3], f03), NG=4 * (f[0] + f[3]) - f03)


def stress_matrix(V, H, inc):
    """Matrix whose kernel (acting on omega in QQ^inc) is the incidence stress space:
    sum_j omega_ij H_j = 0 for each i,  sum_i omega_ij V_i = 0 for each j (homogeneous
    model; same kernel as the centered model)."""
    from sage.all import QQ, matrix
    nV, nH = len(V), len(H)
    ent = {}
    for c, (i, j) in enumerate(inc):
        for k in range(5):
            if H[j][k] != 0:
                ent[(5 * i + k, c)] = H[j][k]
            if V[i][k] != 0:
                ent[(5 * (nV + j) + k, c)] = V[i][k]
    return matrix(QQ, 5 * (nV + nH), len(inc), ent, sparse=True)


def corank(pts=None, D=None):
    D = D or data(pts)
    A = stress_matrix(D["V"], D["H"], D["inc"])
    return len(D["inc"]) - A.rank()


def stresses(pts=None, D=None):
    D = D or data(pts)
    A = stress_matrix(D["V"], D["H"], D["inc"])
    K = A.right_kernel().basis()
    return [{D["inc"][c]: k[c] for c in range(len(D["inc"])) if k[c] != 0} for k in K]
