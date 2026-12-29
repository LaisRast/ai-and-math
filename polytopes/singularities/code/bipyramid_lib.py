# Small exact library for bipyramid_K.py (independent of peeler.py).
from sage.all import QQ, ZZ, matrix, vector, Polyhedron, Graph, identity_matrix
import random


def hull_faces(pts):
    """faces of conv(pts) (3-dim) as sorted tuples of indices into pts; asserts all pts are vertices"""
    P = Polyhedron(vertices=pts, base_ring=QQ)
    assert P.dim() == len(pts[0])
    assert P.n_vertices() == len(pts), "not all points are vertices"
    V = [tuple(p) for p in pts]
    faces = []
    for F in P.facets():
        faces.append(tuple(sorted(V.index(tuple(v.vector())) for v in F.vertices())))
    return sorted(faces)


def inc_graph(faces, n):
    G = Graph()
    for i in range(n):
        G.add_vertex(('v', i))
    for j, F in enumerate(faces):
        for i in F:
            G.add_edge(('v', i), ('f', j))
    return G


def iso(faces1, faces2, n):
    """isomorphism of labelled face lists: returns vertex map faces1 -> faces2 or None"""
    G1, G2 = inc_graph(faces1, n), inc_graph(faces2, n)
    part1 = [[('v', i) for i in range(n)], [('f', j) for j in range(len(faces1))]]
    part2 = [[('v', i) for i in range(n)], [('f', j) for j in range(len(faces2))]]
    # force vertices to vertices by a colour trick: add a pendant structure
    H1, H2 = G1.copy(), G2.copy()
    for i in range(n):
        H1.add_edge(('v', i), 'V'); H2.add_edge(('v', i), 'V')
    for j in range(len(faces1)):
        H1.add_edge(('f', j), 'F'); H2.add_edge(('f', j), 'F')
    H1.add_edge('V', 'tag'); H2.add_edge('V', 'tag')
    ok, m = H1.is_isomorphic(H2, certificate=True)
    if not ok:
        return None
    if m['V'] != 'V':
        return None
    return {i: m[('v', i)][1] for i in range(n)}


def lifting_matrix(pts, faces):
    """rows: affine dependencies of the vertices of each face (|F|-3 rows per face). Lambda = kernel."""
    n = len(pts)
    rows = []
    for F in faces:
        if len(F) <= 3:
            continue
        A = matrix(QQ, [list(pts[i]) + [1] for i in F])   # |F| x 4, rank 3
        assert A.rank() == 3
        for dep in A.left_kernel().basis():
            r = [0] * n
            for k, i in enumerate(F):
                r[i] = dep[k]
            rows.append(r)
    return matrix(QQ, rows) if rows else matrix(QQ, 0, n)


def dim_Lambda(pts, faces):
    M = lifting_matrix(pts, faces)
    return len(pts) - M.rank()


def nonflat_lifting(pts, faces):
    """a z in Lambda not in Aff (None if Lambda = Aff)"""
    M = lifting_matrix(pts, faces)
    K = M.right_kernel()
    Aff = matrix(QQ, [list(p) + [1] for p in pts]).transpose().row_space()
    for b in K.basis():
        if b not in Aff:
            return b
    return None


def perturb(pts, faces, scale, seed):
    """exact rational realization near pts with the same planar faces (tower with <= 3 earlier neighbours)"""
    rnd = random.Random(seed)
    n = len(pts)
    nodes = [('v', i) for i in range(n)] + [('f', j) for j in range(len(faces))]
    vec = {}
    for i in range(n):
        vec[('v', i)] = vector(QQ, list(pts[i]) + [1])
    for j, F in enumerate(faces):
        A = matrix(QQ, [list(pts[i]) + [1] for i in F])
        ker = A.right_kernel().basis()
        assert len(ker) == 1
        vec[('f', j)] = ker[0]
    nb = {x: set() for x in nodes}
    for j, F in enumerate(faces):
        for i in F:
            nb[('v', i)].add(('f', j)); nb[('f', j)].add(('v', i))
    remaining = set(nodes)
    order = []
    while remaining:
        cand = [x for x in sorted(remaining) if len(nb[x] & remaining) <= 3]
        assert cand, "stuck"
        x = cand[0]
        order.append(x); remaining.discard(x)
    order.reverse()
    new = {}
    for x in order:
        earlier = [new[y] for y in nb[x] if y in new]
        v = vec[x] + vector(QQ, [QQ(rnd.randint(-1000, 1000)) / 1000 * scale for _ in range(4)])
        if earlier:
            A = matrix(QQ, earlier)
            assert A.rank() == len(earlier)
            N = matrix(QQ, A.right_kernel().basis())
            c = (N * N.transpose()).solve_right(N * v)
            v = N.transpose() * c
        new[x] = v
    out = []
    for i in range(n):
        v = new[('v', i)]
        out.append(tuple(v[k] / v[3] for k in range(3)))
    return out


def bipyramid(pts3, z, apex_c, h=1):
    """vertices in R^4: (x_i, z_i), (c, +h), (c, -h); translated so that the centroid of all is 0"""
    W = [vector(QQ, list(p) + [zi]) for p, zi in zip(pts3, z)]
    W.append(vector(QQ, list(apex_c) + [h]))
    W.append(vector(QQ, list(apex_c) + [-h]))
    c = sum(W) / len(W)
    return [w - c for w in W]


def bipyr_facets(faces, n):
    return [tuple(sorted(list(F) + [n])) for F in faces] + [tuple(sorted(list(F) + [n + 1])) for F in faces]


def check_polytope(W, facets):
    """True iff conv(W) has exactly the given facets (vertex index sets) and all W are vertices"""
    P = Polyhedron(vertices=[list(w) for w in W], base_ring=QQ)
    if P.n_vertices() != len(W) or P.dim() != len(W[0]):
        return False, P
    V = [tuple(w) for w in W]
    got = sorted(tuple(sorted(V.index(tuple(v.vector())) for v in F.vertices())) for F in P.facets())
    return got == sorted(facets), P


def jacobian(W, facets):
    """Jacobian of w_i . b_j = 1 (incident pairs) in the variables (w, b); returns (J, residual check)"""
    d = len(W[0])
    nv, nf = len(W), len(facets)
    B = []
    for F in facets:
        A = matrix(QQ, [list(W[i]) for i in F])
        assert A.rank() == d, "facet vertices do not span a hyperplane off the origin"
        b = A.solve_right(vector(QQ, [1] * len(F)))
        B.append(b)
    rows = []
    for j, F in enumerate(facets):
        for i in F:
            r = [0] * (d * (nv + nf))
            for k in range(d):
                r[d * i + k] = B[j][k]
                r[d * (nv + j) + k] = W[i][k]
            rows.append(r)
    # strict inequalities for non-incident pairs
    for j, F in enumerate(facets):
        for i in range(nv):
            if i not in F:
                assert W[i] * B[j] < 1
    return matrix(QQ, rows)


def kerdim(W, facets):
    J = jacobian(W, facets)
    return J.ncols() - J.rank(), J.nrows(), J.rank()
