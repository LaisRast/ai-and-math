"""Proposition 3.10 and Section 3.5: bipyramids over 3-polytopes with f_0 = f_2 = n <= 8.   Exact / combinatorial.
  python3 bipyramids_8.py census     enumeration (nauty geng + planarity + 3-connectivity), own flag peeling of bipyr(T),
                           C_1 test, 3-belts, separating triangles, identification of the special types
  python3 bipyramids_8.py gyro       gyrobifastigium coordinates, the bent realization, ranks of J, D_4 = bipyr(T_4), K
"""
import sys, itertools, random
from sage.all import QQ, Polyhedron, matrix, vector, Graph, graphs

mode = sys.argv[1] if len(sys.argv) > 1 else 'gyro'


def canon(faces, n):
    """canonical form of the vertex-face incidence graph (vertices and faces as two colour classes)"""
    G = Graph()
    G.add_vertices([('v', i) for i in range(n)] + [('f', j) for j in range(len(faces))])
    for j, f in enumerate(faces):
        for i in f:
            G.add_edge(('v', i), ('f', j))
    part = [[('v', i) for i in range(n)], [('f', j) for j in range(len(faces))]]
    return G.canonical_label(partition=part).graph6_string()


def faces_of_points(pts):
    P = Polyhedron(vertices=pts, base_ring=QQ)
    assert P.n_vertices() == len(pts)
    idx = {tuple(p): i for i, p in enumerate(pts)}
    return sorted(sorted(idx[tuple(v.vector())] for v in F.vertices()) for F in P.facets())


GYRO = [(1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0), (1, 0, 1), (-1, 0, 1), (0, 1, -1), (0, -1, -1)]
T4 = [(0, a, b) for a in (1, -1) for b in (2, -2)] + [(a, 0, b) for a in (1, -1) for b in (1, -1)]
K1 = [(-1, -1, 0), (-1, 1, 0), (0, -1, 0), (0, 1, 0), (0, 0, -1), (0, 0, 1), (1, 0, -1), (1, 0, 1)]
K2 = [(0, 1, 2), (0, -1, 2), (0, 1, -1), (0, -1, -1), (1, 0, 1), (-1, 0, 1), (1, 0, -2), (-1, 0, -2)]


def Tm_faces(m):
    def cap(o):
        s = lambda i: o + i - 1
        return [[0, 1, s(1)]] + [[i, i + 1, s(i + 1), s(i)] for i in range(1, m - 2)] + [[m - 2, m - 1, s(m - 2)]] \
               + [[m - 1, 0] + [s(i) for i in range(1, m - 1)]]
    return cap(m) + cap(2 * m - 2)


SPECIAL = {'gyrobifastigium (G)': canon(faces_of_points(GYRO), 8),
           'two prisms edge to edge (T_4)': canon(faces_of_points(T4), 8),
           'cube with crossing diagonals (K)': canon(faces_of_points(K1), 8)}


# ---------------- bipyramid: incidences, flag peeling ----------------
def bipyr(faces, n):
    facets = [frozenset(f) | {a} for f in faces for a in (n, n + 1)]
    return n + 2, facets


def peel(nv, facets, removed=()):
    """greedy flag peeling of the vertex-facet incidence graph minus the incidences in `removed`.
    Returns the set of nodes that cannot be removed (empty = peelable)."""
    allv = frozenset(range(nv))

    def span(S):               # smallest face containing the vertex set S
        r = allv
        for F in facets:
            if S <= F:
                r = r & F
        return r

    def vindep(Nset):          # vertices of one facet
        Nset = frozenset(Nset)
        if len(Nset) <= 3:
            return True
        return any(u not in span(Nset - {u}) and vindep(Nset - {u}) for u in Nset)

    def findep(Fs):            # facets through one vertex (indices)
        Fs = frozenset(Fs)
        if len(Fs) <= 3:
            return True
        for u in Fs:
            meet = allv
            for j in Fs - {u}:
                meet = meet & facets[j]
            if not meet <= facets[u] and findep(Fs - {u}):
                return True
        return False

    rem = set(removed)
    nbV = {i: {j for j, F in enumerate(facets) if i in F and (i, j) not in rem} for i in range(nv)}
    nbF = {j: {i for i in F if (i, j) not in rem} for j, F in enumerate(facets)}
    alive = {('v', i) for i in range(nv)} | {('f', j) for j in range(len(facets))}
    changed = True
    while changed:
        changed = False
        for node in sorted(alive):
            kind, k = node
            if kind == 'v':
                ok = findep(nbV[k])
            else:
                ok = vindep(nbF[k])
            if ok:
                alive.discard(node); changed = True
                if kind == 'v':
                    for j in nbV[k]:
                        nbF[j].discard(k)
                    nbV[k] = set()
                else:
                    for i in nbF[k]:
                        nbV[i].discard(k)
                    nbF[k] = set()
    return alive


def three_belt(faces):
    for A, B, C in itertools.combinations(faces, 3):
        e1, e2, e3 = set(A) & set(B), set(B) & set(C), set(A) & set(C)
        if len(e1) == 2 and len(e2) == 2 and len(e3) == 2 and not (e1 & e2 or e2 & e3 or e1 & e3):
            return True
    return False


def sep_triangle(G, faces):
    fs = {frozenset(f) for f in faces}
    return any(G.has_edge(a, b) and G.has_edge(b, c) and G.has_edge(a, c) and frozenset((a, b, c)) not in fs
               for a, b, c in itertools.combinations(G.vertices(sort=True), 3))


if mode == 'census':
    for n in range(4, 9):
        e = 2 * n - 2
        types = []
        for G in graphs.nauty_geng(f"{n} {e}:{e} -c -d3"):
            if G.vertex_connectivity() < 3 or not G.is_planar(set_embedding=True):
                continue
            faces = [sorted(set(u for u, v in f)) for f in G.faces()]
            assert len(faces) == n
            types.append((G, faces))
        res = {'peelable': 0, 'C1 only': 0, 'neither': 0}
        print(f"n = {n}: {len(types)} types with f = ({n},{e},{n})")
        for G, faces in types:
            nv, facets = bipyr(faces, n)
            core = peel(nv, facets)
            if not core:
                res['peelable'] += 1
                continue
            incs = [(i, j) for j, F in enumerate(facets) for i in F]
            good = [x for x in incs if not peel(nv, facets, removed=(x,))]
            key = canon(faces, n)
            name = [k for k, v in SPECIAL.items() if v == key]
            res['C1 only' if good else 'neither'] += 1
            print(f"   not peelable: {G.graph6_string():8s} faces {sorted(len(f) for f in faces)}  core {len(core)} nodes; "
                  f"single incidences whose removal makes it peelable: {len(good)} of {len(incs)}; "
                  f"3-belt: {three_belt(faces)}; separating triangle: {sep_triangle(G, faces)}; {name[0] if name else ''}", flush=True)
        print("  ", res, flush=True)
    sys.exit()

# ---------------- gyro mode ----------------
print("faces:  gyrobifastigium", faces_of_points(GYRO))
print("isomorphism classes: face list of T_m for m = 4 == T_4:", canon(Tm_faces(4), 8) == SPECIAL['two prisms edge to edge (T_4)'],
      "; == G:", canon(Tm_faces(4), 8) == SPECIAL['gyrobifastigium (G)'],
      "; == K:", canon(Tm_faces(4), 8) == SPECIAL['cube with crossing diagonals (K)'],
      "; two coordinate sets of K agree:", canon(faces_of_points(K2), 8) == SPECIAL['cube with crossing diagonals (K)'],
      "; three types pairwise different:", len(set(SPECIAL.values())) == 3)


def check4(name, w, base_faces):
    """w: 10 points of R^4 (8 base vertices, then two apexes). facets must be the pyramids over base_faces"""
    P = Polyhedron(vertices=w, base_ring=QQ)
    idx = {tuple(v): i for i, v in enumerate(w)}
    fac = sorted(sorted(idx[tuple(v.vector())] for v in F.vertices()) for F in P.facets())
    FAC = sorted(sorted(f + [a]) for f in base_faces for a in (8, 9))
    ok = P.n_vertices() == 10 and fac == FAC
    rkT = matrix(QQ, [list(w[k]) + [1] for k in range(8)]).rank()
    line = f"  {name:34s} f = {tuple(P.f_vector()[1:-1])}; facets = pyramids over the faces of T: {ok}; base in a hyperplane: {rkT == 4}"
    if ok:
        c = sum((vector(QQ, v) for v in w), vector(QQ, [0] * 4)) / 10
        ww = [vector(QQ, v) - c for v in w]
        rows = []
        N = 4 * 26
        for j, F in enumerate(FAC):
            sub = matrix(QQ, [ww[i] for i in F])
            b = sub.solve_right(vector(QQ, [1] * len(F)))
            for i in F:
                r = [QQ(0)] * N; r[4 * i:4 * i + 4] = list(b); r[40 + 4 * j:40 + 4 * j + 4] = list(ww[i]); rows.append(r)
        Jm = matrix(QQ, rows)
        line += f"; equations {Jm.nrows()}, rank J = {Jm.rank()}, N - rank = {N - Jm.rank()}"
    print(line, flush=True)


gf = faces_of_points(GYRO)
ap = [(0, 0, 0, 1), (0, 0, 0, -1)]
check4("gyro flat (square planar)", [p + (0,) for p in GYRO] + ap, gf)
bent = [(1, 1, 0, 0), (-1, 1, 0, 0), (-1, -1, 0, 0), (1, -1, 0, 0), (1, 0, 1, 0), (-1, 0, 1, 0), (0, 1, 0, 1), (0, -1, 0, 1),
        (0, 0, 3, 3), (0, 0, -3, -3)]
check4("gyro bent, orthogonal 3-flats", bent, gf)
for t in (QQ(1) / 10, QQ(1) / 4, QQ(1) / 2, QQ(1), QQ(2)):
    w = [p + (0,) for p in GYRO[:6]] + [GYRO[6] + (t,), GYRO[7] + (t,)] + ap
    check4(f"gyro bent family t = {t}", w, gf)
# flat with skew square: move q_1 up, keep faces planar: upper quads {q1,q2,u+,u-}, {q3,q4,u+,u-}; lower {q1,q4,l+,l-}... recompute
def gyro_param(q, pu, pl, alpha, beta, e0):
    """q: 4 points of R^3; pu = (third point of plane through q0q1, third point of plane through q2q3, two parameters
    on the ridge line); same for pl with the planes through q0q3 and q1q2"""
    def pl3(a, b, c):
        u = vector(QQ, b) - vector(QQ, a); v = vector(QQ, c) - vector(QQ, a); n = u.cross_product(v); return n, n * vector(QQ, a)
    def ridge(P1, P2, xs, coord):
        out = []
        for x in xs:
            e = vector(QQ, [0, 0, 0]); e[coord] = 1
            out.append(tuple(matrix(QQ, [P1[0], P2[0], e]).solve_right(vector(QQ, [P1[1], P2[1], x]))))
        return out
    U1, U2 = pl3(q[0], q[1], pu[0]), pl3(q[2], q[3], pu[1])
    up = ridge(U1, U2, pu[2], 0)        # u_+, u_- given by their x-coordinates
    L1, L2 = pl3(q[0], q[3], pl[0]), pl3(q[1], q[2], pl[1])
    lo = ridge(L1, L2, pl[2], 1)        # l_+, l_- given by their y-coordinates
    A = lambda y: alpha[0] + alpha[1] * y[0] + alpha[2] * y[1] + alpha[3] * y[2]
    E = lambda y: e0[0] + e0[1] * y[0] + e0[2] * y[1]
    w = [tuple(y) + (A(y),) for y in list(q) + up]
    w += [tuple(y) + (A(y) + beta * (y[2] - E(y)),) for y in lo]
    return w
rnd = random.Random(3)
r = lambda: QQ(rnd.randint(-99, 99)) / 3000
pt = lambda v: tuple(c + r() for c in v)
Q0 = GYRO[:4]
base = gyro_param(Q0, ((1, 0, 1), (1, 0, 1), (1, -1)), ((0, 1, -1), (0, 1, -1), (1, -1)), [0] * 4, 0, [0] * 3)
assert [w[:3] for w in base] == GYRO, base
apx = [pt(a) for a in ap]
qs = [pt(p) for p in Q0]
pu = (pt((1, 0, 1)), pt((1, 0, 1)), (1 + r(), -1 + r())); pl = (pt((0, 1, -1)), pt((0, 1, -1)), (1 + r(), -1 + r()))
al = [r() for _ in range(4)]
check4("gyro flat, skew square (random)", gyro_param(qs, pu, pl, al, 0, [0] * 3) + apx, gf)
e0 = [r() for _ in range(3)]
qp = [(p[0], p[1], e0[0] + e0[1] * p[0] + e0[2] * p[1]) for p in qs]
check4("gyro flat, planar square (random)", gyro_param(qp, pu, pl, al, 0, e0) + apx, gf)
check4("gyro bent (random, beta = 1/17)", gyro_param(qp, pu, pl, al, QQ(1) / 17, e0) + apx, gf)
