# Section 6.4 and Theorem 6.8: P_a, P_b from the Gale diagrams G_a, G_b. Exact.
# usage: python3 six_polytopes.py [a|b] [ideal]
import sys, itertools
from sage.all import QQ, ZZ, GF, matrix, vector, Polyhedron, MixedIntegerLinearProgram, PolynomialRing, Graph, prod

NAMES = 'abcdefg'
PT = {'a': (0,0,1), 'b': (0,1,-1), 'c': (0,1,0), 'd': (1,0,0), 'e': (1,0,1), 'f': (1,1,0), 'g': (1,1,1)}
SIGNS = {'a': ['a+','a-','b+','c+','c-','d+','e+','e-','f-','g+'],
         'b': ['a+','b+','b-','c-','d+','d-','e-','f+','g+','g-']}
which = sys.argv[1] if len(sys.argv) > 1 else 'a'
lab = SIGNS[which]
G = [vector(QQ, PT[l[0]]) * (1 if l[1] == '+' else -1) for l in lab]
n = len(G)
print("P_" + which, "Gale vectors:", list(zip(lab, G)))

def pos_dep(S):
    """positive dependency of the vectors indexed by S if it is unique up to scale and positive, else None"""
    A = matrix(QQ, [G[i] for i in S])
    K = A.left_kernel()
    if K.dimension() != 1:
        return None
    v = K.basis()[0]
    if all(c > 0 for c in v):
        return v
    if all(c < 0 for c in v):
        return -v
    return None

# positive circuits = minimal sets with 0 in the relative interior of the hull
circ = {}
for k in (2, 3, 4):
    for S in itertools.combinations(range(n), k):
        if any(set(C) <= set(S) for C in circ):
            continue
        v = pos_dep(S)
        if v is not None:
            circ[S] = v
by = {k: [C for C in circ if len(C) == k] for k in (2, 3, 4)}
print("positive circuits: sizes", {k: len(v) for k, v in by.items()}, "total", len(circ))
for k in (2, 3, 4):
    print("  size", k, ":", [''.join(lab[i] + ' ' for i in C).strip() for C in by[k]])
# every vector in a positive circuit; (G3): every open half-space contains >= 2 vectors <=> deleting any vector
# leaves a positively spanning configuration <=> ... checked via the polytope below.
# a positive combination summing to zero:
lam = sum((vector(QQ, [circ[C][C.index(i)] if i in C else 0 for i in range(n)]) for C in circ), vector(QQ, [0] * n))
assert all(c > 0 for c in lam) and sum(lam[i] * G[i] for i in range(n)) == 0
Gs = matrix(QQ, [lam[i] * G[i] for i in range(n)])          # n x 3, rows sum to 0
# Gale dual: rows of V = points in R^6 with (1, V)^T Gs = 0
K = Gs.left_kernel()                                         # dim 7, contains (1,...,1)
assert K.dimension() == n - 3 and vector(QQ, [1] * n) in K
B = [vector(QQ, [1] * n)] + [b for b in K.basis()]
B = matrix(QQ, B).row_space().basis_matrix()
# coordinates: choose a basis of K starting with 1
M = matrix(QQ, [[1] * n] + list(K.basis_matrix().rows()))
piv = M.pivot_rows()
M = M.matrix_from_rows(piv)
assert M.nrows() == n - 3 and M.row(0) == vector(QQ, [1] * n)
V = M.matrix_from_rows(range(1, n - 3)).transpose()         # n x 6
P = Polyhedron(vertices=V.rows(), base_ring=QQ)
print("polytope: dim", P.dim(), "vertices", P.n_vertices(), "f-vector", P.f_vector()[1:-1])
idx = {tuple(r): i for i, r in enumerate(V.rows())}
cof = sorted(tuple(sorted(set(range(n)) - set(idx[tuple(v.vector())] for v in F.vertices()))) for F in P.facets())
print("cofacets of the polytope == positive circuits of the Gale diagram:", cof == sorted(circ))
t2, t3 = len(by[2]), len(by[3])
d = 6
NGmd = 2 * n - 8 - t3 - 2 * t2
print(f"t2={t2}, t3={t3}, NG - d(d+2) = {NGmd}")

# hand proof data: the 6 lines, and connectivity of the vectors through the circuits of size 2 and 3
lines = sorted(set(''.join(sorted(set(lab[i][0] for i in C))) for C in by[3]))
print("collinear triples given by 3-circuits:", lines)
pairs = sorted(''.join(sorted(set(lab[i][0] for i in C))) for C in by[2])
print("opposite pairs:", pairs)
H = Graph()
H.add_vertices(range(n))
for C in by[2] + by[3]:
    for i, j in itertools.combinations(C, 2):
        H.add_edge(i, j)
print("graph on the 10 vectors (joined if in a common circuit of size <= 3) connected:", H.is_connected())
# all collinear triples of the 7 points (the matroid)
allcol = [''.join(t) for t in itertools.combinations(NAMES, 3) if matrix(QQ, [PT[x] for x in t]).det() == 0]
print("all collinear triples among the 7 points:", allcol, "| b,d,g collinear:", 'bdg' in allcol)

# slack matrix: rows = vertices, columns = cofacets; entry = coefficient of the positive circuit
cols = sorted(circ)
S = matrix(QQ, n, len(cols), lambda i, j: circ[cols[j]][cols[j].index(i)] if i in cols[j] else 0)
# compare with the geometric slack matrix of P
Sg = matrix(QQ, n, len(cols))
for j, C in enumerate(cols):
    F = [f for f in P.facets() if tuple(sorted(set(range(n)) - set(idx[tuple(v.vector())] for v in f.vertices()))) == C][0]
    h = F.ambient_Hrepresentation()[0]
    for i in range(n):
        Sg[i, j] = h.A() * V.row(i) + h.b()
# S and Sg agree up to row and column scaling: test via rank of S with rows scaled by 1/lam
Srow = matrix(QQ, n, len(cols), lambda i, j: S[i, j] * lam[i])
print("rank geometric slack matrix:", Sg.rank(), "; rank circuit matrix (rows scaled by lam):", Srow.rank(),
      "; same support:", all((Sg[i, j] == 0) == (S[i, j] == 0) for i in range(n) for j in range(len(cols))))
S1 = matrix(QQ, n, len(cols), lambda i, j: 1 if Sg[i, j] != 0 else 0)
print("rank S_P(1) over Q:", S1.rank(), "; mod 2,3,5,7:", [S1.change_ring(GF(p)).rank() for p in (2, 3, 5, 7)], "; d+1 =", d + 1)
print("number of non-zero entries:", sum(1 for x in Sg.list() if x != 0))

# scale to 1 on a spanning tree of the non-incidence graph
NI = Graph()
for i in range(n):
    for j in range(len(cols)):
        if Sg[i, j] != 0:
            NI.add_edge(('r', i), ('c', j))
assert NI.is_connected()
T = NI.min_spanning_tree(by_weight=False)
T = Graph([(u, v) for u, v, _ in T])
scale = {('r', 0): QQ(1)}
stack = [('r', 0)]
while stack:
    u = stack.pop()
    for w in T.neighbors(u):
        if w not in scale:
            r, c = (u, w) if u[0] == 'r' else (w, u)
            # want scale[r]*scale[c]*Sg[r,c] = 1
            scale[w] = 1 / (scale[u] * Sg[r[1], c[1]])
            stack.append(w)
Sn = matrix(QQ, n, len(cols), lambda i, j: scale[('r', i)] * scale[('c', j)] * Sg[i, j])
tree = set((u[1], v[1]) if u[0] == 'r' else (v[1], u[1]) for u, v in T.edges(labels=False))
free = [(i, j) for i in range(n) for j in range(len(cols)) if Sg[i, j] != 0 and (i, j) not in tree]
vals = [Sn[i, j] for (i, j) in free]
print("tree edges:", len(tree), "free entries:", len(free), "values:", sorted(vals))
print("entries != 1:", [(lab[i], [lab[t] for t in cols[j]], Sn[i, j]) for (i, j) in free if Sn[i, j] != 1])

if 'ideal' in sys.argv:
    # triangular (d+1)x(d+1) submatrix: rows r_1..r_7, columns c_1..c_7 with S[r_i,c_i] != 0, S[r_i,c_j] = 0 for j > i
    supp = [[Sg[i, j] != 0 for j in range(len(cols))] for i in range(n)]
    def search(rows, cs):
        if len(rows) == d + 1:
            return rows, cs
        for j in range(len(cols)):
            if j in cs:
                continue
            # new column j must vanish on all earlier rows
            if any(supp[r][j] for r in rows):
                continue
            for i in range(n):
                if i in rows or not supp[i][j]:
                    continue
                res = search(rows + [i], cs + [j])
                if res:
                    return res
        return None
    rows, cs = search([], [])
    print("triangular minor: rows", rows, "cols", cs)
    names = ['x%d_%d' % (i, j) for (i, j) in free]
    R = PolynomialRing(QQ, names, order='degrevlex')
    var = {f: R.gen(k) for k, f in enumerate(free)}
    X = matrix(R, n, len(cols), lambda i, j: (var[(i, j)] if (i, j) in var else (R(1) if (i, j) in tree else R(0))))
    tri = X.matrix_from_rows_and_columns(rows, cs)
    print("the 7-minor is the monomial:", tri.det().factor())
    gens = []
    for i in range(n):
        if i in rows:
            continue
        for j in range(len(cols)):
            if j in cs:
                continue
            gens.append(X.matrix_from_rows_and_columns(rows + [i], cs + [j]).det())
    print("bordering 8-minors:", len(gens), "degrees", sorted(g.degree() for g in gens))
    pt = {var[f]: Sn[f[0], f[1]] for f in free}
    print("all vanish at the scaled slack matrix:", all(g.subs(pt) == 0 for g in gens))
    I = R.ideal(gens)
    sys.stdout.flush()
    Isat = I
    for x in R.gens():
        Isat, _ = Isat.saturation(x)
    target = R.ideal([var[f] - Sn[f[0], f[1]] for f in free])
    print("saturation of the slice ideal == ideal of the point:", Isat == target)
    if Isat != target:
        print("   dim", Isat.dimension(), "gens", Isat.gens()[:10])
