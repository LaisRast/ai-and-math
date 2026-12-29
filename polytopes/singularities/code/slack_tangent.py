"""Slack matrices and Zariski tangent spaces: A = Theorem 6.1 (dimension 201), B = Theorem 5.1 (dimension 363, rank 26 of
the planar collinearity conditions).  python3 slack_tangent.py A|B
 1. slack matrix from the positive circuits; rank
 2. Zariski tangent space of the scheme of (d+2)-minors at s, computed DIRECTLY as
    L cap T_S D = { Sdot supported on supp(s) : G^T Sdot K = 0 },  K = right kernel of S
    (no elimination, no use of the Gale-side reasoning)
 3. Gale-side Jacobian of the 3-cofacet determinants
 4. vertex coordinates (Gale dual), convex hull by ppl, facets compared with the cofacets."""
import sys, os, itertools
from sage.all import QQ, ZZ, matrix, vector, Polyhedron, GF, identity_matrix
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gale_lib import load, positive_circuits, cross, dot

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
which = sys.argv[1]
D = load(os.path.join(ROOT, 'nonradical-d12.json' if which == 'A' else 'acnode-d14.json'))
G = [tuple(v) for v in D['gale']]
n = len(G); d = n-4
PC = positive_circuits(G)
f = len(PC)
S = matrix(QQ, n, f, sparse=True)
for j, (c, co) in enumerate(PC):
    for i, xx in zip(c, co):
        S[i, j] = QQ(xx.numerator)/QQ(xx.denominator)
Gm = matrix(QQ, G)
assert (Gm.transpose()*S).is_zero()
print('slack matrix %d x %d, rank %d (d+1 = %d), all entries >= 0, zero pattern = incidences' % (n, f, S.rank(), d+1))
# --- 2. tangent space, direct
K = S.right_kernel_matrix().transpose()          # f x (f-d-1)
assert (S*K).is_zero() and K.rank() == f-d-1
var = {}
for j, (c, co) in enumerate(PC):
    for i in c:
        var[(i, j)] = len(var)
rows = {}
eqs = matrix(QQ, 3*K.ncols(), len(var), sparse=True)
for k in range(K.ncols()):
    for j in range(f):
        kj = K[j, k]
        if kj == 0:
            continue
        for i in PC[j][0]:
            for a in range(3):
                eqs[3*k+a, var[(i, j)]] += G[i][a]*kj
r = eqs.rank()
tdim = len(var)-r
print('tangent space of the minors scheme at s: %d variables, %d equations, rank %d, dimension %d'
      % (len(var), eqs.nrows(), r, tdim))
print('   v + f - 1 = %d ; tangent - (v+f-1) = %d' % (n+f-1, tdim-(n+f-1)))
# --- 3. Gale side
three = [c for c, _ in PC if len(c) == 3]
J = matrix(QQ, len(three), 3*n)
for e, (a, b, c) in enumerate(three):
    for (p, q, rr) in ((a, b, c), (b, c, a), (c, a, b)):
        cr = cross(G[q], G[rr])       # d det / d g_p = g_q x g_r
        for t in range(3):
            J[e, 3*p+t] = cr[t]
print('Gale side: %d equations det(g_i,g_j,g_k) in %d variables, rank %d, kernel %d' % (len(three), 3*n, J.rank(), 3*n-J.rank()))
# trivial motions: gl_3 and scalings
triv = []
for a in range(3):
    for b in range(3):
        v = [0]*(3*n)
        for i in range(n):
            v[3*i+a] = G[i][b]
        triv.append(v)
for i in range(n):
    v = [0]*(3*n)
    for t in range(3):
        v[3*i+t] = G[i][t]
    triv.append(v)
T = matrix(QQ, triv)
assert (J*T.transpose()).is_zero()
print('   trivial motions (gl_3 + scalings): rank %d ; moduli of the Gale scheme tangent = %d' % (T.rank(), 3*n-J.rank()-T.rank()))
if which == 'A':
    core = [tuple(p) for p in D['points']]
    forced = D['forced']
    eq = []
    for l in forced:
        for k in range(2, len(l)):
            a, b, c = l[0], l[1], l[k]
            row = [0]*39
            for (p, q, rr) in ((a, b, c), (b, c, a), (c, a, b)):
                cr = cross(core[q], core[rr])
                for t in range(3):
                    row[3*p+t] = cr[t]
            eq.append(row)
    Jc = matrix(QQ, eq)
    print('core K13: %d collinearity conditions, rank %d; flexes modulo gl_3 and scalings: %d; stresses: %d'
          % (Jc.nrows(), Jc.rank(), 39-Jc.rank()-(9+13-1), Jc.nrows()-Jc.rank()))
# --- 4. polytope
mu = [QQ(0)]*n
for c, co in PC:
    for i, xx in zip(c, co):
        mu[i] += QQ(xx.numerator)/QQ(xx.denominator)
Gs = matrix(QQ, [[mu[i]*G[i][t] for t in range(3)] for i in range(n)])
assert sum(Gs.rows()).is_zero()
Ker = Gs.left_kernel()                      # dim n-3, contains (1,...,1)
assert vector(QQ, [1]*n) in Ker
B = Ker.basis_matrix()                      # (n-3) x n
# choose coordinates: complete (1,..,1) to a basis of Ker; points = columns of the other d rows
Bz = matrix(ZZ, [r*r.denominator() for r in B.rows()]).saturation().LLL()
rowsB = [r for r in Bz.rows()]
M = matrix(QQ, [[1]*n]+rowsB)
piv = M.pivot_rows()
assert piv[0] == 0 and len(piv) == d+1
V = M.matrix_from_rows(piv[1:]).transpose()   # n x d
P = Polyhedron(vertices=V.rows(), base_ring=QQ, backend='ppl')
print('polytope from the Gale dual: dim %d, vertices %d, facets %d' % (P.dim(), P.n_vertices(), P.n_facets()))
vl = [tuple(v) for v in V.rows()]
fac = set()
for F in P.Hrepresentation():
    on = frozenset(i for i in range(n) if F.eval(vector(QQ, vl[i])) == 0)
    fac.add(frozenset(range(n))-on)
print('   cofacets of the hull == positive circuits of G:', fac == set(frozenset(c) for c, _ in PC))
print('   integer vertex coordinates (rows = vertices):')
Vz = V
for i in range(n):
    print('   v%-2d' % i, list(Vz[i]))
