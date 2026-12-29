"""Check of Proposition 4.6 (normal form of the tangent cone, action of -1) and, with --groebner, of the
dimension and the degree in Lemma 4.7 (c).  Uses no other program.  Input: JSON (labelled vertices W, normals B, 28 vectors
U in Q^192) written by cell24_basis.py.  Everything exact over Q.
Usage: python3 cell24_check_cone.py [FILE.json] [--groebner]   (default data/cell24-basis.json)"""
import itertools, json, sys
from sage.all import QQ, matrix, vector, PolynomialRing, GF, zero_matrix

import os
args = [a for a in sys.argv[1:] if not a.startswith("--")]
cert = json.load(open(args[0] if args else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'cell24-basis.json')))
W = [vector(QQ, [QQ(x) for x in w]) for w in cert["W"]]
B = [vector(QQ, [QQ(x) for x in b]) for b in cert["B"]]
U = matrix(QQ, [[QQ(x) for x in r] for r in cert["U"]])

# 1. the labelled configuration is the regular 24-cell
perms = set()
for a, b in itertools.combinations(range(4), 2):
    for s in (1, -1):
        for t in (1, -1):
            v = [0] * 4; v[a] = s; v[b] = t; perms.add(tuple(v))
assert set(tuple(w) for w in W) == perms and len(W) == 24
nrm = set()
for a in range(4):
    for s in (1, -1):
        v = [0] * 4; v[a] = s; nrm.add(tuple(QQ(x) for x in v))
for s in itertools.product((1, -1), repeat=4):
    nrm.add(tuple(QQ(x) / 2 for x in s))
assert set(tuple(b) for b in B) == nrm and len(B) == 24
inc = [(i, j) for i in range(24) for j in range(24) if W[i] * B[j] == 1]
assert len(inc) == 144 and all(W[i] * B[j] <= 1 for i in range(24) for j in range(24))
# every facet has 6 vertices spanning a hyperplane, every vertex in 6 facets
assert all(sum(1 for (i, j) in inc if j == j0) == 6 for j0 in range(24))
print("configuration: regular 24-cell, 144 incidences")

# 2. Jacobian
J = matrix(QQ, 144, 192)
for r, (i, j) in enumerate(inc):
    for k in range(4):
        J[r, 4 * i + k] = B[j][k]
        J[r, 96 + 4 * j + k] = W[i][k]
K = J.right_kernel().basis_matrix()
S = J.left_kernel().basis_matrix()
print("rank J =", J.rank(), " dim ker J =", K.nrows(), " stresses =", S.nrows())
assert (J.rank(), K.nrows(), S.nrows()) == (140, 52, 4)

# 3. gauge: derivative of x -> (Ax + c)/(d.x + 1) on points and on hyperplanes {b.x = 1}
def gauge_vec(a, c, d):
    out = []
    for w in W:
        out += list(a * w + c - (d * w) * w)
    for b in B:
        out += list(-a.transpose() * b + d - (b * c) * b)
    return out
rows = []
z4 = vector(QQ, 4)
for p in range(4):
    for q in range(4):
        a = matrix(QQ, 4, 4); a[p, q] = 1
        rows.append(gauge_vec(a, z4, z4))
for p in range(4):
    e = vector(QQ, [1 if k == p else 0 for k in range(4)])
    rows.append(gauge_vec(matrix(QQ, 4, 4), e, z4))
    rows.append(gauge_vec(matrix(QQ, 4, 4), z4, e))
Gau = matrix(QQ, rows)
assert Gau.rank() == 24 and (J * Gau.transpose()).is_zero()
print("gauge: 24-dimensional, inside ker J")

# 4. bilinear forms of the stresses on Q^192
def Lmat(om):
    Lm = matrix(QQ, 96, 96)
    for r, (i, j) in enumerate(inc):
        if om[r]:
            for k in range(4):
                Lm[4 * i + k, 4 * j + k] += om[r]
    return Lm
Ls = [Lmat(om) for om in S.rows()]
def bil(Lm, X, Y):      # symmetric bilinear form; Q(h) = bil(h, h)
    C = X[:, :96] * Lm * Y[:, 96:].transpose()
    D = Y[:, :96] * Lm * X[:, 96:].transpose()
    return (C + D.transpose()) / 2
assert all(bil(Lm, Gau, K).is_zero() for Lm in Ls)
print("gauge lies in the radical of Q_omega | ker J for all 4 basis stresses")
# sanity: the identity (**): Phi(x0+h) = J h + Phi_2(h) is trivially true for bilinear equations

# 5. the certificate U: 28 vectors of ker J, complement of the gauge
assert (J * U.transpose()).is_zero() and U.stack(Gau).rank() == 52
A = [bil(Lm, U, U) for Lm in Ls]
assert all(a.is_symmetric() for a in A)

# -1 acts on the 28 vectors by (X, Y, v) -> (-X, -Y, v)
nW = [next(k for k in range(24) if W[k] == -w) for w in W]; nB = [next(k for k in range(24) if B[k] == -b) for b in B]
def minus(x):
    out = [0] * 192
    for i in range(24):
        for k in range(4):
            out[4 * nW[i] + k] = -x[4 * i + k]; out[96 + 4 * nB[i] + k] = -x[96 + 4 * i + k]
    return vector(QQ, out)
assert all(minus(U[r]) == (1 if r >= 16 else -1) * U[r] for r in range(28))
print("-1 acts by (X, Y, v) -> (-X, -Y, v)")

g = [matrix(QQ, 2, 2, m) for m in ([1, -2, -1, 0], [-1, 2, -1, 0], [2, -1, 0, 1],
                                    [1, 1, 1, -1], [-2, 1, 0, 1], [-1, -1, 1, -1])]
sig = matrix(QQ, 2, 2, [1, 0, 0, -1])
R = PolynomialRing(QQ, 28, "u")
u = R.gens()
X = matrix(R, 4, 2, u[0:8]); Y = matrix(R, 4, 2, u[8:16])
F = 2 * X.transpose() * Y
for c in range(6):
    v = matrix(R, 2, 1, u[16 + 2 * c:18 + 2 * c])
    F += 2 * (g[c].change_ring(R) * v) * (sig.change_ring(R) * v).transpose()
def sym(f):
    return matrix(QQ, 28, 28, [f.derivative(a).derivative(b) / 2 for a in u for b in u])
Nab = [sym(F[a, b]) for a in range(2) for b in range(2)]
NF = matrix(QQ, [n.list() for n in Nab])
AF = matrix(QQ, [a.list() for a in A])
assert NF.rank() == 4 and AF.rank() == 4
Wm = NF.solve_left(AF)          # A_k = sum_ab Wm[k, ab] N_ab
assert Wm * NF == AF and Wm.rank() == 4
print("NORMAL FORM VERIFIED: Q_omega_k = < W_k, 2 X^t Y + sum 2 (g v)(sigma v)^t >, W_k =",
      [list(r) for r in Wm.rows()], " det of omega -> W:", Wm.det())

# 6. signature (14, 14): Descartes' rule on the characteristic polynomial (all roots real)
def signature(Mx):
    cp = Mx.charpoly()
    co = cp.list()
    zero = 0
    while co[zero] == 0:
        zero += 1
    co = co[zero:]
    def changes(cs):
        s = [x for x in cs if x != 0]
        return sum(1 for a, b in zip(s, s[1:]) if a * b < 0)
    pos = changes(co)
    neg = changes([(-1) ** k * c for k, c in enumerate(co)])
    assert pos + neg + zero == Mx.nrows()
    return (pos, neg, zero)
found = None
for tt in itertools.product((-2, -1, 0, 1, 2), repeat=4):
    Mx = sum(tt[k] * A[k] for k in range(4))
    if Mx.det() != 0:
        sg = signature(Mx)
        if sg == (14, 14, 0):
            found = tt
            break
assert found
wf = vector(QQ, found) * Wm
print("signature (14,14,0) for the stress with coordinates", found, "(own stress basis); W =", list(wf),
      " det W =", wf[0] * wf[3] - wf[1] * wf[2])
# in normal-form terms: the form <W, .> for a fixed W, independent of all bases
for Wt in ([1, 0, 0, 1], [0, 1, 1, 0], [1, 0, 0, -1], [1, 1, 0, 1], [1, 2, 3, 4], [1, 0, 0, 0], [0, 1, 0, 0]):
    Mx = sum(Wt[k] * Nab[k] for k in range(4))
    print("   W =", Wt, " signature of <W, F>:", signature(Mx))

# 7. sample points of the cone and rank of dq
def dq_rank(pt):
    p = vector(QQ, pt)
    return matrix(QQ, [n * p for n in Nab]).rank()
e = lambda idx: [1 if k in idx else 0 for k in range(28)]
for name, pt in (("X=(e1,e2),Y=0,v=0", e([0, 3])), ("X=(e1,0)", e([0])), ("Y=(e1,e2)", e([8, 11])),
                 ("X=(e1,e2),Y=(e3,e4)", e([0, 3, 12, 15]))):
    p = vector(QQ, pt)
    assert all(p * n * p == 0 for n in Nab)
    print("   point", name, "on C, rank dq =", dq_rank(pt))

if "--groebner" in sys.argv:
    for field in (GF(32003),):
        Rp = PolynomialRing(field, 28, "u", order="degrevlex")
        I = Rp.ideal([Rp(F[a, b]) for a in range(2) for b in range(2)])
        print("   over", field, ": Krull dim of R/I =", I.dimension(), flush=True)
        hs = I.hilbert_series()
        print("   Hilbert series numerator at 1 (degree):", hs.numerator()(1), " ; series:", hs)
