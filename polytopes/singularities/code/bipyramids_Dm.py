"""Sample-point check (Section 3.5, for Theorem 3.3): the family D_m = bipyr(two wedges over an m-gon glued along the m-gon).  Exact (QQ).
Construction of x_0 (wedge over a rational m-gon, tilted by a projective map fixing the belt plane) and
parametrization of the flat and bent families.  Prints N - rank J at
   x_0 (flat, planar belt), a random flat point with skew belt, a random flat point with planar belt,
   a random bent point,
to be compared with the values of Table 2: 5m+13, 5m+12, 5m+13, 4m+16.
    python3 bipyramids_Dm.py m [seed]
"""
import sys, random
from sage.all import QQ, Polyhedron, matrix, vector, GF
m = int(sys.argv[1]); rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 8)
nT = 3 * m - 4            # belt 0..m-1, upper cap s_1..s_{m-2} = m..2m-3, lower cap t_i = 2m-2..3m-5
ap, am = nT, nT + 1


def cap_faces(o):         # o = index of s_1 (or t_1) minus 1 ... s_i has index o+i-1
    s = lambda i: o + i - 1
    F = [[0, 1, s(1)]] + [[i, i + 1, s(i + 1), s(i)] for i in range(1, m - 2)] + [[m - 2, m - 1, s(m - 2)]]
    F.append([m - 1, 0] + [s(i) for i in range(1, m - 1)])       # the m-gon over the foot edge
    return F          # F[k] lies over the belt edge k, k+1


UF, LF = cap_faces(m), cap_faces(2 * m - 2)
FACES = UF + LF
FACETS = [sorted(f + [a]) for f in FACES for a in (ap, am)]
e_T = sum(len(f) for f in FACES) // 2
assert len(FACES) == 2 * m and nT - e_T + 2 * m == 2
f03 = sum(len(F) for F in FACETS)
N = 4 * (nT + 2 + len(FACETS))
print(f"m={m}: f_0 = {nT+2} (3m-2 = {3*m-2}), f_3 = {len(FACETS)} (4m), f_03 = {f03} (24m-24 = {24*m-24}), "
      f"NG = {N - f03} (4m+16 = {4*m+16}), f(T) = ({nT},{e_T},{2*m}); "
      f"expected f-vector (3m-2, 11m-14, 12m-12, 4m) = {(3*m-2, 11*m-14, 12*m-12, 4*m)}")


def plane(a, b, c):        # (n, h) with n.x = h
    u = vector(QQ, b) - vector(QQ, a); v = vector(QQ, c) - vector(QQ, a)
    n = u.cross_product(v)
    return n, n * vector(QQ, a)


def meet(P1, P2, P3):
    return list(matrix(QQ, [P1[0], P2[0], P3[0]]).solve_right(vector(QQ, [P1[1], P2[1], P3[1]])))


def cap_from_planes(p, third):
    """planes over the belt edges through p_k, p_{k+1} and a third point; cap vertices s_i = U_{m-1} cap U_{i-1} cap U_i"""
    U = [plane(p[k], p[(k + 1) % m], third[k]) for k in range(m)]
    return [meet(U[m - 1], U[i - 1], U[i]) for i in range(1, m - 1)]


def configuration(p, thU, thL, alpha, beta, e0, apx):
    s = cap_from_planes(p, thU); t = cap_from_planes(p, thL)
    A = lambda y: alpha[0] + alpha[1] * y[0] + alpha[2] * y[1] + alpha[3] * y[2]
    w = [list(y) + [A(y)] for y in p + s]
    w += [list(y) + [A(y) + beta * (y[2] - e0[0] - e0[1] * y[0] - e0[2] * y[1])] for y in t]
    return w + apx


def examine(name, w, expected):
    P = Polyhedron(vertices=w, base_ring=QQ)
    idx = {tuple(v): i for i, v in enumerate(w)}
    fac = sorted(sorted(idx[tuple(v.vector())] for v in F.vertices()) for F in P.facets())
    ok = P.n_vertices() == nT + 2 and fac == sorted(FACETS) and P.interior_contains([0] * 4)
    belt = matrix(QQ, [list(w[k]) + [1] for k in range(m)]).rank()        # 3 = planar belt
    rkT = matrix(QQ, [list(w[k]) + [1] for k in range(nT)]).rank()        # 4 = T in a hyperplane
    rows = []
    for j, F in enumerate(FACETS):
        b = matrix(QQ, [w[i] for i in [F[-1]] + F[:3]]).solve_right(vector(QQ, [1] * 4))
        assert all(vector(QQ, w[i]) * b == 1 for i in F)
        for i in F:
            r = [QQ(0)] * N; r[4 * i:4 * i + 4] = list(b)
            r[4 * (nT + 2) + 4 * j:4 * (nT + 2) + 4 * j + 4] = w[i]
            rows.append(r)
    Jm = matrix(QQ, rows)
    rk = Jm.rank()
    print(f"  {name:28s} f = {tuple(P.f_vector()[1:-1])}; facets = labelled pyramids: {ok}; belt planar: {belt == 3}; T flat: {rkT == 4}; "
          f"N - rank J = {N - rk} (expected: {expected}) {'OK' if N - rk == expected else 'MISMATCH'}", flush=True)


# ---- x_0: wedge over a rational m-gon on a circle, tilted ----
import math
def ratpt(theta):
    t = QQ(round(math.tan(theta / 2) * 32)) / 32
    return [2 * (1 - t * t) / (1 + t * t), 2 * 2 * t / (1 + t * t)]
p2 = [ratpt(-math.pi + 2 * math.pi * (j + 0.5) / m + 0.05) for j in range(m)]
# affine function vanishing on the foot edge p_{m-1} p_0, positive on the other belt vertices
a, b = vector(QQ, p2[m - 1]), vector(QQ, p2[0])
nrm = vector(QQ, [-(b - a)[1], (b - a)[0]])
ell = lambda q: nrm * (vector(QQ, q) - a)
sgn = 1 if ell(p2[1]) > 0 else -1
delta = QQ(1) / 4
def tilt(q, z):             # (x, z) -> (x, z) / (1 + delta z)
    return [q[0] / (1 + delta * z), q[1] / (1 + delta * z), z / (1 + delta * z)]
p0 = [q + [QQ(0)] for q in p2]
s0 = [tilt(p2[i], sgn * ell(p2[i]) / 2) for i in range(1, m - 1)]
t0 = [[y[0], y[1], -y[2]] for y in s0]
apx = [[QQ(0), QQ(0), QQ(0), QQ(1)], [QQ(0), QQ(0), QQ(0), QQ(-1)]]
w0 = [y + [QQ(0)] for y in p0 + s0 + t0] + apx
examine("x_0", w0, 5 * m + 13)

# third points of the face planes at x_0: a cap vertex on the face
thU = [s0[0]] + [s0[i] for i in range(1, m - 2)] + [s0[m - 3]] + [s0[0]]
thL = [t0[0]] + [t0[i] for i in range(1, m - 2)] + [t0[m - 3]] + [t0[0]]
assert configuration(p0, thU, thL, [QQ(0)] * 4, QQ(0), [QQ(0)] * 3, apx) == w0     # parametrization hits x_0
r = lambda: QQ(rnd.randint(-99, 99)) / 4000
pert = lambda v: [c + r() for c in v]
# flat, skew belt
examine("flat, skew belt", configuration([pert(q) for q in p0], [pert(q) for q in thU], [pert(q) for q in thL],
                                        pert([QQ(0)] * 4), QQ(0), [QQ(0)] * 3, [pert(q) for q in apx]), 5 * m + 12)
# planar belt
e0 = pert([QQ(0)] * 3)
pb = [pert(q) for q in p2]; pb = [q + [e0[0] + e0[1] * q[0] + e0[2] * q[1]] for q in pb]
args = (pb, [pert(q) for q in thU], [pert(q) for q in thL], pert([QQ(0)] * 4))
examine("flat, planar belt (F cap B)", configuration(*args, QQ(0), e0, [pert(q) for q in apx]), 5 * m + 13)
examine("bent (beta = 1/29)", configuration(*args, QQ(1) / 29, e0, [pert(q) for q in apx]), 4 * m + 16)
examine("bent (beta = -1/400)", configuration(*args, -QQ(1) / 400, e0, [pert(q) for q in apx]), 4 * m + 16)
