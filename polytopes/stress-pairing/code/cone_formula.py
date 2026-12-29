"""
The right side of the cone formula: in the Schlegel diagram of P at a facet the bounding chain is
the cone from a point q over z_L (straight triangles (q,i,k)), the bars of P* are polygonal paths
c_j -> g -> c_j' ... (c_j a point inside the image of F_j, g a point in the triangle crossed), and
the intersection numbers are computed by exact orientation tests.  Only the combinatorial data
(bars, paths) and the linear algebra are taken from lk_random.py.  Library.
"""
import random
from lk_random import *

U_of = [None]
def chart(C, j0, rng):
    V, H, n, m = C.V, C.H, C.n, C.m
    base = [sum(V[i][c] for i in C.F[j0]) for c in range(5)]
    tot = [sum(V[i][c] for i in range(n)) for c in range(5)]
    t = Q(1)
    while True:
        p = [b - t * x for b, x in zip(base, tot)]
        if dot(H[j0], p) < 0 and all(dot(H[j], p) > 0 for j in range(m) if j != j0):
            break
        t /= 2
    s = sum(dot(H[j], p) for j in range(m) if j != j0)
    c = -s / dot(H[j0], p)                       # > 0
    lam = [sum(H[j][k] for j in range(m) if j != j0) + c * H[j0][k] for k in range(5)]
    assert dot(lam, p) == 0 and all(dot(lam, v) > 0 for v in V)
    N = nullspace([p], 5)
    import itertools
    for sub in itertools.combinations(range(4), 3):
        U = [N[a] for a in sub]
        if rank(U + [lam], 5) == 4:
            break
    def x(v):
        l = dot(lam, v)
        return [dot(u, v) / l for u in U]
    U_of[0] = U + [lam]
    return x

def o3(a, b, c, d):
    return det([[b[k] - a[k] for k in range(3)], [c[k] - a[k] for k in range(3)], [d[k] - a[k] for k in range(3)]])

def crossing(q, i, k, a, b):
    """intersection number of the oriented triangle (q,i,k) with the segment a -> b"""
    da, db = o3(q, i, k, a), o3(q, i, k, b)
    assert da != 0 and db != 0, 'not generic'
    if (da > 0) == (db > 0):
        return 0
    s = [o3(a, b, q, i), o3(a, b, i, k), o3(a, b, k, q)]
    assert all(x != 0 for x in s), 'not generic'
    if all(x > 0 for x in s) or all(x < 0 for x in s):
        return 1 if db > 0 else -1
    return 0

def cone_lk(C, Ls, Ms, seed=0, j0=None):
    rng = random.Random(seed)
    j0 = rng.randrange(C.m) if j0 is None else j0
    x = chart(C, j0, rng)
    def rpt(idx):
        w = [Q(rng.randint(1000, 9999)) for _ in idx]
        return x([sum(wi * C.V[i][c] for wi, i in zip(w, idx)) for c in range(5)])
    X = [x(v) for v in C.V]
    q = rpt(range(C.n))
    cen = {j: rpt(C.F[j]) for j in range(C.m) if j != j0}
    # segments of every bar of P*
    K = {}
    Um = [list(u) for u in U_of[0]]
    sigma = det(Um + [C.H[j0]])
    sigma = 1 if sigma > 0 else -1
    for (a, b), steps in C.sbars.items():
        segs = []
        for (u, w, ti) in steps:
            g = rpt(C.tri[ti])
            if u != j0:
                segs.append((cen[u], g))
            if w != j0:
                segs.append((g, cen[w]))
        for (i, k) in C.bars:
            I = sum(crossing(q, X[i], X[k], s0, s1) for s0, s1 in segs)
            if I:
                K[(i, k, a, b)] = I
    out = []
    for L in Ls:
        row = []
        for M in Ms:
            tot = Q(0)
            for (i, k, a, b), I in K.items():
                if L[i][k] != 0 and M[a][b] != 0:
                    tot += I * L[i][k] * M[a][b] * (C.S[i][a] * C.S[k][b] - C.S[i][b] * C.S[k][a])
            row.append(sigma * tot)
        out.append(row)
    return out

def check(name, V, reps=3):
    C = Cone(V, seedT=7, seedTs=8, seedside=9)
    Ls, Ms = C.stresses(), C.dual_stresses()
    A0 = C.lk_matrix(Ls, Ms)
    res = []
    for r in range(reps):
        B = cone_lk(C, Ls, Ms, seed=r)
        res.append('+' if B == A0 else ('-' if B == [[-y for y in row] for row in A0] else 'X'))
    print(name, 'g2', C.g2, 'cone formula vs cellular (3 charts/apexes):', ''.join(res), flush=True)
    return res

