"""
The sign of the cone formula, with the orientation of the chart taken literally from the text: the chart
is realised inside ker H_inf (projection along a vector nv with H_inf(nv) < 0 < H_j(nv) for the other
facets), and the orientation of three translation vectors is the sign of det(y1, y2, y3, x, -nv).  No
sign factor is applied afterwards (unlike sigma in cone_formula.py).  The result is compared with the
matrix of lk from lk_random.py for three polytopes with every facet in turn as F_inf (32 charts); the
rule for the sides of the triangles is asserted for every pair (F, tau) with F != F_inf.  The test
"segment meets triangle" is the one of cone_formula.py.

  python3 cone_sign.py                    (13 seconds; needs gmpy2)
"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
ALL = []
from lk_random import *
from examples import *

def run(name, V, seeds=(1,)):
    C = Cone(V, seedT=3, seedTs=4, seedside=5)
    Ls, Ms = C.stresses(), C.dual_stresses()
    A0 = C.lk_matrix(Ls, Ms)
    V, H, n, m = C.V, C.H, C.n, C.m
    res = ''
    for j0 in range(m):
      for seed in seeds:
        rng = random.Random(1000 * j0 + seed)
        # n: H_inf(nv) < 0 < H_j(nv)
        wb = {i: Q(rng.randint(1, 9)) for i in range(n)}
        base = [sum(wb[i] * V[i][c] for i in C.F[j0]) for c in range(5)]
        wt = {i: Q(rng.randint(1, 9)) for i in range(n)}
        tot = [sum(wt[i] * V[i][c] for i in range(n)) for c in range(5)]
        t = Q(1)
        while True:
            nv = [b - t * x for b, x in zip(base, tot)]
            if dot(H[j0], nv) < 0 and all(dot(H[j], nv) > 0 for j in range(m) if j != j0): break
            t /= 2
        def proj(x):
            c = dot(H[j0], x) / dot(H[j0], nv)
            return [a - c * b for a, b in zip(x, nv)]
        wl = {j: Q(rng.randint(1, 9)) for j in range(m)}
        lam = [sum(wl[j] * H[j][k] for j in range(m) if j != j0) for k in range(5)]
        def pt(x):
            y = proj(x); l = dot(lam, y); assert l > 0
            return [a / l for a in y]
        mn = [-a for a in nv]
        def o3(a, b, c, d):   # o_A(b-a, c-a, d-a), lifts in W_{F_inf}, point a, last vector -n
            return det([[b[k]-a[k] for k in range(5)], [c[k]-a[k] for k in range(5)], [d[k]-a[k] for k in range(5)], a, mn])
        X = [pt(v) for v in V]
        def rpt(idx):
            w = [Q(rng.randint(1000, 9999)) for _ in idx]
            return pt([sum(wi * V[i][c] for wi, i in zip(w, idx)) for c in range(5)])
        # check of the side rule (eq-cone-side) for all (F, tau), F != F_inf
        cen = {j: rpt(C.F[j]) for j in range(m) if j != j0}
        for (j, ti), s in C.inc.items():
            a, b, c = C.tri[ti]
            if j != j0:
                d = o3(X[a], X[b], X[c], cen[j]); assert d != 0 and (1 if d > 0 else -1) == s, ('side rule', j0, j, (a,b,c), d, s)
        q = rpt(range(n))
        def crossing(i, k, a, b):
            da, db = o3(q, i, k, a), o3(q, i, k, b)
            assert da != 0 and db != 0
            if (da > 0) == (db > 0): return 0
            s = [o3(a, b, q, i), o3(a, b, i, k), o3(a, b, k, q)]
            assert all(x != 0 for x in s)
            if all(x > 0 for x in s) or all(x < 0 for x in s): return 1 if db > 0 else -1
            return 0
        B = [[Q(0)] * len(Ms) for _ in Ls]
        for (a, b), steps in C.sbars.items():
            segs = []
            for (u, w, ti) in steps:
                g = rpt(C.tri[ti])
                if u != j0: segs.append((cen[u], g))
                if w != j0: segs.append((g, cen[w]))
            for (i, k) in C.bars:
                I = sum(crossing(X[i], X[k], s0, s1) for s0, s1 in segs)
                if I:
                    w_ = C.S[i][a] * C.S[k][b] - C.S[i][b] * C.S[k][a]
                    for x, L in enumerate(Ls):
                        for y, M in enumerate(Ms):
                            B[x][y] += I * L[i][k] * M[a][b] * w_
        res += '+' if B == A0 else ('-' if B == [[-y for y in r] for r in A0] else 'X')
    nz = any(y != 0 for r in A0 for y in r)
    print(name, 'g2', C.g2, 'facets', m, 'nonzero lk', nz, res, flush=True)
    ALL.append((res, nz))

run('D2xD2', ex_D22())
run('bip first', ex_bip_first())
run('cross pert', ex_cross_pert())
charts = ''.join(r for r, nz in ALL)
ok = len(ALL) == 3 and len(charts) == 32 and set(charts) == {'+'} and all(nz for r, nz in ALL)
print('cone_sign: %d polytopes, %d charts, sign + in %d, lk nonzero, side rule holds: %s' % (len(ALL), len(charts), charts.count('+'), ok))
sys.exit(0 if ok else 1)
