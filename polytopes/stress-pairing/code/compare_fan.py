"""
lk_fan.py against lk_random.py, entry by entry, on five named examples and on the 16 types with at most
7 vertices and g_2 >= 1 (the stresses are moved to the other triangulations).

  python3 compare_fan.py     (2 seconds; needs the Python of SageMath, gmpy2, the downloaded lists)
"""
import sys, time
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lk_fan as A
import lk_random as B
from lk_random import Q
def conv(x): return Q(int(x.numerator()), int(x.denominator()))
def cmp(name, P):
    D = P.dual()
    MA = A.lk_matrix(P, D)
    V = [[conv(x) for x in v] for v in P.V]
    C = B.Cone(V)
    fmap = [C.F.index(tuple(sorted(P.fac[j]))) for j in range(P.m)]      # facet of lk_fan -> facet of lk_random
    mu = []
    for j in range(P.m):
        i = next(i for i in range(P.n) if P.slack[i, j] != 0)
        mu.append(C.S[i][fmap[j]] / conv(P.slack[i, j]))
    assert all(x > 0 for x in mu)
    Ls = []
    for a in range(P.g2):
        L = [[Q(0)] * P.n for _ in range(P.n)]
        for t, (x, y) in enumerate(P.bars):
            L[x][y] = L[y][x] = conv(P.SB[a, t])
        for i in range(P.n):
            L[i][i] = conv(P.SB[a, P.nb + i])
        Ls.append(B.psi(L, C.planar_P(), C.bars, C.n))
    Ms = []
    for b in range(D.g2):
        M = [[Q(0)] * P.m for _ in range(P.m)]
        for t, (x, y) in enumerate(D.bars):
            M[fmap[x]][fmap[y]] = M[fmap[y]][fmap[x]] = conv(D.SB[b, t]) / (mu[x] * mu[y])
        for j in range(P.m):
            M[fmap[j]][fmap[j]] = conv(D.SB[b, D.nb + j]) / (mu[j] * mu[j])
        Ms.append(B.psi(M, C.planar_Pstar(), C.sbar_list, C.m))
    MB = C.lk_matrix(Ls, Ms)
    MAq = [[conv(MA[a, b]) for b in range(D.g2)] for a in range(P.g2)]
    same = MAq == MB
    neg = MAq == [[-x for x in r] for r in MB]
    print(name, 'g2', P.g2, 'det (lk_fan)', MA.det(), 'det (lk_random, same bases)', B.matdet(MB),
          'EQUAL' if same else ('EQUAL UP TO GLOBAL SIGN -1' if neg else 'DIFFERENT'), flush=True)
    return same, neg
if __name__ == '__main__':
    t = time.time()
    res = []
    for name, pts in A.examples().items():
        res.append(cmp(name, A.from_points(pts)))
    cnt = 0
    for name, f, g2, dependent, pts in A.census(nmax=7):
        res.append(cmp(name, A.from_points(pts))); cnt += 1
    print('census types', cnt, 'all equal', all(r[0] for r in res), 'all equal up to sign', all(r[0] or r[1] for r in res), 'time %.1f' % (time.time() - t))
    ok = len(res) > 0 and all(r[0] for r in res)
    print('compare_fan: %d examples and %d census types, lk_fan.py = lk_random.py entry by entry in %d: %s' % (len(res) - cnt, cnt, sum(1 for r in res if r[0]), ok))
    sys.exit(0 if ok else 1)
