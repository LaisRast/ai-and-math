"""
Checks on seven named examples, with lk_random.py: lk does not depend on the bounding chain, on
paths and crossing triangles, on the triangulations of the 2-faces of P and of P*; planar stresses
of P* give 0; a random g in GL_5(Q) with positive rescalings multiplies lk by sign(det g); the
exchange of P and P* gives the transposed matrix with the sign +; the rank is g_2.

  python3 invariance.py            (7 seconds; needs gmpy2)

Its function invariance() is also used by census.py.
"""
import sys, time, random
from lk_random import *
from examples import *
I5=[[Q(int(a==b)) for b in range(5)] for a in range(5)]
def neg(A): return [[-x for x in r] for r in A]
def tr(A): return [list(r) for r in zip(*A)]
def scale(L, lam): return [[L[a][b]/(lam[a]*lam[b]) for b in range(len(L))] for a in range(len(L))]

def invariance(name, V, nrep=3, seed=0, verbose=True):
    r = random.Random(seed)
    res = {}
    C0 = Cone(V); Ls = C0.stresses(); Ms = C0.dual_stresses()
    A0 = C0.lk_matrix(Ls, Ms)
    g2 = C0.g2
    assert len(Ls)==g2==len(Ms)
    res['rank'] = rank(A0, g2) if g2 else 0; res['det']=matdet(A0) if g2 else None
    PP = C0.planar_P(); PS = C0.planar_Pstar()
    ok = dict(Y=True, side=True, T=True, Tstar=True, planarM=True, GLplus=True, GLminus=True, minusV=True, dual=None)
    for rep in range(nrep):
        s = r.randint(1,10**6)
        ok['Y'] &= C0.lk_matrix(Ls, Ms, rngY=random.Random(s)) == A0
        C1 = Cone(V, seedside=s); assert C1.bars==C0.bars and C1.sbar_list==C0.sbar_list
        ok['side'] &= C1.lk_matrix(Ls, Ms) == A0
        C2 = Cone(V, seedT=s, seedside=s+1)
        L2 = [psi(L, PP, C2.bars, C0.n) for L in Ls]
        ok['T'] &= C2.lk_matrix(L2, Ms) == A0
        C3 = Cone(V, seedT=s+2, seedTs=s+3, seedside=s+4)
        L3 = [psi(L, PP, C3.bars, C0.n) for L in Ls]
        M3 = [psi(M, PS, C3.sbar_list, C0.m) for M in Ms]
        ok['Tstar'] &= C3.lk_matrix(L3, M3, rngY=random.Random(s)) == A0
        # planar stresses of 2-faces of P*: paths for all pairs around an edge, random side
        if PS:
            paths = {}
            for e, cyc in C3.around.items():
                R=len(cyc)
                for p in range(R):
                    for q in range(R):
                        if p!=q and cyc[p]<cyc[q]:
                            if (cyc[p],cyc[q]) in C3.sbars and C3.sbar_kind[(cyc[p],cyc[q])]=='edge':
                                paths[(cyc[p],cyc[q])] = C3.sbars[(cyc[p],cyc[q])]
                            else:
                                paths[(cyc[p],cyc[q])] = C3.path_around(e,p,q,r.randrange(2))
            Z = C3.lk_matrix(L3, PS, paths=paths)
            ok['planarM'] &= all(x==0 for row in Z for x in row)
        # GL_5 and positive rescalings
        for sg, key in ((1,'GLplus'),(-1,'GLminus')):
            g = rand_gl5(r, sg)
            lam = [Q(r.randint(1,9), r.randint(1,9)) for _ in range(C0.n)]
            V2 = apply(g, V, lam)
            C4 = Cone(V2, seedT=s+2, seedTs=s+3, seedside=s+5)
            assert C4.F==C0.F and C4.bars==C3.bars and C4.sbar_list==C3.sbar_list
            mu = []
            for j in range(C0.m):
                i = next(i for i in range(C0.n) if C0.S[i][j]!=0)
                mu.append(C4.S[i][j]/(lam[i]*C0.S[i][j]))
            assert all(x>0 for x in mu)
            A4 = C4.lk_matrix([scale(L,lam) for L in L3], [scale(M,mu) for M in M3])
            ok[key] &= (A4 == (A0 if sg>0 else neg(A0)))
    # V -> -V  (= -Id in GL_5, det = -1); same matrices L, M
    Cm = Cone([[-x for x in v] for v in V])
    ok['minusV'] = Cm.lk_matrix(Ls, Ms) == neg(A0)
    # roles exchanged
    D = Cone(C0.H)
    perm = []
    for k in range(D.m):
        i = [i for i in range(C0.n) if tuple(sorted(C0.vf[i]))==D.F[k]]
        assert len(i)==1; perm.append(i[0])
    nu = []
    for k in range(D.m):
        i=perm[k]; j = next(j for j in range(C0.m) if C0.S[i][j]!=0)
        nu.append(D.S[j][k]/C0.S[i][j])
    assert all(x>0 for x in nu)
    MD = [psi(M, D.planar_P(), D.bars, D.n) for M in Ms]
    LDraw = [[[L[perm[a]][perm[b]]/(nu[a]*nu[b]) for b in range(D.m)] for a in range(D.m)] for L in Ls]
    LD = [psi(L, D.planar_Pstar(), D.sbar_list, D.m) for L in LDraw]
    B = tr(D.lk_matrix(MD, LD))
    ok['dual'] = '+transpose' if B==A0 else ('-transpose' if B==neg(A0) else 'NEITHER')
    if g2 and B==A0 and B==neg(A0): ok['dual']='zero'
    res.update(ok)
    if verbose:
        print(name, 'f', C0.fvec, 'g2', g2, 'rank', res['rank'], 'det', res['det'])
        print('    matrix', [[str(x) for x in row] for row in A0] if g2<=3 else '(omitted)')
        print('   ', {k:v for k,v in ok.items()}, flush=True)
    return res, C0, A0

if __name__=='__main__':
    allok = True; cnt = 0
    for name, f in EXAMPLES:
        t=time.time()
        res, C0, A0 = invariance(name, f())
        print('    time %.1f'%(time.time()-t))
        cnt += 1
        allok &= all(res[k] is True for k in ('Y','side','T','Tstar','planarM','GLplus','GLminus','minusV'))
        allok &= res['dual'] == '+transpose' and res['rank'] == C0.g2
    allok &= cnt == 7
    print('invariance: %d named examples, all invariance checks, rank = g2, exchange of P and P* gives +transpose: %s' % (cnt, allok))
    sys.exit(0 if allok else 1)
