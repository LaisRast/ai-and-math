"""
d5_examples.py -- Example 6.3 (c > g_2 for d = 5).

Exact computation over QQ (Sage) of the f-vector, g_2 (formula and dimension of the stress space
of Kalai's framework), and c = number of incidence stresses = corank of the Jacobian, for the
polytopes in EX below; for a polytope with stress-free facets it also checks the steps of the
proof of Theorem 5.3 (vertex test, trace identity, local step), and reports the rank of the
stress map.  The names are
    bipD1xD3     bipyramid over the prism over a tetrahedron, d = 5:       g2 = 3, c = 5
    bipD1xD3p    a projective image of it (same numbers, no symmetry)
    bippyrprism  bipyramid over the pyramid over a triangular prism, d = 5: g2 = 2, c = 3

Run (from this folder; Sage's Python):
    python3 d5_examples.py                    the three names above
    python3 d5_examples.py NAME [min|rand] [seed]
Expected output: one dict per polytope; the numbers of the text are the entries 'g2' and 'c':
    bipD1xD3:    'd': 5, 'f': [10, 32, 46, 34, 12], 'g2': 3, ... 'c': 5, 'prodspan': 5, 'rank_smap': 5
    bipD1xD3p:   'd': 5, 'f': [10, 32, 46, 34, 12], 'g2': 3, ... 'c': 5
    bippyrprism: 'd': 5, 'f': [9, 29, 44, 34, 12], 'g2': 2, ... 'c': 3
(every assertion in run() passing is part of the check).  The second realization of the
bipyramid over a frustum and the relation between the six product stresses are recomputed
with independent code in small_examples.py d5.
Runtime: about 5 seconds for the three (single thread).
"""
import sys, itertools, random
from sage.all import QQ, matrix, vector, zero_matrix
from dpolytope import Poly, skew_basis, wedge

def simplex(k):
    return [tuple(0 for _ in range(k))] + [tuple(1 if a == b else 0 for a in range(k)) for b in range(k)]
def prod(A, B):
    return [tuple(a) + tuple(b) for a in A for b in B]
def pyr(A, apex=None):
    k = len(A[0])
    if apex is None:
        apex = tuple(QQ(1) / (3 + t) for t in range(k))
    return [tuple(a) + (0,) for a in A] + [tuple(apex) + (1,)]
def bary(A):
    k = len(A[0])
    return [sum(QQ(a[t]) for a in A) / len(A) for t in range(k)]
def bipyr(A, e1=None, e2=None):
    k = len(A[0]); c = bary(A)
    if e1 is None: e1 = [QQ(1) / (20 + 3 * t) for t in range(k)]
    if e2 is None: e2 = [QQ(-1) / (17 + 5 * t) for t in range(k)]
    return [tuple(a) + (0,) for a in A] + [tuple(c[t] + e1[t] for t in range(k)) + (1,),
                                           tuple(c[t] + e2[t] for t in range(k)) + (QQ(-4) / 3,)]
def hyp2(n):
    pts = []
    for a in range(n):
        for b in range(a + 1, n):
            p = [0] * n; p[a] = 1; p[b] = 1
            pts.append(tuple(p[:-1]))
    return pts
def proj(A, seed):
    # random admissible projective transformation (to destroy symmetry / special position)
    rng = random.Random(seed); k = len(A[0])
    while True:
        M = matrix(QQ, k + 1, k + 1, [rng.randint(-3, 3) for _ in range((k + 1) ** 2)])
        if M.det() == 0: continue
        im = [M * vector(QQ, list(a) + [1]) for a in A]
        if all(v[k] > 0 for v in im):
            return [tuple(v[t] / v[k] for t in range(k)) for v in im]

sq = [(0, 0), (1, 0), (1, 1), (0, 1)]
prism3 = prod(simplex(1), simplex(2))
octa = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
EX = {
 'D1xD4': lambda: prod(simplex(1), simplex(4)),
 'pyrD1xD3': lambda: pyr(prod(simplex(1), simplex(3))),
 'pyrpyrprism': lambda: pyr(pyr(prism3)),
 'pyrHyp25': lambda: pyr(hyp2(5)),
 'pyrHyp25p': lambda: proj(pyr(hyp2(5)), 5),
 'Hyp26': lambda: hyp2(6),
 'bipD4': lambda: bipyr(simplex(4)),
 'bipD1xD3': lambda: bipyr(prod(simplex(1), simplex(3))),
 'bipD1xD3p': lambda: proj(bipyr(prod(simplex(1), simplex(3))), 3),
 'bippyrprism': lambda: bipyr(pyr(prism3)),
 'bipHyp25': lambda: bipyr(hyp2(5)),
 'pyrbipprism': lambda: pyr(bipyr(prism3)),
 'prismpyrpyrsq': lambda: prod(simplex(1), pyr(pyr(sq))),
 'pyroctxD1': lambda: prod(pyr(octa), simplex(1)),
 'D2xD3': lambda: prod(simplex(2), simplex(3)),
 'bipbipprism': lambda: bipyr(bipyr(prism3)),
 # 4-dimensional controls
 'bipprism4': lambda: bipyr(prism3),
 'Hyp25': lambda: hyp2(5),
}

def run(name, tri='min', seed=1, P=None, verbose=True):
    rng = random.Random(seed)
    if P is None:
        P = Poly(EX[name](), tri=tri, seed=seed)
    d = P.d; full = frozenset(range(P.n))
    g2 = P.g2_formula(); sd, nb = P.stress_dim()
    assert sd == g2, ("dim S != g2", sd, g2)
    res = dict(name=name, d=d, f=P.fvec, g2=g2, NGm=P.NG() - d * (d + 2))
    # (K) in degree 2, all proper nonempty faces
    minslack = None; viol3 = []; maxprod = 0
    for F in P.faces:
        if F == full: continue
        a1, a2 = P.g12(frozenset(), F); b1, b2 = P.g12(F, full)
        slack = g2 - (a2 + a1 * b1 + b2)
        minslack = slack if minslack is None else min(minslack, slack)
        if a1 * b1 > 0: viol3.append((P.dim[F], len(F), a1, b1))
        maxprod = max(maxprod, a1 * b1)
    assert minslack >= 0, "monotonicity violated"
    res['K_minslack'] = minslack; res['n_faces_g1g1>0'] = len(viol3); res['max_g1g1'] = maxprod
    # (iii'): 2-faces with >=4 vertices in exactly d-2 facets
    bad2 = [G for G in P.two if len(G) >= 4 and sum(1 for f in P.fac if G <= f) != d - 2]
    res['iii_bad'] = len(bad2)
    # facets: stress dimension vs uniqueness of the resolution (Lemma 4.2), count
    fg2 = []
    for j in range(P.m):
        F, unk, col, pos, M, unique = P.facet_system(j)
        sdj, nbj = P.stress_dim(P.fac[j])
        cg1, cg2 = P.g12(frozenset(), P.fac[j])
        assert sdj == cg2, ("facet stress dim != g2(F)", sdj, cg2)
        assert nbj == (d - 1) * len(F) - (d * (d - 1)) // 2 + sdj      # Whiteley count in the facet
        assert unique == (sdj == 0)
        fg2.append(sdj)
    res['facet_g2'] = sorted(set(fg2))
    # trace identity (Lemma 5.5) on stress-free facets
    ntr = 0; nontriv = 0
    for j in range(P.m):
        if fg2[j] != 0: continue
        F = sorted(P.fac[j])
        K = matrix(QQ, [P.V[i] for i in F]).left_kernel().basis()
        if not K: continue
        al = [K[0]] + ([sum(rng.randint(-3, 3) * k for k in K)] if len(K) > 1 else [])
        for a in al:
            alpha = {i: a[t] for t, i in enumerate(F)}
            LV = {p: P.resolve(j, alpha, P.V[p]) for p in F}
            # linearity in Z
            z = [rng.randint(-2, 2) for _ in F]
            Z = sum(z[t] * P.V[p] for t, p in enumerate(F))
            LZ = P.resolve(j, alpha, Z)
            for u in LZ:
                assert LZ[u] == sum(z[t] * LV[p][u] for t, p in enumerate(F))
            for p in F:
                lhs = LV[p][(p, p)]; nbsum = 0
                for k in P.nb[p]:
                    if k in P.fac[j]:
                        nbsum += P.Lget(LV[k], k, p)
                assert lhs + nbsum == d * alpha[p], "trace identity fails"
                ntr += 1; nontriv += (nbsum != 0)
    res['trace_ok'] = (ntr, nontriv)
    # vertex figures: corank of tangent cones
    vf_c = []
    for p in range(P.n):
        vf_c.append(cone_corank(P, p))
    res['vertexfig_c'] = sorted(set(vf_c))
    res['vertexfig_g2'] = sorted(set(P.g12(frozenset([p]), full)[1] for p in range(P.n)))
    # incidence stresses
    C = P.C_basis(); c = len(C); res['c'] = c
    # product stresses: span over all faces
    res['prodspan'] = product_span(P)
    if c and all(x == 0 for x in fg2):
        stress_tests(P, C, res, rng, vf_c)
    if verbose:
        print(res)
    return P, res

def cone_corank(P, p):
    d = P.d
    rays = [k for k in range(P.n) if tuple(sorted((p, k))) in P.edgeset]
    fj = [j for j in range(P.m) if p in P.fac[j]]
    inc = [(k, j) for j in fj for k in rays if k in P.fac[j]]
    M = matrix(QQ, d * (len(rays) + len(fj)), len(inc), sparse=True)
    for t, (k, j) in enumerate(inc):
        r = P.w[k] - P.w[p]
        for s in range(d):
            M[d * rays.index(k) + s, t] = P.H[j][s]
            M[d * (len(rays) + fj.index(j)) + s, t] = r[s]
    return len(inc) - M.rank()

def product_span(P):
    full = frozenset(range(P.n)); d = P.d
    col = {ij: t for t, ij in enumerate(P.inc)}
    rows = []
    for F in P.faces:
        if F == full: continue
        Fl = sorted(F)
        A = matrix(QQ, [P.V[i] for i in Fl]).left_kernel().basis()
        if not A: continue
        J = [j for j in range(P.m) if F <= P.fac[j]]
        B = matrix(QQ, [P.H[j] for j in J]).left_kernel().basis()
        for a in A:
            for b in B:
                v = vector(QQ, len(P.inc))
                for s, i in enumerate(Fl):
                    for t, j in enumerate(J):
                        v[col[(i, j)]] = a[s] * b[t]
                rows.append(v)
    return matrix(QQ, rows).rank() if rows else 0

def stress_tests(P, C, res, rng, vf_c):
    d = P.d; c = len(C)
    oms = list(C)
    if c > 1:
        co = [rng.randint(-3, 3) for _ in C]
        oms.append({ij: sum(co[t] * C[t][ij] for t in range(c)) for ij in P.inc})
    bars_idx = {b: t for t, b in enumerate(P.bars)}
    # rank of omega -> s(omega, .)
    SB = skew_basis(d + 1)
    rows = []
    for om in C:
        row = []
        for A in SB:
            s = P.smap(om, A)
            assert P.in_S(s), "s(omega,A) is not a stress"
            row += [s.get(b, 0) for b in P.bars]
        rows.append(row)
    R = matrix(QQ, rows)
    res['rank_smap'] = R.rank()
    res['dim_span_s'] = matrix(QQ, [[rows[a][t * len(P.bars) + b] for b in range(len(P.bars))]
                                   for a in range(c) for t in range(len(SB))]).rank()
    stat = dict(T2=0, b_zero=0, b_loaded_ok=0, b_bad=0, c_checked=0, c_zero=0, c_nonzero=0, star=0, phi0=0, phin0=0)
    for om in oms:
        Lam = {}
        for j in range(P.m):
            al = {i: om[(i, j)] for i in P.fac[j]}
            for p in P.fac[j]:
                Lam[(j, p)] = P.resolve(j, al, P.V[p])
        for p in range(P.n):
            fj = [j for j in range(P.m) if p in P.fac[j]]
            Phi = {}
            for k in P.nb[p]:
                Phi[k] = sum((P.Lget(Lam[(j, p)], p, k) * P.H[j] for j in fj if k in P.fac[j]), vector(QQ, d + 1))
            # (a): vertex test
            X = vector(QQ, [rng.randint(-5, 5) for _ in range(d + 1)])
            s = P.smap(om, wedge(P.V[p], X))
            assert P.in_S(s)
            for k in P.nb[p]:
                assert P.Lget(s, p, k) == Phi[k] * X, "vertex test fails"
            stat['T2'] += 1
            # proof of Theorem 5.3 (2): Phi_pk(V_k) = 0
            for k in P.nb[p]:
                assert Phi[k] * P.V[k] == 0
            # (b): diagonals
            loaded = False
            for k in P.nb[p]:
                e = tuple(sorted((p, k)))
                if e in P.edgeset: continue
                G = P.diag_face[e]
                js = [j for j in fj if k in P.fac[j]]
                assert set(js) == set(j for j in range(P.m) if G <= P.fac[j])
                vals = [P.Lget(Lam[(j, p)], p, k) for j in js]
                if Phi[k] == 0 and len(js) == d - 2:
                    assert all(v == 0 for v in vals), "step (b) fails"
                    stat['b_zero'] += 1
                elif any(v != 0 for v in vals):
                    loaded = True
                    stat['b_loaded_ok'] += 1
            allphi0 = all(Phi[k] == 0 for k in P.nb[p])
            stat['phi0' if allphi0 else 'phin0'] += 1
            # (c): mu is an incidence stress of the tangent cone (when diagonals at p are unloaded)
            if not loaded:
                edges_p = [k for k in P.nb[p] if tuple(sorted((p, k))) in P.edgeset]
                for j in fj:
                    acc = sum((P.Lget(Lam[(j, p)], p, k) * (P.w[k] - P.w[p]) for k in edges_p if k in P.fac[j]), vector(QQ, d))
                    assert acc == 0, "step (c), facet relation fails"
                stat['c_checked'] += 1
                if allphi0:
                    mu0 = all(P.Lget(Lam[(j, p)], p, k) == 0 for j in fj for k in edges_p if k in P.fac[j])
                    if vf_c[p] == 0:
                        assert mu0, "step (c): mu != 0 although the vertex figure is unobstructed"
                    stat['c_zero' if mu0 else 'c_nonzero'] += 1
                    if mu0:
                        for j in fj:
                            assert Lam[(j, p)][(p, p)] == om[(p, j)]
                        stat['star'] += 1
    res['steps'] = stat

if __name__ == '__main__':
    if len(sys.argv) == 1:
        for name in ('bipD1xD3', 'bipD1xD3p', 'bippyrprism'):
            run(name)
        sys.exit(0)
    name = sys.argv[1]
    tri = sys.argv[2] if len(sys.argv) > 2 else 'min'
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    run(name, tri, seed)
