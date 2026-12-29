"""
Connected sums and removal of a simple vertex, with lk_random.py.  Needs gmpy2 and the downloaded lists.

  python3 operations.py removal TIMELIMIT N[,N...]   all simple vertices of all types with N vertices
                                                     and g_2 >= 1: lk_P = lk_Q entry by entry
  python3 operations.py sum TIMELIMIT COUNT          COUNT random connected sums (seed 11): lk of the
                                                     sum is the block matrix lk_1 (+) sign(det g) lk_2
Used for the text:
  python3 operations.py removal 3600 8               687 removals (30 s)
  python3 operations.py removal 3600 6,7             6 removals (1 s)
  python3 operations.py sum 3600 300                 300 sums (40 s)
A sum is accepted only if f_0, f_3 and g_2 behave as for a connected sum; the hypothesis that every
facet lies on one side of the hyperplane is not tested as such.
"""
import re, sys, time, random, collections, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paths
from lk_random import *
from examples import *
HEAD = re.compile(r'^\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])\s*$')
def census(ns, g2min=1, g2max=99):
    for n in ns:
        for ln,line in enumerate(open(paths.firsching_file(n)),1):
            m=HEAD.match(line); f=[int(m.group(i)) for i in (1,2,3,4)]; f03=int(m.group(5))
            g2=f03-3*(f[0]+f[3])+10
            if g2<g2min or g2>g2max: continue
            s = re.sub(r'QQ\((\d+)\)', r'\1', m.group(6))
            pts = [[Q(x.strip()) for x in row.split(',')] for row in s[2:-2].split('], [')]
            yield '%d-%d'%(n,ln), g2, cone_from_points(pts)

def vanish_at(M, planar, rows, size):
    """M + (planar stresses) with zero rows at the indices `rows`"""
    pos = [(a, b) for a in rows for b in range(size)]
    if all(M[a][b] == 0 for a, b in pos): return M
    A = [[P[a][b] for P in planar] for (a, b) in pos]
    B = [[-M[a][b]] for (a, b) in pos]
    x = solve(A, B, len(planar))
    return [[M[a][b] + sum(x[k][0] * planar[k][a][b] for k in range(len(planar))) for b in range(size)] for a in range(size)]

def transfer(M, imap, mu, size):
    """imap: old index -> new index or None; new = old / (mu mu)"""
    N = [[Q(0)] * size for _ in range(size)]
    for a in range(len(M)):
        for b in range(len(M)):
            if M[a][b] != 0:
                assert imap[a] is not None and imap[b] is not None, 'stress does not vanish at a removed index'
                N[imap[a]][imap[b]] = M[a][b] / (mu[a] * mu[b])
    return N

def is_stress(M, vecs, allowed):
    n = len(M)
    for a in range(n):
        for b in range(a + 1, n):
            if M[a][b] != 0 and (a, b) not in allowed: return False
    return all(sum(M[a][b] * vecs[b][c] for b in range(n)) == 0 for a in range(n) for c in range(5))

def neg(A): return [[-x for x in r] for r in A]

def removal(P, v):
    n = P.n
    vmap = [None if i == v else (i if i < v else i - 1) for i in range(n)]
    Qc = Cone([P.V[i] for i in range(n) if i != v])
    assert Qc.g2 == P.g2, 'g2 changed'
    fmap, mu, tetra = [], [], []
    for j, F in enumerate(P.F):
        if v in F and len(F) == 4:
            fmap.append(None); mu.append(Q(1)); tetra.append(j); continue
        key = tuple(sorted(vmap[i] for i in F if i != v))
        jq = Qc.F.index(key); fmap.append(jq)
        i = next(i for i in range(n) if i != v and P.S[i][j] != 0)
        mu.append(Qc.S[vmap[i]][jq] / P.S[i][j])
    LQ = Qc.stresses()
    inv = [i for i in range(n) if i != v]
    LP = []
    for L in LQ:
        X = [[Q(0)] * n for _ in range(n)]
        for a in range(n - 1):
            for b in range(n - 1):
                X[inv[a]][inv[b]] = L[a][b]
        X = psi(X, P.planar_P(), P.bars, n)
        assert is_stress(X, P.V, set(P.bars))
        LP.append(X)
    MP = P.dual_stresses()
    MQ = []
    for M in MP:
        M0 = vanish_at(M, P.planar_Pstar(), tetra, P.m)
        X = transfer(M0, fmap, mu, Qc.m)
        X = psi(X, Qc.planar_Pstar(), Qc.sbar_list, Qc.m)
        assert is_stress(X, Qc.H, set(Qc.sbar_list))
        MQ.append(X)
    AP = P.lk_matrix(LP, MP)
    AQ = Qc.lk_matrix(LQ, MQ)
    return AP == AQ, len(tetra), rank(AP, P.g2)

def simple_vertices(P):
    deg = collections.Counter()
    for a, b in P.edges: deg[a] += 1; deg[b] += 1
    return [i for i in range(P.n) if deg[i] == 4]

def simplex_facets(P):
    return [j for j in range(P.m) if len(P.F[j]) == 4]

def connected_sum(P1, j1, P2, j2, rng):
    a = list(P1.F[j1]); b = list(P2.F[j2]); rng.shuffle(b)
    c2 = [sum(v[k] for v in P2.V) for k in range(5)]
    w0 = [-sum(v[k] for v in P1.V) for k in range(5)]
    sa = [sum(P1.V[i][k] for i in a) for k in range(5)]
    s, eps = Q(rng.randint(3, 6)), Q(1, rng.randint(2, 5))
    for attempt in range(60):
        img = [s * x + eps * y for x, y in zip(sa, w0)]
        # g: b_i -> a_i, c2 -> img ;  g = Y X^{-1} with columns
        Xc = [P2.V[i] for i in b] + [c2]; Yc = [P1.V[i] for i in a] + [img]
        # solve g (5x5): g Xc[k] = Yc[k]   -> rows of g: for each output coord r: sum_c g[r][c] Xc[k][c] = Yc[k][r]
        G = solve(Xc, [[Yc[k][r] for r in range(5)] for k in range(5)], 5)   # G[c][r] = g[r][c]
        g = [[G[c][r] for c in range(5)] for r in range(5)]
        newV = [[sum(g[r][c] * P2.V[i][c] for c in range(5)) for r in range(5)] for i in range(P2.n)]
        ok = all(dot(P1.H[j1], newV[i]) < 0 for i in range(P2.n) if i not in b)
        nbr = [j for j in range(P1.m) if j != j1 and len(P1.Fset[j] & P1.Fset[j1]) == 3]
        ok = ok and all(dot(P1.H[j], newV[i]) > 0 for j in nbr for i in range(P2.n) if i not in b)
        if ok:
            V = list(P1.V) + [newV[i] for i in range(P2.n) if i not in b]
            try:
                P = Cone(V)
            except AssertionError:
                P = None
            if P is not None and P.fvec[0] == P1.n + P2.n - 4 and P.m == P1.m + P2.m - 2 and P.g2 == P1.g2 + P2.g2:
                v2 = {}
                for k, i in enumerate(b): v2[i] = a[k]
                t = P1.n
                for i in range(P2.n):
                    if i not in b: v2[i] = t; t += 1
                return P, v2, det(g)
        s *= 2; eps /= 2
    return None

def sum_test(P1, j1, P2, j2, rng):
    r = connected_sum(P1, j1, P2, j2, rng)
    if r is None: return None
    P, v2, dg = r
    v1 = {i: i for i in range(P1.n)}
    blocks = []
    Ls, Ms = [], []
    for (Pk, jk, vm) in ((P1, j1, v1), (P2, j2, v2)):
        fmap, mu = [], []
        for j, F in enumerate(Pk.F):
            if j == jk: fmap.append(None); mu.append(Q(1)); continue
            jp = P.F.index(tuple(sorted(vm[i] for i in F))); fmap.append(jp)
            i = next(i for i in range(Pk.n) if Pk.S[i][j] != 0)
            mu.append(P.S[vm[i]][jp] / Pk.S[i][j])
        assert all(x > 0 for x in mu)
        Lk, Mk = Pk.stresses(), Pk.dual_stresses()
        blocks.append(Pk.lk_matrix(Lk, Mk))
        for L in Lk:
            X = [[Q(0)] * P.n for _ in range(P.n)]
            for x in range(Pk.n):
                for y in range(Pk.n):
                    if L[x][y] != 0: X[vm[x]][vm[y]] += L[x][y]
            X = psi(X, P.planar_P(), P.bars, P.n); assert is_stress(X, P.V, set(P.bars)); Ls.append(X)
        for M in Mk:
            M0 = vanish_at(M, Pk.planar_Pstar(), [jk], Pk.m)
            X = transfer(M0, fmap, mu, P.m)
            X = psi(X, P.planar_Pstar(), P.sbar_list, P.m); assert is_stress(X, P.H, set(P.sbar_list)); Ms.append(X)
    A = P.lk_matrix(Ls, Ms)
    g1, g2 = P1.g2, P2.g2
    sg = 1 if dg > 0 else -1
    expect = [[Q(0)] * (g1 + g2) for _ in range(g1 + g2)]
    for x in range(g1):
        for y in range(g1): expect[x][y] = blocks[0][x][y]
    for x in range(g2):
        for y in range(g2): expect[g1 + x][g1 + y] = sg * blocks[1][x][y]
    return A == expect, P.fvec, P.g2, sg, rank(A, g1 + g2)

if __name__ == '__main__':
    mode = sys.argv[1]; TL = float(sys.argv[2]); t0 = time.time(); ok = False; final = ''
    if mode == 'removal':
        ns = [int(x) for x in sys.argv[3].split(',')]
        st = collections.Counter(); stopped = False
        for name, g2, V in census(ns):
            if time.time() - t0 > TL: print('STOPPED EARLY at', name); stopped = True; break
            P = Cone(V)
            for v in simple_vertices(P):
                if P.n == 5: continue
                ok, q, rk = removal(P, v)
                st['moves'] += 1; st['q=%d' % q] += 1; st['compatible' if ok else 'INCOMPATIBLE'] += 1
                if not ok: print('INCOMPATIBLE', name, v)
            st['types'] += 1
        for k in sorted(st): print('%s\t%d' % (k, st[k]))
        ok = (not stopped) and st['moves'] > 0 and st['compatible'] == st['moves']
        final = 'operations removal %s: %d types, %d removals of a simple vertex, compatible %d, complete: %s' % (sys.argv[3], st['types'], st['moves'], st['compatible'], ok)
    if mode == 'sum':
        rng = random.Random(11)
        pool = [(name, Cone(V)) for name, g2, V in census([6, 7])]
        pool += [('cross', Cone(ex_cross())), ('cross-pert', Cone(ex_cross_pert())), ('bip-first', Cone(ex_bip_first())), ('bip-generic', Cone(ex_bip_generic()))]
        # also summands with g2 = 0: the simplex and a bipyramid over a tetrahedron
        pool = [(nm, P) for nm, P in pool if simplex_facets(P)]
        print('pool with simplex facets:', len(pool))
        st = collections.Counter()
        while time.time() - t0 < TL and st['sums'] < int(sys.argv[3]):
            (n1, P1), (n2, P2) = rng.choice(pool), rng.choice(pool)
            r = sum_test(P1, rng.choice(simplex_facets(P1)), P2, rng.choice(simplex_facets(P2)), rng)
            if r is None: st['construction failed'] += 1; continue
            ok, f, g2, sg, rk = r
            st['sums'] += 1; st['block diagonal as predicted' if ok else 'NOT AS PREDICTED'] += 1; st['det g %+d' % sg] += 1
            st['nondegenerate' if rk == g2 else 'DEGENERATE'] += 1
            st['f0=%02d' % f[0]] += 1; st['g2=%d' % g2] += 1
            print(n1, '#', n2, 'f', f, 'g2', g2, 'det g sign', sg, 'ok', ok, 'rank', rk, flush=True)
        for k in sorted(st): print('%s\t%d' % (k, st[k]))
        N = int(sys.argv[3])
        ok = st['sums'] == N and st['block diagonal as predicted'] == N and st['nondegenerate'] == N
        final = 'operations sum: %d connected sums, block diagonal as predicted %d, nondegenerate %d: %s' % (st['sums'], st['block diagonal as predicted'], st['nondegenerate'], ok)
    print('time %.1f' % (time.time() - t0))
    print(final)
    sys.exit(0 if ok else 1)
