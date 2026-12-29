"""
The removal of a simple vertex v, Q = conv(vert P - v), with lk_direct.py, each statement separately:
the matrices with zero row at v, and those with zero rows at the tetrahedral facets through v, represent
all classes; the transferred matrix is a stress of Q*; lk_P(L, M) = lk_Q(L, M').  Cases: all simple
vertices of the types with 6 or 7 vertices and g_2 >= 1 and of every 25th type with 8 vertices and
g_2 >= 1 (33 removals).  Needs the downloaded lists.

  python3 removal_lemmas.py               (10 seconds; pure Python)
"""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paths
import lk_direct, firsching
from lk_direct import Cone, nullspace, rank, cone_from_points

def stress_basis(vecs, pairs):
    n = len(vecs)
    var = sorted(pairs) + [(i, i) for i in range(n)]
    vi = {p: c for c, p in enumerate(var)}
    rows = []
    for i in range(n):
        for co in range(5):
            r = [Fr(0)] * len(var)
            for k in range(n):
                key = (min(i, k), max(i, k))
                if key in vi:
                    r[vi[key]] = vecs[k][co]
            rows.append(r)
    return [{p: v[c] for p, c in vi.items() if v[c] != 0} for v in nullspace(rows, len(var))]

def run(name, pts):
    V, H = cone_from_points(pts)
    P = Cone(V, H)
    n = P.n
    Ps = P.polar()
    g2 = len(P.sfull()) - sum(len(P.planar(t)) for t in range(len(P.G)))
    out = []
    for v in range(n):
        Fv = [j for j in range(P.m) if v in P.facets[j]]
        if len(Fv) != 4 or n == 5:
            continue
        tetr = [j for j in Fv if len(P.facets[j]) == 4]
        Ls = stress_basis(P.V, [p for p in P.adm if v not in p])
        Ms = stress_basis(P.H, [p for p in P.fadm if not (set(p) & set(tetr))])
        A = P.lk_matrix(Ls, Ms)
        rk = rank(A) if A and A[0] else 0
        # Q
        ptsQ = [p for i, p in enumerate(pts) if i != v]
        VQ, HQ = cone_from_points(ptsQ)
        Q = Cone(VQ, HQ)
        old = [i for i in range(n) if i != v]
        new = {o: t for t, o in enumerate(old)}
        fQ = {frozenset(old[i] for i in f): j for j, f in enumerate(Q.facets)}
        fmap = {}
        for j in range(P.m):
            key = P.facets[j] - {v}
            if j in tetr:
                continue
            assert key in fQ, (name, v, j)
            fmap[j] = fQ[key]
            # same form up to a positive factor
            assert rank([P.H[j], Q.H[fmap[j]]]) == 1
        scale = {j: next(P.H[j][c] / Q.H[fmap[j]][c] for c in range(5) if Q.H[fmap[j]][c] != 0) for j in fmap}
        assert all(s > 0 for s in scale.values())
        LQ = [{(new[i], new[k]): x for (i, k), x in L.items()} for L in Ls]
        MQ = []
        for M in Ms:
            d = {}
            for (j, k), x in M.items():
                a, b = fmap[j], fmap[k]
                d[(min(a, b), max(a, b))] = x * scale[j] * scale[k]
            MQ.append(d)
        # admissibility in Q and Q*, and the stress equations
        for L in LQ:
            assert all(i == k or (i, k) in Q.adm for (i, k) in L)
        for M in MQ:
            assert all(i == k or (i, k) in Q.fadm for (i, k) in M), 'pair not admissible in Q*'
            for j in range(Q.m):
                s = [Fr(0)] * 5
                for (a, b), x in M.items():
                    if a == j: s = [u + x * w for u, w in zip(s, Q.H[b])]
                    elif b == j: s = [u + x * w for u, w in zip(s, Q.H[a])]
                assert all(u == 0 for u in s)
        B = Q.lk_matrix(LQ, MQ)
        out.append((v, len(tetr), len(Ls), len(Ms), rk, A == B))
    ok = all(o[4] == g2 and o[5] for o in out)
    print(name, 'g2', g2, '(v, #tetrahedra, dim L-reps, dim M-reps, rank, lk_P==lk_Q):', out, 'OK' if ok else 'FAIL', flush=True)
    return len(out), ok

tot = 0; allok = True; npol = 0
for nn, step in ((6, 1), (7, 1), (8, 25)):
    cnt = 0
    for ln, line in enumerate(open(paths.firsching_file(nn))):
        f, f03, pts = firsching.parse(line)
        g2 = f03 - 3 * (f[0] + f[3]) + 10
        if g2 < 1: continue
        cnt += 1
        if cnt % step: continue
        k, ok = run('%d-%d' % (nn, ln + 1), [[Fr(x) for x in p] for p in pts])
        tot += k; allok &= ok; npol += 1
print('moves tested', tot, 'all ok', allok)
ok = tot > 0 and allok
print('removal_lemmas: %d polytopes, %d removals of a simple vertex, all statements hold: %s' % (npol, tot, ok))
sys.exit(0 if ok else 1)
