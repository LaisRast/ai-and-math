"""
lk_direct.py against lk_random.py or lk_fan.py, entry by entry, for lk_P and for the transpose of
lk_{P*}, with default and with random choices of orientations, vertices p, q, orders and arcs, on
42 polytopes: 4 named examples, the 15 types with 7 vertices and g_2 >= 1, and every 45th of the
types with 8 vertices and g_2 >= 1 (23 types).  Needs the downloaded lists.

  python3 compare_direct.py random        (16 seconds; needs gmpy2)
  python3 compare_direct.py fan           (16 seconds; needs the Python of SageMath)
"""
import sys, os, random
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paths
import lk_direct, firsching
mode = sys.argv[1]

def toFr(x):
    try:
        return Fr(int(x.numerator()), int(x.denominator()))
    except TypeError:
        return Fr(x)

def mat2dict(L):
    n = len(L)
    return {(i, k): toFr(L[i][k]) for i in range(n) for k in range(i, n) if L[i][k] != 0}

def cases():
    ex = lk_direct.examples()
    for k, v in ex.items():
        yield k, v
    for n, step in ((7, 1), (8, 45)):
        cnt = 0
        for ln, line in enumerate(open(paths.firsching_file(n))):
            f, f03, pts = firsching.parse(line)
            g2 = f03 - 3 * (f[0] + f[3]) + 10
            if g2 < 1:
                continue
            cnt += 1
            if cnt % step:
                continue
            yield '%d-%d f=%s g2=%d' % (n, ln + 1, f, g2), [[Fr(x) for x in p] for p in pts]

def direct(V, H, Ls, Ms, seed):
    K = lk_direct.Cone(V, H, rng=random.Random(seed) if seed is not None else None)
    K.check_lemma2()
    # every pair used by the stresses must be admissible
    for L in Ls:
        assert all(i == k or (i, k) in K.adm for (i, k) in L)
    for M in Ms:
        assert all(i == k or (i, k) in K.fadm for (i, k) in M)
    A = K.lk_matrix(Ls, Ms)
    Ks = lk_direct.Cone(H, V, rng=random.Random(seed + 7) if seed is not None else None)
    B = Ks.lk_matrix(Ms, Ls)
    return A, [list(r) for r in zip(*B)]

tot = 0; bad = 0
for name, pts in cases():
    if mode == 'random':
        import lk_random
        C = lk_random.Cone(lk_random.cone_from_points(pts), seedT=3, seedTs=4, seedside=5)
        Ls, Ms = C.stresses(), C.dual_stresses()
        ref = [[toFr(x) for x in r] for r in C.lk_matrix(Ls, Ms)]
        V, H = C.V, C.H
        Ld, Md = [mat2dict(L) for L in Ls], [mat2dict(M) for M in Ms]
    else:
        import lk_fan as lk
        P = lk.from_points([list(p) for p in pts]); D = P.dual()
        R = lk.lk_matrix(P, D)
        ref = [[toFr(R[a, b]) for b in range(D.g2)] for a in range(P.g2)]
        V = [[toFr(x) for x in v] for v in P.V]; H = [[toFr(x) for x in h] for h in P.H]
        def rows(X):
            out = []
            for a in range(X.g2):
                d = {}
                for t, (i, k) in enumerate(X.bars):
                    if X.SB[a, t] != 0: d[(i, k)] = toFr(X.SB[a, t])
                for i in range(X.n):
                    if X.SB[a, X.nb + i] != 0: d[(i, i)] = toFr(X.SB[a, X.nb + i])
                out.append(d)
            return out
        Ld, Md = rows(P), rows(D)
    res = []
    for seed in (None, 11):
        A, Bt = direct(V, H, Ld, Md, seed)
        res.append((A == ref, Bt == ref))
    rk = lk_direct.rank(ref) if ref and ref[0] else 0
    ok = all(a and b for a, b in res)
    tot += 1; bad += (not ok) or rk != len(ref)
    print(name, 'size', len(ref), 'rank', rk, 'equal (lk_P, transpose of lk_P*) for default/random choices:', res, flush=True)
print('MODE', mode, 'cases', tot, 'failures', bad)
ok = tot > 0 and bad == 0
print('compare_direct %s: %d cases, equal entry by entry and of full rank in %d: %s' % (mode, tot, tot - bad, ok))
sys.exit(0 if ok else 1)
