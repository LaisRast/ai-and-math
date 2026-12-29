"""
Tests of the steps of the proof that lk is perfect, for a polytope together with its polar and for
random triangulations of the 2-faces.

  python3 proof_steps.py named [NAME ...]    41 named examples                               (80 s)
  python3 proof_steps.py dependent           the 126 realizations with dependent incidence
                                             equations; needs the downloaded lists           (75 s)
  python3 proof_steps.py random 90           90 random polytopes with vertices among those of the
                                             4-cube, of the 24-cell, or of the 32 points of
                                             {-1,0,1}^4 with three non-zero coordinates      (70 s)
  python3 proof_steps.py control             control: condition (ii) for adjacent facets only, on
                                             four examples; three of them must fail          (30 s)

 T1  an aligned chain with aligned boundary is 0
 T2  the space of the chains with (i) and (ii) has dimension 6 f_3, and its map to S(P) is 0
 T3  rank lk = g_2(P) = g_2(P*); lk_{P*} is the transpose with the sign +
 T4a Steps 1 and 2 of the absorption of a normalized chain, at every vertex v;
     expected dimension 3 f_3(v) + 4 #tau(v) in the lifted form
 T4b Steps 3 and 4, at every facet F; expected dimension 6 + 3 f_2(F) + 3 f_0(F)
 T5  the edge graph and the triangulated framework of every facet have no self-stress
 T6  the determinant in the proof of the symmetry is positive (2 x 60 random choices)

The facets, 2-faces, triangulations, incidence numbers and paths are taken from lk_random.py.  The
nullities are computed modulo p = 2^31 - 1 (numpy, exact).  For every test the expected dimension is
a proved lower bound of the dimension over Q, and the nullity modulo p is at least the nullity
over Q; so equality modulo p proves equality over Q.  The rank of lk is computed over Q.
"""
import sys, os, itertools, random, time, re
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paths
import numpy as np
import lk_random
from lk_random import Cone, Q, cone_from_points, matdet
from lk_random import rank as qrank, det as qdet, psi

P = 2147483647
PAIRS = list(itertools.combinations(range(5), 2))
TRIPLES = list(itertools.combinations(range(5), 3))


def modp(x):
    x = Q(x)
    d = int(x.denominator) % P
    assert d != 0
    return int(x.numerator) % P * pow(d, P - 2, P) % P


def rank_mod(rows, ncols):
    """rank mod P of a list of sparse rows (dicts col -> int)"""
    m = len(rows)
    if m == 0 or ncols == 0:
        return 0
    A = np.zeros((m, ncols), dtype=np.int64)
    for i, r in enumerate(rows):
        for c, x in r.items():
            A[i, c] = x % P
    r = 0
    for c in range(ncols):
        if r == m:
            break
        nz = np.nonzero(A[r:, c])[0]
        if len(nz) == 0:
            continue
        p = r + nz[0]
        if p != r:
            A[[r, p]] = A[[p, r]]
        inv = pow(int(A[r, c]), P - 2, P)
        A[r, c:] = A[r, c:] * inv % P
        idx = r + 1 + np.nonzero(A[r + 1:, c])[0]
        if len(idx):
            f = A[idx, c].copy()
            A[np.ix_(idx, range(c, ncols))] = (A[idx, c:] - (f[:, None] * A[r, c:][None, :]) % P) % P
        r += 1
    return r


def w2(u, v):
    return [(u[a] * v[b] - u[b] * v[a]) % P for a, b in PAIRS]


def w3_vec_biv(v, x):
    """v ^ x, v vector, x bivector (Pluecker, PAIRS) -> trivector (TRIPLES), as linear map: returns matrix 10x10 [trip][pair]"""
    M = [[0] * 10 for _ in range(10)]
    for ti, (a, b, c) in enumerate(TRIPLES):
        # (v ^ e_p ^ e_q) coefficient on e_a e_b e_c
        M[ti][PAIRS.index((b, c))] = v[a] % P
        M[ti][PAIRS.index((a, c))] = (-v[b]) % P
        M[ti][PAIRS.index((a, b))] = v[c] % P
    return M


def iota(h):
    """contraction i_h : L2 W -> W, i_h(x ^ y) = h(x) y - h(y) x ; matrix 5x10"""
    M = [[0] * 10 for _ in range(5)]
    for pi, (a, b) in enumerate(PAIRS):
        M[b][pi] = h[a] % P
        M[a][pi] = (-h[b]) % P
    return M


def wedge_vec(v):
    """w -> v ^ w : W -> L2 W, matrix 10x5"""
    M = [[0] * 5 for _ in range(10)]
    for pi, (a, b) in enumerate(PAIRS):
        M[pi][b] = v[a] % P
        M[pi][a] = (-v[b]) % P
    return M


def matmul(A, B):
    return [[sum(a * b for a, b in zip(r, c)) % P for c in zip(*B)] for r in A]


class Mod:
    def __init__(self, C):
        self.C = C
        self.V = [[modp(x) for x in v] for v in C.V]
        self.H = [[modp(x) for x in h] for h in C.H]
        self.nt, self.nb = len(C.tri), len(C.bars)
        self.tri_of_bar = [[] for _ in range(self.nb)]
        for bi in range(self.nb):
            for ti in range(self.nt):
                s = C.d2[bi][ti]
                if s:
                    self.tri_of_bar[bi].append((ti, s))
        self.eset = set(C.edges)

    # ---------- T1
    def K(self):
        C, V = self.C, self.V
        cols = 3 * self.nt + self.nb
        rows = []
        wed = [[w2(V[a], V[b]), w2(V[a], V[c]), w2(V[b], V[c])] for (a, b, c) in C.tri]
        for bi, (i, k) in enumerate(C.bars):
            ve = w2(V[i], V[k])
            for comp in range(10):
                r = {}
                for ti, s in self.tri_of_bar[bi]:
                    for u in range(3):
                        r[3 * ti + u] = s * wed[ti][u][comp]
                r[3 * self.nt + bi] = -ve[comp]
                rows.append(r)
        return cols - rank_mod(rows, cols)

    # ---------- T2
    def pair_rows(self, rng, offset=lambda ti: 10 * ti, only_vertex=None):
        C, H = self.C, self.H
        rows = []
        for e, cyc in C.around.items():
            if only_vertex is not None and only_vertex not in e:
                continue
            R = len(cyc)
            for p in range(R):
                for q in range(p + 1, R):
                    if os.environ.get('NEG') and not (q == p + 1 or (p == 0 and q == R - 1)):
                        continue      # negative control: only adjacent facets (edges of P*)
                    hh = w2(H[cyc[p]], H[cyc[q]])
                    r = {}
                    for (x, y, ti) in C.path_around(e, p, q, rng.randrange(2)):
                        s = C.inc[(y, ti)]
                        o = offset(ti)
                        for u in range(10):
                            r[o + u] = (r.get(o + u, 0) + s * hh[u]) % P
                    rows.append(r)
        return rows

    def Z(self, rng):
        C, V = self.C, self.V
        ncY = 10 * self.nt
        rowsA, rows0 = [], []
        for bi, (a, b) in enumerate(C.bars):
            ve = w2(V[a], V[b])
            for comp in range(10):
                r = {}
                for ti, s in self.tri_of_bar[bi]:
                    r[10 * ti + comp] = s
                rows0.append(dict(r))
                r[ncY + bi] = -ve[comp]
                rowsA.append(r)
        pr = self.pair_rows(rng)
        nullA = ncY + self.nb - rank_mod(rowsA + pr, ncY + self.nb)
        null0 = ncY - rank_mod(rows0 + pr, ncY)
        return nullA, null0     # dim Z, dim {Y in Z : dY = 0};  difference = dim of the image in S(P)

    # ---------- T4a
    def vertex_local(self, v, rng):
        C, V = self.C, self.V
        tv = [ti for ti, t in enumerate(C.tri) if v in t]
        pos = {ti: k for k, ti in enumerate(tv)}
        cols = 10 * len(tv)
        Wv = w3_vec_biv(V[v], None)
        rows = []
        for bi, (a, b) in enumerate(C.bars):
            if v not in (a, b):
                continue
            for comp in range(10):       # V_v ^ (sum_tau [tau:bar] Y(tau)) = 0
                r = {}
                for ti, s in self.tri_of_bar[bi]:
                    assert ti in pos
                    for u in range(10):
                        if Wv[comp][u]:
                            r[10 * pos[ti] + u] = s * Wv[comp][u] % P
                rows.append(r)
        rows += self.pair_rows(rng, offset=lambda ti: 10 * pos[ti], only_vertex=v)
        fv = len(C.vf[v])
        return cols - rank_mod(rows, cols), 3 * fv + 4 * len(tv), fv, len(tv)

    # ---------- T4b
    def facet_local(self, j):
        C, V, H = self.C, self.V, self.H
        Gs = [gi for gi, pr in enumerate(C.Gfac) if j in pr]
        verts = list(C.F[j])
        nG, nV = len(Gs), len(verts)
        cols = 10 * (nG + nV)
        iF = iota(H[j])
        rows = []
        for k in range(nG + nV):          # all variables in L2 W_F
            for comp in range(5):
                rows.append({10 * k + u: iF[comp][u] for u in range(10) if iF[comp][u]})
        for gk, gi in enumerate(Gs):
            jj = [x for x in C.Gfac[gi] if x != j][0]
            iG = iota(H[jj])
            for vk, v in enumerate(verts):
                if v not in C.G[gi]:
                    continue
                Mx = matmul(wedge_vec(V[v]), iG)     # 10x10 : xi -> V_v ^ i_{h_G} xi
                for comp in range(10):
                    r = {}
                    for u in range(10):
                        if Mx[comp][u]:
                            r[10 * gk + u] = Mx[comp][u]
                            r[10 * (nG + vk) + u] = (-Mx[comp][u]) % P
                    if r:
                        rows.append(r)
        return cols - rank_mod(rows, cols), 6 + 3 * nG + 3 * nV, nG, nV

    # ---------- T5
    def facet_stress(self, j):
        C, V = self.C, self.V
        verts = list(C.F[j])
        fs = set(verts)
        out = []
        for bars in ([b for b in C.edges if set(b) <= fs], [b for b in C.bars if set(b) <= fs]):
            var = {b: k for k, b in enumerate(bars)}
            for k, v in enumerate(verts):
                var[(v, v)] = len(bars) + k
            rows = []
            for v in verts:
                for comp in range(5):
                    r = {var[(v, v)]: V[v][comp]}
                    for (a, b) in bars:
                        if a == v:
                            r[var[(a, b)]] = V[b][comp]
                        elif b == v:
                            r[var[(a, b)]] = V[a][comp]
                    rows.append(r)
            out.append((len(var) - rank_mod(rows, len(var)), len(bars), len(verts)))
        return out


def flag_dets(C, rng, nflags=60):
    """exact sign of det (H_beta(V_alpha)), alpha = (a,b,c,p,q), beta = (j,k,m,r,s):
       e = ab edge of the 2-face G = F_j cap F_k, c in G - e, p in F_k - G, q in F_j - G,
       F_m contains e, m != j,k;  F_r contains b, not a;  F_s does not contain b."""
    bad = 0
    tot = 0
    flags = []
    for gi, cyc in enumerate(C.G):
        for x in range(len(cyc)):
            flags.append((gi, cyc[x], cyc[(x + 1) % len(cyc)]))
            flags.append((gi, cyc[(x + 1) % len(cyc)], cyc[x]))
    rng.shuffle(flags)
    for gi, a, b in flags[:nflags]:
        for (j, k) in (C.Gfac[gi], C.Gfac[gi][::-1]):
            e = (min(a, b), max(a, b))
            c = rng.choice([x for x in C.G[gi] if x not in (a, b)])
            p = rng.choice([x for x in C.F[k] if x not in C.G[gi]])
            q = rng.choice([x for x in C.F[j] if x not in C.G[gi]])
            m = rng.choice([x for x in C.edge_facets[e] if x not in (j, k)])
            r = rng.choice([x for x in C.vf[b] if x not in C.vf[a]])
            s = rng.choice([x for x in range(C.m) if x not in C.vf[b]])
            M = [[C.S[al][be] for be in (j, k, m, r, s)] for al in (a, b, c, p, q)]
            d = qdet(M)
            tot += 1
            if not d > 0:
                bad += 1
    return tot, bad


def dual_sign(C0):
    """the exchange of roles, as in invariance.py: lk_{P*}(M, L) against lk_P(L, M)"""
    Ls = C0.stresses(); Ms = C0.dual_stresses()
    A0 = C0.lk_matrix(Ls, Ms)
    D = Cone(C0.H)
    perm = []
    for k in range(D.m):
        i = [i for i in range(C0.n) if tuple(sorted(C0.vf[i])) == D.F[k]]
        assert len(i) == 1
        perm.append(i[0])
    nu = []
    for k in range(D.m):
        i = perm[k]
        j = next(j for j in range(C0.m) if C0.S[i][j] != 0)
        nu.append(D.S[j][k] / C0.S[i][j])
    assert all(x > 0 for x in nu)
    MD = [psi(M, D.planar_P(), D.bars, D.n) for M in Ms]
    LDraw = [[[L[perm[a]][perm[b]] / (nu[a] * nu[b]) for b in range(D.m)] for a in range(D.m)] for L in Ls]
    LD = [psi(L, D.planar_Pstar(), D.sbar_list, D.m) for L in LDraw]
    B = [list(r) for r in zip(*D.lk_matrix(MD, LD))]
    neg = [[-x for x in r] for r in A0]
    return A0, ('+' if B == A0 else ('-' if B == neg else 'NEITHER')), D


FAIL = []


def kind(C):
    simp = all(len(f) == 4 for f in C.F)
    simple = all(len(v) == 4 for v in C.vf)
    # facets that are not simple 3-polytopes / not simplicial; vertex figures likewise
    nsf = 0
    ntf = 0
    for j, F in enumerate(C.F):
        if any(sum(1 for gi, pr in enumerate(C.Gfac) if j in pr and v in C.G[gi]) != 3 for v in F):
            nsf += 1
        if any(len(C.G[gi]) > 3 for gi, pr in enumerate(C.Gfac) if j in pr):
            ntf += 1
    return ('simplicial' if simp else 'simple' if simple else 'general'), nsf, ntf


def run(name, V, seed=0, do_dual=True, level=2, verbose=True):
    """level 1: T1, T2, T3 for P;  level 2: + T4a, T4b, T5, T6, and T1, T2 for P*"""
    t0 = time.time()
    rng = random.Random(seed)
    C = Cone(V, seedT=seed + 11)          # random triangulation of the 2-faces of P
    kd, nsf, ntf = kind(C)
    ok = True
    msg = []
    A0, sg, D = dual_sign(Cone(V)) if do_dual else (None, 'skipped', Cone(C.H, seedT=seed + 12))
    if do_dual:
        rk = qrank(A0, C.g2) if C.g2 else 0
        assert D.g2 == C.g2, 'g2(P) != g2(P*) by the f03 formula?'
        t3 = (rk == C.g2) and (sg == '+' or C.g2 == 0)
        ok &= t3
        msg.append('T3 rank lk %d g2 %d dual %s' % (rk, C.g2, sg))
        D = Cone(C.H, seedT=seed + 12)
    for tag, CC in (('P', C), ('P*', D)):
        if tag == 'P*' and level < 2:
            continue
        Mo = Mod(CC)
        k = Mo.K()
        zA, z0 = Mo.Z(rng)
        good = (k == 0 and zA == 6 * CC.m and z0 == 6 * CC.m)
        ok &= good
        msg.append('%s: T1 dimK %d | T2 dimZ %d 6f3 %d image-in-S %d' % (tag, k, zA, 6 * CC.m, zA - z0))
        if level >= 2:
            b4a = [(v,) + Mo.vertex_local(v, rng) for v in range(CC.n)]
            bad = [x for x in b4a if x[1] != x[2]]
            ok &= not bad
            msg.append('T4a vertices %d bad %s' % (len(b4a), bad))
            b4b = [(j,) + Mo.facet_local(j) for j in range(CC.m)]
            bad = [x for x in b4b if x[1] != x[2]]
            ok &= not bad
            msg.append('T4b facets %d bad %s' % (len(b4b), bad))
            b5 = [(j, Mo.facet_stress(j)) for j in range(CC.m)]
            bad = [x for x in b5 if x[1][0][0] != 0 or x[1][1][0] != 0 or x[1][1][1] != 3 * x[1][1][2] - 6]
            ok &= not bad
            msg.append('T5 bad %s' % bad)
            tot, bd = flag_dets(CC, rng)
            ok &= bd == 0
            msg.append('T6 flags %d nonpositive %d' % (tot, bd))
    if not ok:
        FAIL.append((name, [[str(x) for x in v] for v in V], msg))
    if verbose:
        print('%s | f %s g2 %d %s, facets not simple %d, facets with non-triangular 2-face %d, max vertex degree %d | %s | %s | %.1fs'
              % (name, C.fvec, C.g2, kd, nsf, ntf, max(sum(1 for e in C.edges if v in e) for v in range(C.n)),
                 ' ; '.join(msg), 'OK' if ok else 'FAIL', time.time() - t0), flush=True)
    return ok


# ------------------------------------------------------------------ examples
F_ = Q


def ngon(k):
    return [(F_(2 * t, 1 + t * t), F_(1 - t * t, 1 + t * t)) for t in [F_(i, 1) for i in range(-(k // 2), k - (k // 2))]]


def prod(A, B):
    return [tuple(a) + tuple(b) for a in A for b in B]


def centroid(P3):
    n = len(P3)
    return tuple(sum(F_(p[i]) for p in P3) / n for i in range(3))


def pyr(P3, shift=(F_(1, 17), F_(-1, 13), F_(1, 19))):
    c = centroid(P3)
    return [tuple(p) + (0,) for p in P3] + [tuple(c[i] + shift[i] for i in range(3)) + (1,)]


def bip(P3, shift=(F_(1, 17), F_(-1, 13), F_(1, 19))):
    c = centroid(P3)
    return [tuple(p) + (0,) for p in P3] + [tuple(c[i] + shift[i] for i in range(3)) + (1,),
                                             tuple(c[i] - shift[i] / 2 for i in range(3)) + (-1,)]


def prism(P3):
    return [tuple(p) + (0,) for p in P3] + [tuple(p) + (1,) for p in P3]


cubo = sorted(set(pp for s in itertools.product([1, -1], repeat=2) for pp in itertools.permutations((s[0], s[1], 0))))
rhombdod = list(itertools.product([1, -1], repeat=3)) + [tuple(s * (2 if k == i else 0) for k in range(3)) for i in range(3) for s in (1, -1)]
antiprism = [(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0), (F_(7, 5), 0, 1), (-F_(7, 5), 0, 1), (0, F_(7, 5), 1), (0, -F_(7, 5), 1)]
elongpyr = list(itertools.product([0, 1], repeat=3)) + [(F_(1, 2), F_(1, 2), F_(3, 2))]
augprism = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1), (0, 1, 1), (F_(4, 5), F_(4, 5), F_(1, 2))]
pent = [(0, 0), (2, 0), (3, 2), (1, 3), (-1, 2)]
hexa = [(0, 0), (2, 0), (3, 1), (3, 3), (1, 4), (-1, 2)]
pentpyr = [p + (0,) for p in pent] + [(1, 1, 2)]
hexpyr = [p + (0,) for p in hexa] + [(1, 2, 2)]
hexprismpyr = [p + (0,) for p in hexa] + [p + (1,) for p in hexa] + [(F_(3, 2), F_(3, 2), 2)]
sqpyr = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (F_(1, 3), F_(1, 2), 1)]
octa = [tuple((s if k == i else 0) for k in range(3)) for i in range(3) for s in (1, -1)]
c24 = [p for p in itertools.product([-1, 0, 1], repeat=4) if sum(abs(x) for x in p) == 2]
c32 = [p for p in itertools.product([-1, 0, 1], repeat=4) if sum(abs(x) for x in p) == 3]


def freesum(A, B):
    ca = tuple(sum(F_(p[i]) for p in A) / len(A) for i in range(2))
    cb = tuple(sum(F_(p[i]) for p in B) / len(B) for i in range(2))
    return [tuple(F_(p[i]) - ca[i] for i in range(2)) + (0, 0) for p in A] + [(0, 0) + tuple(F_(p[i]) - cb[i] for i in range(2)) for p in B]


def cyclic(n):
    return [(t, t ** 2, t ** 3, t ** 4) for t in range(n)]


NAMED = {}
for nm, P3 in (('cuboctahedron', cubo), ('rhombic dodecahedron', rhombdod), ('square antiprism', antiprism),
               ('elongated square pyramid', elongpyr), ('augmented prism', augprism), ('pentagonal pyramid', pentpyr),
               ('hexagonal pyramid', hexpyr), ('hexagonal prism + pyramid', hexprismpyr), ('square pyramid', sqpyr),
               ('octahedron', octa)):
    NAMED['pyr(%s)' % nm] = (lambda P3=P3: cone_from_points(pyr(P3)))
    NAMED['bipyr(%s)' % nm] = (lambda P3=P3: cone_from_points(bip(P3)))
    NAMED['prism(%s)' % nm] = (lambda P3=P3: cone_from_points(prism(P3)))
NAMED['square x pentagon'] = lambda: cone_from_points(prod(ngon(4), pent))
NAMED['pentagon x pentagon'] = lambda: cone_from_points(prod(pent, pent))
NAMED['pentagon x hexagon'] = lambda: cone_from_points(prod(pent, hexa))
NAMED['triangle x hexagon'] = lambda: cone_from_points(prod([(0, 0), (1, 0), (0, 1)], hexa))
NAMED['24-cell'] = lambda: cone_from_points(c24)
NAMED['hypersimplex(5,2)'] = lambda: [[Q(1 if i in s else 0) for i in range(5)] for s in itertools.combinations(range(5), 2)]
NAMED['cyclic C4(8)'] = lambda: cone_from_points(cyclic(8))
NAMED['cyclic C4(9)'] = lambda: cone_from_points(cyclic(9))
NAMED['free sum pentagon+square'] = lambda: cone_from_points(freesum(pent, [(0, 0), (1, 0), (1, 1), (0, 1)]))
NAMED['free sum hexagon+pentagon'] = lambda: cone_from_points(freesum(hexa, pent))
NAMED['free sum triangle+hexagon'] = lambda: cone_from_points(freesum([(0, 0), (1, 0), (0, 1)], hexa))


def special_random(rng, pool, n):
    """n points of a pool of points in convex position, spanning R^4"""
    while True:
        pts = rng.sample(pool, n)
        M = [[Q(1)] + [Q(x) for x in p] for p in pts]
        if qrank(M, 5) == 5:
            return pts


HEAD = re.compile(r'^\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])\s*$')


def census_dependent():
    want = set()
    for ln in open(paths.data_file('dependent-incidence-equations.tsv')).read().split('\n')[1:]:
        c = ln.split('\t')
        if len(c) > 4 and int(c[4]) > 0:
            want.add((int(c[0]), int(c[1])))
    out = []
    for n in sorted(set(x[0] for x in want)):
        with open(paths.firsching_file(n)) as fh:
            for ln, line in enumerate(fh, 1):
                if (n, ln) not in want:
                    continue
                m = HEAD.match(line)
                s = re.sub(r'QQ\((\d+)\)', r'\1', m.group(6))
                pts = [[Q(x.strip()) for x in row.split(',')] for row in s[2:-2].split('], [')]
                out.append(('census n=%d line %d' % (n, ln), cone_from_points(pts)))
    return out


if __name__ == '__main__':
    mode = sys.argv[1]
    t00 = time.time()
    nok = ntot = 0
    NEGNAMES = ['bipyr(cuboctahedron)', 'prism(octahedron)', 'pyr(rhombic dodecahedron)', '24-cell']
    if mode == 'control':
        os.environ['NEG'] = '1'
    if mode in ('named', 'control'):
        names = NEGNAMES if mode == 'control' else (sys.argv[2:] or list(NAMED))
        for nm in names:
            try:
                r = run(nm, NAMED[nm](), seed=len(nm))
            except AssertionError as ex:
                print(nm, 'CONSTRUCTION/ASSERTION ERROR', repr(ex), flush=True)
                FAIL.append((nm, 'assertion', repr(ex)))
                r = False
            ntot += 1
            nok += r
    elif mode == 'dependent':
        lst = census_dependent()
        print('dependent realizations:', len(lst), flush=True)
        for nm, V in lst:
            r = run(nm, V, seed=ntot, verbose=(ntot % 10 == 0))
            ntot += 1
            nok += r
    elif mode == 'random':
        cnt = int(sys.argv[2])
        rng = random.Random(2026)
        cube01 = list(itertools.product([0, 1], repeat=4))
        pools = (('0/1', cube01), ('sub-24-cell', c24), ('norm3', c32))
        for i in range(cnt):
            pn, pool = pools[i % 3]
            n = rng.randint(8, 10)
            pts = special_random(rng, pool, n)
            nm = 'random %s n=%d #%d %s' % (pn, n, i, pts)
            try:
                r = run(nm, cone_from_points(pts), seed=i)
            except AssertionError as ex:
                print(nm, 'ASSERTION ERROR', repr(ex), flush=True)
                FAIL.append((nm, 'assertion', repr(ex)))
                r = False
            ntot += 1
            nok += r
    print('SUMMARY mode %s: %d of %d OK; failures: %d; time %.1fs' % (mode, nok, ntot, len(FAIL), time.time() - t00))
    for f in FAIL:
        print('FAILURE', f)
    if mode == 'control':
        dims = {}
        for f in FAIL:
            mm = re.search(r'T2 dimZ (\d+) 6f3 (\d+)', ' ; '.join(f[2]))      # the part for P
            dims[f[0]] = (int(mm.group(1)), int(mm.group(2)))
        ok = (dims == {'bipyr(cuboctahedron)': (216, 168), 'prism(octahedron)': (66, 60), 'pyr(rhombic dodecahedron)': (84, 78)}
              and nok == 1 and ntot == 4)
        print('proof_steps control: dim Z / 6 f_3 = %s (bipyramid over the cuboctahedron), %s (prism over the octahedron), '
              '%s (pyramid over the rhombic dodecahedron), 144/144 (24-cell, passes): %s'
              % tuple(['%d/%d' % dims.get(nm, (0, 0)) for nm in NEGNAMES[:3]] + [ok]))
    else:
        ok = ntot > 0 and nok == ntot and not FAIL
        print('proof_steps %s: %d of %d polytopes (each with its polar) pass all tests: %s' % (mode, nok, ntot, ok))
    sys.exit(0 if ok else 1)
