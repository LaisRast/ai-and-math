"""
Third implementation of the linking pairing lk, on the untriangulated complex X_0, exactly as in
the definition.  Pure Python (fractions.Fraction).  Library; imports nothing of this folder.
"""
from fractions import Fraction as Fr
from itertools import combinations
import random

PAIRS = [(p, q) for p in range(5) for q in range(p + 1, 5)]


def det(M):
    M = [list(map(Fr, r)) for r in M]
    n = len(M)
    d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return Fr(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] / M[c][c]
                for k in range(c, n):
                    M[r][k] -= f * M[c][k]
    return d


def sgn(x):
    return (x > 0) - (x < 0)


def rref(M, ncols):
    M = [list(map(Fr, r)) for r in M]
    piv = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
        if r == len(M):
            break
    return M[:r], piv


def rank(M):
    if not M:
        return 0
    return len(rref(M, len(M[0]))[1])


def nullspace(M, ncols):
    R, piv = rref(M, ncols) if M else ([], [])
    free = [c for c in range(ncols) if c not in piv]
    out = []
    for f in free:
        v = [Fr(0)] * ncols
        v[f] = Fr(1)
        for i, c in enumerate(piv):
            v[c] = -R[i][f]
        out.append(v)
    return out


def solve(M, rhs, ncols):
    """one solution x of M x = rhs (M: list of rows); raises if inconsistent"""
    A = [list(r) + [b] for r, b in zip(M, rhs)]
    R, piv = rref(A, ncols + 1)
    if ncols in piv:
        raise ValueError("inconsistent")
    x = [Fr(0)] * ncols
    for i, c in enumerate(piv):
        x[c] = R[i][ncols]
    return x


def wedge(x, y):
    return [x[p] * y[q] - x[q] * y[p] for p, q in PAIRS]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


class Cone:
    """(W, C, V, H) with orientation o = sign of det in the given coordinates.
    V: n vectors of Q^5 (extreme rays), H: m vectors (facet forms, H>=0 on C)."""

    def __init__(self, V, H, rng=None, osign=1):
        self.V = [list(map(Fr, v)) for v in V]
        self.H = [list(map(Fr, h)) for h in H]
        self.n, self.m = len(V), len(H)
        self.osign = osign
        self.rng = rng
        V, H = self.V, self.H
        S = [[dot(H[j], V[i]) for j in range(self.m)] for i in range(self.n)]
        assert all(x >= 0 for r in S for x in r)
        self.S = S
        self.facets = [frozenset(i for i in range(self.n) if S[i][j] == 0) for j in range(self.m)]
        # 2-faces: intersections of two facets of rank 3
        tf = {}
        for j, k in combinations(range(self.m), 2):
            I = self.facets[j] & self.facets[k]
            if len(I) >= 3 and rank([V[i] for i in I]) == 3:
                assert I not in tf, "2-face in more than two facets"
                tf[I] = (j, k)
        self.G = list(tf.keys())
        self.Gfac = [tf[g] for g in self.G]
        # edges
        self.edges = []
        self.efac = []
        for i, k in combinations(range(self.n), 2):
            com = [j for j in range(self.m) if i in self.facets[j] and k in self.facets[j]]
            if len(com) >= 3:
                I = frozenset.intersection(*[self.facets[j] for j in com])
                if I == frozenset((i, k)):
                    # orientation of the edge: an ordered pair
                    e = (i, k)
                    if rng and rng.random() < 0.5:
                        e = (k, i)
                    self.edges.append(e)
                    self.efac.append(com)
        self.eidx = {frozenset(e): t for t, e in enumerate(self.edges)}
        # cyclic order of each 2-face, and its orientation (ordered triple)
        self.Gcyc = []
        self.Gor = []
        for g in self.G:
            ed = [e for e in self.eidx if e <= g]
            assert len(ed) == len(g)
            nb = {v: [] for v in g}
            for e in ed:
                a, b = tuple(e)
                nb[a].append(b)
                nb[b].append(a)
            start = min(g)
            cyc = [start, nb[start][0]]
            while len(cyc) < len(g):
                x = cyc[-1]
                y = [w for w in nb[x] if w != cyc[-2]][0]
                cyc.append(y)
            self.Gcyc.append(cyc)
            tri = cyc[:3]
            if rng:
                tri = rng.sample(sorted(g), 3)
            self.Gor.append(tuple(tri))
        self.gidx = {g: t for t, g in enumerate(self.G)}
        # incidence numbers
        self.FG = {}  # (facet j, 2-face t) -> [F:G]
        self.Ge = {}  # (2-face t, edge s) -> [G:e]
        for t, g in enumerate(self.G):
            a, b, c = self.Gor[t]
            for j in self.Gfac[t]:
                p = self._pick(self.facets[j] - g)
                q = self._pick(set(range(self.n)) - self.facets[j])
                self.FG[(j, t)] = self.o(V[a], V[b], V[c], V[p], V[q])
            j = self.Gfac[t][0]
            u = V[min(self.facets[j] - g)]
            w = V[min(set(range(self.n)) - self.facets[j])]
            for e, s in self.eidx.items():
                if e <= g:
                    x, y = self.edges[s]
                    p = self._pick(g - e)
                    self.Ge[(t, s)] = self.o(V[x], V[y], V[p], u, w) * self.o(V[a], V[b], V[c], u, w)
        # boundary matrix d2: edges x 2-faces
        self.d2 = [[0] * len(self.G) for _ in self.edges]
        for (t, s), v in self.Ge.items():
            self.d2[s][t] = v
        # admissible pairs of vertices
        self.adm = {}
        for i, k in combinations(range(self.n), 2):
            gs = [t for t, g in enumerate(self.G) if i in g and k in g]
            if gs:
                self.adm[(i, k)] = gs
        # facets around each edge in cyclic order
        self.ecyc = []
        for s, e in enumerate(self.edges):
            com = self.efac[s]
            adjf = {j: [] for j in com}
            for t, g in enumerate(self.G):
                if frozenset(e) <= g:
                    j, k = self.Gfac[t]
                    adjf[j].append(k)
                    adjf[k].append(j)
            assert all(len(x) == 2 for x in adjf.values())
            cyc = [com[0], adjf[com[0]][0]]
            while len(cyc) < len(com):
                x = cyc[-1]
                cyc.append([w for w in adjf[x] if w != cyc[-2]][0])
            self.ecyc.append(cyc)
        # admissible pairs of facets: pairs with a common edge
        self.fadm = {}
        for s in range(len(self.edges)):
            for j, k in combinations(sorted(self.efac[s]), 2):
                self.fadm.setdefault((j, k), []).append(s)

    def _pick(self, S):
        S = sorted(S)
        return self.rng.choice(S) if self.rng else S[0]

    def o(self, *vs):
        d = sgn(det(list(vs)))
        assert d != 0
        return d * self.osign

    def polar(self, rng=None):
        # (W*, C^vee, H, V) with the dual orientation o*
        return Cone(self.H, self.V, rng=rng, osign=self.osign)

    # ---- checks of Lemma 2
    def check_lemma2(self):
        # dd=0 at (F,e); [F:G] = -[F':G]; d1 d2 = 0
        for t in range(len(self.G)):
            j, k = self.Gfac[t]
            assert self.FG[(j, t)] == -self.FG[(k, t)]
        for j in range(self.m):
            for s, e in enumerate(self.edges):
                if frozenset(e) <= self.facets[j]:
                    tot = sum(self.FG[(j, t)] * self.Ge[(t, s)] for t in range(len(self.G))
                              if (j, t) in self.FG and (t, s) in self.Ge)
                    assert tot == 0
        for t in range(len(self.G)):
            acc = {}
            for s, (a, b) in enumerate(self.edges):
                if (t, s) in self.Ge:
                    acc[b] = acc.get(b, 0) + self.Ge[(t, s)]
                    acc[a] = acc.get(a, 0) - self.Ge[(t, s)]
            assert all(v == 0 for v in acc.values())
        # Lemma 2.3
        for s in range(len(self.edges)):
            vals = set()
            cyc = self.ecyc[s]
            R = len(cyc)
            for x in range(R):
                t = self.gidx[self.facets[cyc[x - 1]] & self.facets[cyc[x]]]
                vals.add(self.FG[(cyc[x], t)] * self.Ge[(t, s)])
            assert len(vals) == 1
        # H1 = H2 = 0 by ranks
        nE, nG, nF, nV = len(self.edges), len(self.G), self.m, self.n
        r2 = rank(self.d2)
        d3 = [[self.FG.get((j, t), 0) for j in range(nF)] for t in range(nG)]
        r3 = rank(d3)
        assert r2 == nE - (nV - 1), "H1 != 0"
        assert r3 == nG - r2 and r3 == nF - 1, "H2 != 0"
        return True

    # ---- stress spaces
    def sfull(self):
        """basis of S^full: list of dicts {(i,k): value} incl. diagonal (i,i)"""
        var = sorted(self.adm.keys()) + [(i, i) for i in range(self.n)]
        vi = {p: c for c, p in enumerate(var)}
        rows = []
        for i in range(self.n):
            for co in range(5):
                r = [Fr(0)] * len(var)
                for k in range(self.n):
                    key = (min(i, k), max(i, k))
                    if key in vi:
                        r[vi[key]] = self.V[k][co]
                rows.append(r)
        return [{p: v[c] for p, c in vi.items()} for v in nullspace(rows, len(var))]

    def planar(self, t):
        g = sorted(self.G[t])
        var = [(i, k) for i in g for k in g if i <= k]
        vi = {p: c for c, p in enumerate(var)}
        rows = []
        for i in g:
            for co in range(5):
                r = [Fr(0)] * len(var)
                for k in g:
                    r[vi[(min(i, k), max(i, k))]] = self.V[k][co]
                rows.append(r)
        return [{p: v[c] for p, c in vi.items()} for v in nullspace(rows, len(var))]

    # ---- the 1-cycle of a stress
    def gamma(self, i, k):
        """path from i to k as dict edge index -> integer"""
        key = frozenset((i, k))
        out = {}
        if key in self.eidx:
            s = self.eidx[key]
            out[s] = 1 if self.edges[s] == (i, k) else -1
            return out
        (t,) = self.adm[(min(i, k), max(i, k))]
        cyc = self.Gcyc[t]
        if self.rng and self.rng.random() < 0.5:
            cyc = cyc[::-1]
        a = cyc.index(i)
        x = a
        while cyc[x % len(cyc)] != k:
            u, w = cyc[x % len(cyc)], cyc[(x + 1) % len(cyc)]
            s = self.eidx[frozenset((u, w))]
            out[s] = out.get(s, 0) + (1 if self.edges[s] == (u, w) else -1)
            x += 1
        return out

    def z(self, L):
        zz = [[Fr(0)] * 10 for _ in self.edges]
        for (i, k) in self.adm:
            c = L.get((i, k), 0)
            if c == 0:
                continue
            a, b = (i, k)
            if self.rng and self.rng.random() < 0.5:
                a, b = k, i
            w = wedge(self.V[a], self.V[b])
            for s, n in self.gamma(a, b).items():
                for x in range(10):
                    zz[s][x] += c * n * w[x]
        return zz

    def Y(self, L):
        zz = self.z(L)
        nG = len(self.G)
        cols = []
        for x in range(10):
            cols.append(solve(self.d2, [zz[s][x] for s in range(len(self.edges))], nG))
        Y = [[cols[x][t] for x in range(10)] for t in range(nG)]
        if self.rng:  # add a random boundary of a 3-chain
            for j in range(self.m):
                T = [Fr(self.rng.randint(-3, 3)) for _ in range(10)]
                for t in range(nG):
                    if (j, t) in self.FG:
                        for x in range(10):
                            Y[t][x] += self.FG[(j, t)] * T[x]
        return Y

    # ---- the 2-cocycle of a stress of the polar; M: dict {(j,j'): value}
    def nu(self, j, jp):
        """nu(pi) for a path from F_j to F_jp around a common edge: dict 2-face -> integer"""
        ss = self.fadm[(min(j, jp), max(j, jp))]
        s = self.rng.choice(ss) if self.rng else ss[0]
        cyc = self.ecyc[s]
        common = self.facets[j] & self.facets[jp]
        if not self.rng and common in self.gidx:
            t = self.gidx[common]  # direct step
            return {t: self.FG[(jp, t)]}
        if self.rng and self.rng.random() < 0.5:
            cyc = cyc[::-1]
        elif not self.rng:
            # shorter arc
            a, b = cyc.index(j), cyc.index(jp)
            if (b - a) % len(cyc) > (a - b) % len(cyc):
                cyc = cyc[::-1]
        x = cyc.index(j)
        out = {}
        while cyc[x % len(cyc)] != jp:
            f0, f1 = cyc[x % len(cyc)], cyc[(x + 1) % len(cyc)]
            t = self.gidx[self.facets[f0] & self.facets[f1]]
            out[t] = out.get(t, 0) + self.FG[(f1, t)]
            x += 1
        return out

    def c(self, M):
        cc = [[Fr(0)] * 10 for _ in self.G]
        for (j, k) in self.fadm:
            v = M.get((j, k), 0)
            if v == 0:
                continue
            a, b = j, k
            if self.rng and self.rng.random() < 0.5:
                a, b = k, j
            w = wedge(self.H[a], self.H[b])
            for t, n in self.nu(a, b).items():
                for x in range(10):
                    cc[t][x] += v * n * w[x]
        return cc

    def check_cocycle(self, cc):
        for j in range(self.m):
            for x in range(10):
                assert sum(self.FG[(j, t)] * cc[t][x] for t in range(len(self.G)) if (j, t) in self.FG) == 0

    def lk(self, L, M):
        Y = self.Y(L)
        cc = self.c(M)
        self.check_cocycle(cc)
        return sum(dot(Y[t], cc[t]) for t in range(len(self.G)))

    def lk_matrix(self, Ls, Ms):
        Ys = [self.Y(L) for L in Ls]
        cs = [self.c(M) for M in Ms]
        return [[sum(dot(Y[t], c[t]) for t in range(len(self.G))) for c in cs] for Y in Ys]


def cone_from_points(pts):
    """pts: list of points of Q^4; V_i = (w_i, 1); facets by enumeration"""
    V = [list(map(Fr, p)) + [Fr(1)] for p in pts]
    n = len(V)
    seen = {}
    for sub in combinations(range(n), 4):
        A = [V[i] for i in sub]
        ns = nullspace(A, 5)
        if len(ns) != 1:
            continue
        h = ns[0]
        vals = [dot(h, v) for v in V]
        if all(x >= 0 for x in vals):
            pass
        elif all(x <= 0 for x in vals):
            h = [-x for x in h]
            vals = [-x for x in vals]
        else:
            continue
        key = frozenset(i for i in range(n) if vals[i] == 0)
        if key not in seen:
            seen[key] = h
    keys = sorted(seen.keys(), key=sorted)
    return V, [seen[k] for k in keys]


def g2_from_spaces(C):
    sf = C.sfull()
    pl = sum(len(C.planar(t)) for t in range(len(C.G)))
    return len(sf), pl


def test(name, pts, seeds=(None, 1, 2), verbose=True):
    V, H = cone_from_points(pts)
    res = {}
    mats = []
    base = Cone(V, H)
    base.check_lemma2()
    Ls = base.sfull()
    P0 = base.polar()
    P0.check_lemma2()
    # stresses of P*: indexed by pairs of facets of P = vertices of P*
    Ms = P0.sfull()
    nplan = sum(len(base.planar(t)) for t in range(len(base.G)))
    nplanS = sum(len(P0.planar(t)) for t in range(len(P0.G)))
    g2 = len(Ls) - nplan
    g2s = len(Ms) - nplanS
    for sd in seeds:
        rng = random.Random(sd) if sd is not None else None
        C = Cone(V, H, rng=rng)
        C.check_lemma2()
        A = C.lk_matrix(Ls, Ms)
        mats.append(A)
        Cs = Cone(H, V, rng=random.Random(sd + 100) if sd is not None else None)
        Cs.check_lemma2()
        B = Cs.lk_matrix(Ms, Ls)
        Bt = [list(r) for r in zip(*B)]
        res.setdefault("sym", []).append(A == Bt)
        res.setdefault("antisym", []).append(A == [[-x for x in r] for r in Bt])
    # -o
    Cm = Cone(V, H, osign=-1)
    res["minus_o"] = Cm.lk_matrix(Ls, Ms) == [[-x for x in r] for r in mats[0]]
    res["choice_indep"] = all(m == mats[0] for m in mats)
    # planar stresses give 0
    okp = True
    for t in range(len(base.G)):
        for Lp in base.planar(t):
            okp &= all(x == 0 for x in base.lk_matrix([Lp], Ms)[0])
    for t in range(len(P0.G)):
        for Mp in P0.planar(t):
            okp &= all(r[0] == 0 for r in base.lk_matrix(Ls, [Mp]))
    res["planar_zero"] = okp
    rk = rank(mats[0]) if mats[0] and mats[0][0] else 0
    res.update(f=(base.n, len(base.edges), len(base.G), base.m), dimSfull=(len(Ls), len(Ms)),
               g2=(g2, g2s), rank=rk)
    if verbose:
        print(name, res, flush=True)
    return res, mats[0], (V, H, Ls, Ms)


def examples():
    tri = [(0, 0), (1, 0), (0, 1)]
    ex = {}
    ex["D2xD2"] = [a + b for a in tri for b in tri]
    T = [(-1, -1), (2, -1), (-1, 2)]
    prism = [t + (s,) for t in T for s in (-1, 1)]
    ex["bipyr_prism"] = [p + (0,) for p in prism] + [(0, 0, 0, 1), (0, 0, 0, -1)]
    ex["cube"] = [(a, b, c, d) for a in (-1, 1) for b in (-1, 1) for c in (-1, 1) for d in (-1, 1)]
    cp = []
    for i in range(4):
        for s in (1, -1):
            v = [0] * 4
            v[i] = s
            cp.append(tuple(v))
    ex["cross"] = cp
    return ex


if __name__ == "__main__":
    for name, pts in examples().items():
        test(name, pts)
