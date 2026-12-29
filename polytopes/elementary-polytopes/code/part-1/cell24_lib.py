"""Helper library for cell24.py: a 4-polytope given by rational vertices (class Poly4), its
bar framework, incidence stresses, the stress map, and full_test, the checks of the proof of
Theorem 5.3 on a given polytope.  Imports no other script.

Exact arithmetic over QQ.  Conventions: V_i = (w_i, 1) in QQ^5, H_j = (a, b0) with
H_j(V) = a.w + b0 >= 0 on P.  An element A of so(5) is a skew 5x5 matrix M, A H = M H^T.
V_p ^ X  is  M = V_p X^T - X V_p^T  (H -> H(X) V_p - H(V_p) X).
"""
import random
from itertools import combinations
from sage.all import QQ, Polyhedron, matrix, vector, zero_vector, identity_matrix


def affrank(pts):
    return matrix(QQ, [list(p) + [1] for p in pts]).rank()


class Poly4:
    def __init__(self, verts, tri='min', seed=0):
        self.w = [vector(QQ, v) for v in verts]
        self.n = len(self.w)
        self.V = [vector(QQ, list(v) + [1]) for v in self.w]
        P = Polyhedron(vertices=[list(v) for v in self.w], base_ring=QQ)
        assert P.dim() == 4 and P.n_vertices() == self.n, "not 4-dim / not in convex position"
        self.H = []
        self.F = []
        for ineq in P.inequalities_list():
            h = vector(QQ, list(ineq[1:]) + [ineq[0]])
            vals = [h * V for V in self.V]
            assert min(vals) == 0
            self.H.append(h)
            self.F.append(frozenset(i for i in range(self.n) if vals[i] == 0))
        self.m = len(self.F)
        # 2-faces: intersections of two facets of affine dimension 2
        self.G = {}
        for j, k in combinations(range(self.m), 2):
            I = self.F[j] & self.F[k]
            if len(I) >= 3 and affrank([self.w[i] for i in I]) == 3:
                assert I not in self.G
                self.G[I] = (j, k)
        # edges: pairs whose common facets intersect exactly in the pair
        self.edges = set()
        for i, k in combinations(range(self.n), 2):
            js = [j for j in range(self.m) if i in self.F[j] and k in self.F[j]]
            if len(js) >= 3:
                I = frozenset.intersection(*[self.F[j] for j in js])
                if I == frozenset((i, k)):
                    self.edges.add((i, k))
        fv = (self.n, len(self.edges), len(self.G), self.m)
        assert fv[0] - fv[1] + fv[2] - fv[3] == 0, fv
        self.fvec = fv
        # cyclic orders of 2-faces and triangulation
        rnd = random.Random(seed)
        self.diags = set()
        self.diag_face = {}
        self.cyc = {}
        for I in self.G:
            cyc = self._cycle(I)
            self.cyc[I] = cyc
            if len(cyc) > 3:
                if tri == 'min':
                    a = cyc.index(min(cyc))
                else:
                    a = rnd.randrange(len(cyc))
                cyc2 = cyc[a:] + cyc[:a]
                if tri == 'zigzag' and len(cyc) > 4:
                    # a non-fan triangulation: zigzag
                    lo, hi = 0, len(cyc2) - 1
                    turn = 0
                    ds = []
                    lo = 1
                    while hi - lo >= 2:
                        ds.append((cyc2[lo], cyc2[hi]))
                        if turn == 0:
                            lo += 1
                        else:
                            hi -= 1
                        turn ^= 1
                    # first diagonal (cyc2[1], cyc2[-1]) cuts off cyc2[0]
                else:
                    ds = [(cyc2[0], x) for x in cyc2[2:-1]]
                assert len(ds) == len(cyc) - 3
                for d in ds:
                    d = tuple(sorted(d))
                    self.diags.add(d)
                    self.diag_face[d] = I
        self.bars = sorted(self.edges | self.diags)
        self.fbars = []
        for j in range(self.m):
            Fj = self.F[j]
            self.fbars.append([b for b in self.bars if b[0] in Fj and b[1] in Fj])
        self.g2 = len(self.bars) - 4 * self.n + 10
        f03 = sum(len(F) for F in self.F)
        assert self.g2 == f03 - 3 * (self.n + self.m) + 10
        self._solver = {}

    def _cycle(self, I):
        E = [e for e in self.edges if e[0] in I and e[1] in I]
        assert len(E) == len(I)
        nb = {i: [] for i in I}
        for a, b in E:
            nb[a].append(b)
            nb[b].append(a)
        start = min(I)
        cyc = [start, nb[start][0]]
        while len(cyc) < len(I):
            a, b = nb[cyc[-1]]
            cyc.append(a if a != cyc[-2] else b)
        return cyc

    # ---------- incidence stresses
    def stresses(self):
        inc = [(i, j) for j in range(self.m) for i in sorted(self.F[j])]
        self.inc = inc
        idx = {x: t for t, x in enumerate(inc)}
        rows = []
        for i in range(self.n):
            for c in range(5):
                r = [0] * len(inc)
                for j in range(self.m):
                    if i in self.F[j]:
                        r[idx[(i, j)]] = self.H[j][c]
                rows.append(r)
        for j in range(self.m):
            for c in range(5):
                r = [0] * len(inc)
                for i in self.F[j]:
                    r[idx[(i, j)]] = self.V[i][c]
                rows.append(r)
        K = matrix(QQ, rows).right_kernel().basis()
        out = []
        for v in K:
            out.append({inc[t]: v[t] for t in range(len(inc))})
        return out

    # ---------- resolution inside a facet
    def _setup(self, j):
        if j in self._solver:
            return self._solver[j]
        Fj = sorted(self.F[j])
        unk = [(i, i) for i in Fj] + list(self.fbars[j])
        col = {u: t for t, u in enumerate(unk)}
        rows = []
        for i in Fj:
            for c in range(5):
                r = [0] * len(unk)
                r[col[(i, i)]] = self.V[i][c]
                for (a, b) in self.fbars[j]:
                    if a == i:
                        r[col[(a, b)]] = self.V[b][c]
                    elif b == i:
                        r[col[(a, b)]] = self.V[a][c]
                rows.append(r)
        M = matrix(QQ, rows)
        assert len(self.fbars[j]) == 3 * len(Fj) - 6
        assert M.rank() == len(unk), "Lemma 4.2 (uniqueness) fails"
        piv = M.pivot_rows()
        Minv = M.matrix_from_rows(piv).inverse()
        self._solver[j] = (Fj, unk, M, piv, Minv)
        return self._solver[j]

    def resolve(self, j, R):
        """R: dict i -> vector in U_j.  Returns dict (i,k) -> L_ik (i<=k)."""
        Fj, unk, M, piv, Minv = self._setup(j)
        rhs = vector(QQ, [R[i][c] for i in Fj for c in range(5)])
        x = Minv * vector(QQ, [rhs[t] for t in piv])
        assert M * x == rhs, "loads not resolvable (equilibrium violated?)"
        return {u: x[t] for t, u in enumerate(unk)}

    def Lam(self, om, j, Z):
        """L_j(omega_.j, Z)"""
        return self.resolve(j, {i: om[(i, j)] * Z for i in self.F[j]})

    def smap(self, om, M):
        """s(omega, A) for skew M, facet by facet (Proposition 4.3).  Returns dict (i,k)->value."""
        assert M == -M.transpose()
        S = {}
        for j in range(self.m):
            AH = M * self.H[j]
            assert self.H[j] * AH == 0
            L = self.resolve(j, {i: om[(i, j)] * AH for i in self.F[j]})
            for u, x in L.items():
                S[u] = S.get(u, 0) + x
        return S

    def is_stress(self, S):
        for i in range(self.n):
            r = zero_vector(QQ, 5)
            for (a, b), x in S.items():
                if a == i and b == i:
                    r += x * self.V[i]
                elif a == i:
                    r += x * self.V[b]
                elif b == i:
                    r += x * self.V[a]
            if r != 0:
                return False
        return True

    def stress_dim(self):
        """dimension of S computed directly (affine stresses on the bars)"""
        rows = []
        for i in range(self.n):
            for c in range(4):
                r = [0] * len(self.bars)
                for t, (a, b) in enumerate(self.bars):
                    if a == i:
                        r[t] = self.w[b][c] - self.w[a][c]
                    elif b == i:
                        r[t] = self.w[a][c] - self.w[b][c]
                rows.append(r)
        return len(self.bars) - matrix(QQ, rows).rank()

    # ---------- combinatorial orders
    def facets_around_edge(self, p, k):
        js = [j for j in range(self.m) if p in self.F[j] and k in self.F[j]]
        # adjacency: share a 2-face containing the edge
        adj = {j: [] for j in js}
        for I, (a, b) in self.G.items():
            if p in I and k in I:
                adj[a].append(b)
                adj[b].append(a)
        assert all(len(adj[j]) == 2 for j in js)
        cyc = [js[0], adj[js[0]][0]]
        while len(cyc) < len(js):
            a, b = adj[cyc[-1]]
            cyc.append(a if a != cyc[-2] else b)
        assert len(set(cyc)) == len(js)
        return cyc

    def link_in_facet(self, p, j):
        Fj = self.F[j]
        nb = [k for k in Fj if k != p and tuple(sorted((p, k))) in self.edges]
        adj = {k: [] for k in nb}
        for I in self.G:
            if p in I and I <= Fj:
                ks = [k for k in nb if k in I]
                assert len(ks) == 2
                adj[ks[0]].append(ks[1])
                adj[ks[1]].append(ks[0])
        assert all(len(adj[k]) == 2 for k in nb)
        cyc = [nb[0], adj[nb[0]][0]]
        while len(cyc) < len(nb):
            a, b = adj[cyc[-1]]
            cyc.append(a if a != cyc[-2] else b)
        assert len(set(cyc)) == len(nb)
        return cyc


def sign_changes(xs):
    s = [1 if x > 0 else -1 for x in xs if x != 0]
    if not s:
        return 0
    return sum(1 for t in range(len(s)) if s[t] != s[t - 1])


def wedge(Vp, X):
    return matrix(QQ, 5, 5, lambda a, b: Vp[a] * X[b] - X[a] * Vp[b])


def so5_basis():
    out = []
    for a, b in combinations(range(5), 2):
        M = matrix(QQ, 5, 5)
        M[a, b] = 1
        M[b, a] = -1
        out.append(M)
    return out


def get(L, a, b):
    return L.get((a, b) if a <= b else (b, a), 0)


def full_test(P, name, max_stress=None, check_smap=2, rank_test=True, verbose=True):
    """All checks of section 1 on the 4-polytope P (class Poly4)."""
    C = P.stresses()
    c = len(C)
    res = dict(name=name, f=P.fvec, g2=P.g2, c=c)
    res['stress_dim'] = P.stress_dim()
    assert res['stress_dim'] == P.g2, "dim S != g_2"
    stats = dict(T1=0, T2=0, T2b=0, step1=0, step2_zero=0, step2_4=0, step3_zero=0, step3_4=0,
                 step3_na=0, T5_zero=0, T5_nonzero=0, T6=0, hand_cauchy=0)
    rnd = random.Random(1)
    use = C if max_stress is None else C[:max_stress]
    if c > 1 and max_stress is None:
        # also a random combination
        cf = [rnd.randint(-3, 3) or 1 for _ in C]
        comb = {x: sum(q * om[x] for q, om in zip(cf, C)) for x in C[0]}
        use = C + [comb]
    for om in use:
        # Lam[(j,p)] = L_j(om_.j, V_p)
        Lam = {}
        for j in range(P.m):
            if all(om[(i, j)] == 0 for i in P.F[j]):
                for p in P.F[j]:
                    Lam[(j, p)] = {}
                continue
            for p in P.F[j]:
                Lam[(j, p)] = P.Lam(om, j, P.V[p])
        # T1: trace identity at every incidence
        for j in range(P.m):
            for p in P.F[j]:
                tot = get(Lam[(j, p)], p, p)
                for (a, b) in P.fbars[j]:
                    if a == p:
                        tot += get(Lam[(j, b)], b, p)
                    elif b == p:
                        tot += get(Lam[(j, a)], a, p)
                assert tot == 4 * om[(p, j)], "trace identity fails"
                stats['T1'] += 1
        # Phi_pk
        witness = False
        for p in range(P.n):
            Phi = {}
            for (a, b) in P.bars:
                if p in (a, b):
                    k = b if a == p else a
                    Phi[k] = sum((get(Lam[(j, p)], p, k) * P.H[j] for j in range(P.m)
                                  if p in P.F[j] and k in P.F[j]), zero_vector(QQ, 5))
            phizero = all(v == 0 for v in Phi.values())
            lamzero = all(get(Lam[(j, p)], p, k) == 0 for j in range(P.m) if p in P.F[j]
                          for k in P.F[j] if k != p)
            if phizero:
                assert lamzero, "Phi_p = 0 but some Lambda^{j,p}_pk != 0  (Steps 1-4 FAIL)"
                stats['T5_zero'] += 1
                # then (1.2): Lam_pp = om_pj
                for j in range(P.m):
                    if p in P.F[j]:
                        assert get(Lam[(j, p)], p, p) == om[(p, j)]
            else:
                stats['T5_nonzero'] += 1
                witness = True
            # steps individually, wherever their hypothesis holds
            for k, ph in Phi.items():
                e = tuple(sorted((p, k)))
                if ph != 0:
                    continue
                if e in P.diags:
                    a, b = P.G[P.diag_face[e]]
                    assert get(Lam[(a, p)], p, k) == 0 and get(Lam[(b, p)], p, k) == 0
                    stats['step1'] += 1
                else:
                    cyc = P.facets_around_edge(p, k)
                    xs = [get(Lam[(j, p)], p, k) for j in cyc]
                    sc = sign_changes(xs)
                    if all(x == 0 for x in xs):
                        stats['step2_zero'] += 1
                    else:
                        assert sc >= 4, "Step 2 fails"
                        stats['step2_4'] += 1
            for j in range(P.m):
                if p not in P.F[j]:
                    continue
                L = Lam[(j, p)]
                dg = [get(L, p, k) for k in P.F[j] if tuple(sorted((p, k))) in P.diags]
                if any(x != 0 for x in dg):
                    stats['step3_na'] += 1
                    continue
                cyc = P.link_in_facet(p, j)
                xs = [get(L, p, k) for k in cyc]
                # the dependency itself
                assert sum((x * (P.w[k] - P.w[p]) for x, k in zip(xs, cyc)), zero_vector(QQ, 4)) == 0
                if all(x == 0 for x in xs):
                    stats['step3_zero'] += 1
                else:
                    assert sign_changes(xs) >= 4, "Step 3 fails"
                    stats['step3_4'] += 1
            # T2: Lemma 4.4 against the facet-by-facet s (for a few p, X)
            if check_smap and stats['T2'] < check_smap * (1 + use.index(om)) and (not phizero or rnd.random() < 0.2):
                X = vector(QQ, [rnd.randint(-5, 5) for _ in range(5)])
                S = P.smap(om, wedge(P.V[p], X))
                assert P.is_stress(S)
                for k, ph in Phi.items():
                    assert get(S, p, k) == ph * X, "Lemma 4.4 fails"
                stats['T2'] += 1
        assert witness, "THEOREM 1.1 FAILS: all Phi vanish for a non-zero stress"
        stats['T6'] += 1
    res.update(stats)
    # rank of omega -> s(omega, .)
    if rank_test and c > 0:
        B = so5_basis()
        rows = []
        for om in C:
            r = []
            for M in B:
                S = P.smap(om, M)
                assert P.is_stress(S)
                r += [get(S, a, b) for (a, b) in P.bars]
            rows.append(r)
        Mx = matrix(QQ, rows)
        res['rank_s'] = Mx.rank()
        assert res['rank_s'] == c, "omega -> s(omega,.) not injective"
        # rank of the image in S: span of all s(om, A)
        img = matrix(QQ, [r[t * len(P.bars):(t + 1) * len(P.bars)] for r in rows for t in range(10)])
        res['dim_span_image'] = img.rank()
    assert c <= 10 * P.g2
    if verbose:
        print(res, flush=True)
    return res
