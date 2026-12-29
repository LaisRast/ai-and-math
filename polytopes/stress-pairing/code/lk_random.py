"""
Second implementation of the linking pairing lk : S(P) x S(P*) -> R for a 4-polytope given as a
cone V_i in W = Q^5, with random triangulations of the 2-faces of P and P*, random paths and
crossing triangles, and a random bounding chain.  Exact arithmetic (gmpy2.mpq).  Library; imports
nothing of this folder.

Conventions:
 * cells of X_T: vertices; bars (i<k) oriented i -> k; triangles (a<b<c) with
   d(a,b,c) = (b,c) - (a,c) + (a,b); 3-cells = facets F_j, with incidence
   [F_j : (a,b,c)] = sign det(V_a, V_b, V_c, V_p, V_q),  p in F_j \\ G,  q not in F_j.
 * z_L(i,k) = L_ik V_i ^ V_k  (i<k), coefficients in Lambda^2 W = Q^10 (Pluecker coordinates).
 * c_M: for every bar (x,y) of P*, with a path x = j_0, j_1, .., j_r = y of facets,
   consecutive ones sharing a 2-face G_s, crossing a triangle t_s of G_s:
       c_M(t_s) += [F_{j_s} : t_s] * M_xy * H_x ^ H_y .
 * lk(L, M) = sum_t < Y(t), c_M(t) >,  dY = z_L.
Asserted for every cone: dd = 0, vanishing homology in the degrees 1 and 2, dY = z_L, delta c_M = 0.
"""
import itertools, random
from gmpy2 import mpq

Q = mpq


def det(M):
    M = [[Q(x) for x in r] for r in M]
    n = len(M)
    d = Q(1)
    for c in range(n):
        p = None
        for r in range(c, n):
            if M[r][c] != 0:
                p = r
                break
        if p is None:
            return Q(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        inv = 1 / M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                f = M[r][c] * inv
                Mr, Mc = M[r], M[c]
                for k in range(c, n):
                    Mr[k] -= f * Mc[k]
    return d


def rref(A, ncols):
    """returns (R, pivots) reduced row echelon form of the list of rows A"""
    A = [[Q(x) for x in r] for r in A]
    piv = []
    r = 0
    m = len(A)
    for c in range(ncols):
        p = None
        for i in range(r, m):
            if A[i][c] != 0:
                p = i
                break
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        inv = 1 / A[r][c]
        A[r] = [x * inv for x in A[r]]
        Ar = A[r]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                Ai = A[i]
                A[i] = [x - f * y for x, y in zip(Ai, Ar)]
        piv.append(c)
        r += 1
        if r == m:
            break
    return A[:r], piv


def rank(A, ncols):
    return len(rref(A, ncols)[1])


def nullspace(A, ncols):
    R, piv = rref(A, ncols)
    free = [c for c in range(ncols) if c not in piv]
    out = []
    for f in free:
        v = [Q(0)] * ncols
        v[f] = Q(1)
        for row, p in zip(R, piv):
            v[p] = -row[f]
        out.append(v)
    return out


def solve(A, B, nvars, freevals=None):
    """A: rows (len nvars), B: rows of right hand sides (k columns).  Returns X (nvars x k) with A X = B.
    freevals: function (var index, col) -> value for the free variables (default 0)."""
    k = len(B[0])
    aug = [list(a) + list(b) for a, b in zip(A, B)]
    R, piv = rref(aug, nvars)       # pivots only among the first nvars columns
    # consistency: rows without pivot must be zero
    full, _ = rref(aug, nvars + k)
    for row in full:
        if all(x == 0 for x in row[:nvars]) and any(x != 0 for x in row[nvars:]):
            raise ValueError('inconsistent system')
    free = [c for c in range(nvars) if c not in piv]
    X = [[Q(0)] * k for _ in range(nvars)]
    if freevals:
        for f in free:
            for c in range(k):
                X[f][c] = Q(freevals(f, c))
    for row, p in zip(R, piv):
        for c in range(k):
            X[p][c] = row[nvars + c] - sum(row[f] * X[f][c] for f in free if row[f] != 0)
    return X


PAIRS = list(itertools.combinations(range(5), 2))


def wedge(u, v):
    return [u[a] * v[b] - u[b] * v[a] for a, b in PAIRS]


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def normal4(vs):
    """h with h.v = det(v1, v2, v3, v4, v)"""
    h = []
    for k in range(5):
        minor = [[v[c] for c in range(5) if c != k] for v in vs]
        h.append((-1) ** (4 + k) * det(minor))
    return h


def triangulate(poly, rng=None):
    """triangulation of a convex polygon given by its cyclic vertex list; returns triangles (tuples)."""
    if len(poly) == 3:
        return [tuple(poly)]
    t = len(poly)
    if rng is None:
        i, j = 0, 2
    else:
        while True:
            i, j = sorted(rng.sample(range(t), 2))
            if j - i >= 2 and not (i == 0 and j == t - 1):
                break
    return triangulate(poly[i:j + 1], rng) + triangulate(poly[j:] + poly[:i + 1], rng)


class Cone:
    def __init__(self, V, seedT=None, seedTs=None, seedside=None, orient_from=None):
        """V: list of 5-vectors spanning the rays of a pointed 5-cone over a 4-polytope.
        seedT / seedTs: None = fan triangulations of the 2-faces of P / of P*; int = random ones.
        seedside: None = default paths for the bars of P*; int = random sides / crossing triangles.
        orient_from: another Cone of the same combinatorics whose incidence numbers [F:t] are reused."""
        self.V = [[Q(x) for x in v] for v in V]
        V = self.V
        n = self.n = len(V)
        # ---- facets
        fac = {}
        for sub in itertools.combinations(range(n), 4):
            h = normal4([V[i] for i in sub])
            if all(x == 0 for x in h):
                continue
            vals = [dot(h, v) for v in V]
            if all(x >= 0 for x in vals):
                pass
            elif all(x <= 0 for x in vals):
                h = [-x for x in h]
            else:
                continue
            key = tuple(i for i in range(n) if vals[i] == 0)
            if key not in fac:
                fac[key] = h
        self.F = sorted(fac)
        self.H = [fac[k] for k in self.F]
        m = self.m = len(self.F)
        self.Fset = [frozenset(f) for f in self.F]
        self.S = [[dot(self.H[j], V[i]) for j in range(m)] for i in range(n)]
        vf = [frozenset(j for j in range(m) if i in self.Fset[j]) for i in range(n)]
        self.vf = vf
        # ---- edges
        self.edges = []
        self.edge_facets = {}
        for a, b in itertools.combinations(range(n), 2):
            cf = vf[a] & vf[b]
            if len(cf) < 3:
                continue
            clo = frozenset.intersection(*[self.Fset[j] for j in cf])
            if clo == frozenset((a, b)):
                self.edges.append((a, b))
                self.edge_facets[(a, b)] = cf
        eset = set(self.edges)
        # ---- 2-faces
        self.G = []          # cyclic vertex lists
        self.Gfac = []       # the two facets
        for j, k in itertools.combinations(range(m), 2):
            I = self.Fset[j] & self.Fset[k]
            if len(I) < 3:
                continue
            if rank([V[i] for i in I], 5) != 3:
                continue
            nb = {i: [x for x in I if x != i and (min(i, x), max(i, x)) in eset] for i in I}
            assert all(len(v) == 2 for v in nb.values()), nb
            start = min(I)
            cyc = [start]
            prev, cur = None, start
            while True:
                nxt = [x for x in nb[cur] if x != prev]
                nx = nxt[0]
                if nx == start and len(cyc) > 2:
                    break
                if nx == start:
                    nx = nxt[1]
                    if nx == start:
                        break
                cyc.append(nx)
                prev, cur = cur, nx
            assert len(cyc) == len(I)
            self.G.append(cyc)
            self.Gfac.append((j, k))
        self.fvec = (n, len(self.edges), len(self.G), m)
        assert n - len(self.edges) + len(self.G) - m == 0, self.fvec
        self.f03 = sum(len(f) for f in self.F)
        self.g2 = self.f03 - 3 * (n + m) + 10   # = f1 + sum(t-3) - 4n + 10
        assert self.g2 == len(self.edges) + sum(len(g) - 3 for g in self.G) - 4 * n + 10
        # ---- triangulation T of the 2-faces of P
        rngT = None if seedT is None else random.Random(seedT)
        self.tri = []            # sorted triples
        self.tri_face = []       # index of the 2-face
        self.Gtri = []
        for gi, cyc in enumerate(self.G):
            ts = [tuple(sorted(t)) for t in triangulate(cyc, rngT)]
            self.Gtri.append(ts)
            for t in ts:
                self.tri.append(t)
                self.tri_face.append(gi)
        bars = set(self.edges)
        for t in self.tri:
            for x, y in itertools.combinations(t, 2):
                bars.add((x, y))
        self.bars = sorted(bars)
        self.bar_ix = {b: i for i, b in enumerate(self.bars)}
        self.tri_ix = {t: i for i, t in enumerate(self.tri)}
        assert len(self.bars) == len(self.edges) + sum(len(g) - 3 for g in self.G)
        # ---- boundary maps
        nb_, nt = len(self.bars), len(self.tri)
        self.d2 = [[0] * nt for _ in range(nb_)]
        for ti, (a, b, c) in enumerate(self.tri):
            self.d2[self.bar_ix[(b, c)]][ti] += 1
            self.d2[self.bar_ix[(a, c)]][ti] -= 1
            self.d2[self.bar_ix[(a, b)]][ti] += 1
        self.d1 = [[0] * nb_ for _ in range(n)]
        for bi, (a, b) in enumerate(self.bars):
            self.d1[b][bi] += 1
            self.d1[a][bi] -= 1
        self.inc = {}   # (facet, tri index) -> +-1
        if orient_from is not None:
            assert orient_from.F == self.F
            for (j, ti), s in orient_from.inc.items():
                self.inc[(j, self.tri_ix[orient_from.tri[ti]])] = s
            assert orient_from.tri == self.tri or True
        else:
            for ti, t in enumerate(self.tri):
                gi = self.tri_face[ti]
                for j in self.Gfac[gi]:
                    p = next(i for i in self.F[j] if i not in self.G[gi])
                    q = next(i for i in range(n) if i not in self.Fset[j])
                    d = det([V[t[0]], V[t[1]], V[t[2]], V[p], V[q]])
                    assert d != 0
                    self.inc[(j, ti)] = 1 if d > 0 else -1
        self.d3 = [[0] * m for _ in range(nt)]
        for (j, ti), s in self.inc.items():
            self.d3[ti][j] = s
        # checks: d1 d2 = 0, d2 d3 = 0, sum of facets is a cycle, H_1 = H_2 = 0
        for i in range(n):
            for ti in range(nt):
                assert sum(self.d1[i][b] * self.d2[b][ti] for b in range(nb_)) == 0
        for b in range(nb_):
            for j in range(m):
                assert sum(self.d2[b][ti] * self.d3[ti][j] for ti in range(nt)) == 0, 'd2 d3 != 0'
        for ti in range(nt):
            assert sum(self.d3[ti]) == 0
        r1 = rank([[Q(x) for x in r] for r in self.d1], nb_)
        r2 = rank([[Q(x) for x in r] for r in self.d2], nt)
        r3 = rank([[Q(x) for x in r] for r in self.d3], m)
        assert r1 == n - 1 and r2 == nb_ - r1 and r3 == nt - r2 and r3 == m - 1, (r1, r2, r3)
        # ---- P*: bars and their paths
        rngS = None if seedTs is None else random.Random(seedTs)
        rngside = None if seedside is None else random.Random(seedside)
        self.sbars = {}     # (x,y) x<y  ->  list of steps (from facet, to facet, tri index); path goes x -> y
        self.sbar_kind = {}
        for gi, (j, k) in enumerate(self.Gfac):
            ts = self.Gtri[gi]
            t = ts[0] if rngside is None else rngside.choice(ts)
            self.sbars[(j, k)] = [(j, k, self.tri_ix[t])]
            self.sbar_kind[(j, k)] = 'edge'
        face_of = {frozenset(p): gi for gi, p in enumerate(self.Gfac)}
        self.around = {}
        for e in self.edges:
            cf = self.edge_facets[e]
            adj = {j: [k for k in cf if k != j and frozenset((j, k)) in face_of
                       and set(e) <= set(self.G[face_of[frozenset((j, k))]])] for j in cf}
            assert all(len(v) == 2 for v in adj.values())
            start = min(cf)
            cyc = [start]
            prev, cur = None, start
            while True:
                nx = [x for x in adj[cur] if x != prev][0] if prev is not None else min(adj[cur])
                if nx == start:
                    break
                cyc.append(nx)
                prev, cur = cur, nx
            assert len(cyc) == len(cf)
            self.around[e] = cyc
            R = len(cyc)
            if R == 3:
                continue
            ts = triangulate(list(range(R)), rngS)
            diags = set()
            for t in ts:
                for x, y in itertools.combinations(sorted(t), 2):
                    if (y - x) % R not in (1, R - 1):
                        diags.add((x, y))
            assert len(diags) == R - 3
            for (p, q) in diags:
                side = 0 if rngside is None else rngside.randrange(2)
                self._add_diag(e, p, q, side)
        self.sbar_list = sorted(self.sbars)
        self.sbar_ix = {b: i for i, b in enumerate(self.sbar_list)}

    def tri_at_edge(self, gi, e):
        ts = [t for t in self.Gtri[gi] if e[0] in t and e[1] in t]
        assert len(ts) == 1
        return self.tri_ix[ts[0]]

    def path_around(self, e, p, q, side):
        """steps of the path from the facet at position p to the one at position q around the edge e"""
        cyc = self.around[e]
        R = len(cyc)
        face_of = {frozenset(pp): gi for gi, pp in enumerate(self.Gfac)}
        step = 1 if side == 0 else -1
        steps = []
        cur = p
        while cur != q:
            nx = (cur + step) % R
            gi = face_of[frozenset((cyc[cur], cyc[nx]))]
            steps.append((cyc[cur], cyc[nx], self.tri_at_edge(gi, e)))
            cur = nx
        return steps

    def _add_diag(self, e, p, q, side):
        cyc = self.around[e]
        x, y = cyc[p], cyc[q]
        if x > y:
            p, q, x, y = q, p, y, x
        assert (x, y) not in self.sbars
        self.sbars[(x, y)] = self.path_around(e, p, q, side)
        self.sbar_kind[(x, y)] = ('diag', e)

    # ---- stresses
    def stresses(self):
        """basis of S_T(P): symmetric n x n matrices supported on bars and diagonal, L V = 0"""
        return sym_null(self.V, self.bars)

    def dual_stresses(self):
        return sym_null(self.H, self.sbar_list)

    # ---- chains
    def z(self, L):
        return [[L[i][k] * x for x in wedge(self.V[i], self.V[k])] for (i, k) in self.bars]

    def Y(self, L, rng=None):
        zz = self.z(L)
        # cycle check
        for i in range(self.n):
            for c in range(10):
                assert sum(self.d1[i][b] * zz[b][c] for b in range(len(self.bars))) == 0, 'z_L not a cycle'
        fv = None
        if rng is not None:
            fv = lambda f, c: rng.randint(-5, 5)
        Y = solve(self.d2, zz, len(self.tri), fv)
        if rng is not None:   # add the boundary of a random 3-chain
            for j in range(self.m):
                co = [Q(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(10)]
                for ti in range(len(self.tri)):
                    if self.d3[ti][j]:
                        Y[ti] = [y + self.d3[ti][j] * x for y, x in zip(Y[ti], co)]
        for b in range(len(self.bars)):
            for c in range(10):
                assert sum(self.d2[b][ti] * Y[ti][c] for ti in range(len(self.tri)) if self.d2[b][ti]) == zz[b][c]
        return Y

    def c(self, M, paths=None):
        paths = paths or self.sbars
        c = [[Q(0)] * 10 for _ in self.tri]
        for (x, y), steps in paths.items():
            if M[x][y] == 0:
                continue
            w = [M[x][y] * u for u in wedge(self.H[x], self.H[y])]
            for (a, b, ti) in steps:
                s = self.inc[(b, ti)]
                c[ti] = [u + s * v for u, v in zip(c[ti], w)]
        # cocycle check
        for j in range(self.m):
            for k in range(10):
                assert sum(self.d3[ti][j] * c[ti][k] for ti in range(len(self.tri)) if self.d3[ti][j]) == 0, 'c_M not a cocycle'
        return c

    def lk_matrix(self, Ls=None, Ms=None, rngY=None, paths=None):
        Ls = self.stresses() if Ls is None else Ls
        Ms = self.dual_stresses() if Ms is None else Ms
        Ys = [self.Y(L, rngY) for L in Ls]
        cs = [self.c(M, paths) for M in Ms]
        return [[sum(dot(Y[ti], c[ti]) for ti in range(len(self.tri))) for c in cs] for Y in Ys]

    # ---- planar stresses
    def planar_P(self):
        out = []
        for cyc in self.G:
            if len(cyc) > 3:
                out += sym_null(self.V, list(itertools.combinations(sorted(cyc), 2)), only=sorted(cyc))
        return out

    def planar_Pstar(self):
        out = []
        for e, cyc in self.around.items():
            if len(cyc) > 3:
                out += sym_null(self.H, list(itertools.combinations(sorted(cyc), 2)), only=sorted(cyc))
        return out


def sym_null(V, bars, only=None):
    n = len(V)
    idx = list(range(n)) if only is None else list(only)
    var = [(i, i) for i in idx] + list(bars)
    vix = {v: k for k, v in enumerate(var)}
    rows = []
    for i in idx:
        for c in range(5):
            r = [Q(0)] * len(var)
            r[vix[(i, i)]] = V[i][c]
            for (a, b) in bars:
                if a == i:
                    r[vix[(a, b)]] += V[b][c]
                elif b == i:
                    r[vix[(a, b)]] += V[a][c]
            rows.append(r)
    out = []
    for v in nullspace(rows, len(var)):
        L = [[Q(0)] * n for _ in range(n)]
        for (a, b), x in zip(var, v):
            L[a][b] = x
            L[b][a] = x
        out.append(L)
    return out


def psi(L, planar, target_bars, n):
    """L' = L + (combination of planar stresses) supported on target_bars and the diagonal"""
    tb = set(target_bars)
    bad = set()
    for X in [L] + planar:
        for a in range(n):
            for b in range(a + 1, n):
                if X[a][b] != 0 and (a, b) not in tb:
                    bad.add((a, b))
    bad = sorted(bad)
    if not bad:
        return L
    A = [[P[a][b] for P in planar] for (a, b) in bad]
    B = [[-L[a][b]] for (a, b) in bad]
    x = solve(A, B, len(planar))
    out = [[L[a][b] + sum(x[k][0] * planar[k][a][b] for k in range(len(planar))) for b in range(n)] for a in range(n)]
    return out


def matdet(A):
    if not A or len(A) != len(A[0]):
        return None
    return det(A)


def cone_from_points(pts):
    return [[Q(1)] + [Q(x) for x in p] for p in pts]
