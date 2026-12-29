"""
Helper library for d5_examples.py and census_g2.py: a d-polytope given by rational vertices,
exact over QQ (Sage).  Face lattice, the bar framework (edges plus a fan triangulation of the
2-faces), g_2, the stress space of the framework, the incidence stresses C_basis(), the
resolution of a load in a facet and the stress map s(omega, A).  Imports no other script.
"""
import itertools, random
from sage.all import QQ, matrix, vector, Polyhedron, binomial, zero_matrix

class Poly:
    def __init__(self, pts, tri='min', seed=0):
        self.rng = random.Random(seed)
        pts = [vector(QQ, p) for p in pts]
        self.d = len(pts[0])
        d = self.d
        Ph = Polyhedron(vertices=pts, base_ring=QQ)
        assert Ph.dim() == d, "not full-dimensional"
        vs = [vector(QQ, v) for v in Ph.vertices_list()]
        pts = [p for p in pts if p in vs]          # keep given order, drop non-vertices
        assert len(pts) == len(vs)
        self.w = pts
        self.n = len(pts)
        self.V = [vector(QQ, list(p) + [1]) for p in pts]
        self.H = []
        for ineq in Ph.inequalities_list():       # [b, a1..ad], b + a.x >= 0
            self.H.append(vector(QQ, list(ineq[1:]) + [ineq[0]]))
        self.m = len(self.H)
        self.fac = [frozenset(i for i in range(self.n) if self.H[j] * self.V[i] == 0) for j in range(self.m)]
        for j in range(self.m):
            assert all(self.H[j] * self.V[i] >= 0 for i in range(self.n))
        self.inc = [(i, j) for j in range(self.m) for i in sorted(self.fac[j])]
        self._faces()
        self._triangulate(tri)

    def _faces(self):
        # all faces as intersections of facets (closure), dims by rank
        faces = set(self.fac)
        frontier = set(self.fac)
        while frontier:
            new = set()
            for f in frontier:
                for g in self.fac:
                    h = f & g
                    if h and h not in faces:
                        new.add(h)
            faces |= new
            frontier = new
        self.dim = {}
        for f in faces:
            self.dim[f] = matrix(QQ, [self.V[i] for i in f]).rank() - 1
        self.faces = faces
        self.bydim = {}
        for f, k in self.dim.items():
            self.bydim.setdefault(k, []).append(f)
        assert len(self.bydim[0]) == self.n
        self.edges = sorted(tuple(sorted(f)) for f in self.bydim[1])
        self.edgeset = set(self.edges)
        self.two = self.bydim.get(2, [])
        self.fvec = [len(self.bydim[k]) for k in range(self.d)]
        assert sum((-1) ** k * self.fvec[k] for k in range(self.d)) == 1 - (-1) ** self.d

    def cyc(self, G):
        G = sorted(G)
        nb = {i: [k for k in G if k != i and tuple(sorted((i, k))) in self.edgeset] for i in G}
        assert all(len(nb[i]) == 2 for i in G)
        order = [G[0], nb[G[0]][0]]
        while len(order) < len(G):
            a = [k for k in nb[order[-1]] if k != order[-2]][0]
            order.append(a)
        return order

    def _triangulate(self, tri):
        self.diags = []
        self.diag_face = {}
        for G in self.two:
            if len(G) == 3:
                continue
            c = self.cyc(G)
            if tri == 'min':
                s = c.index(min(c))
            else:
                s = self.rng.randrange(len(c))
            c = c[s:] + c[:s]
            for t in range(2, len(c) - 1):
                e = tuple(sorted((c[0], c[t])))
                self.diags.append(e)
                self.diag_face[e] = G
        self.bars = sorted(self.edges + self.diags)
        self.barset = set(self.bars)
        self.nb = {i: [] for i in range(self.n)}
        for (a, b) in self.bars:
            self.nb[a].append(b); self.nb[b].append(a)

    # ---------- numbers
    def f02(self):
        return sum(len(G) for G in self.two)

    def g2_formula(self):
        d = self.d
        if d < 4:
            return 0
        return self.fvec[1] + self.f02() - 3 * self.fvec[2] - d * self.fvec[0] + binomial(d + 1, 2)

    def NG(self):
        return self.d * (self.n + self.m) - len(self.inc)

    def stress_dim(self, sub=None):
        # dimension of the stress space of the bar framework (restricted to vertex subset sub)
        bars = [b for b in self.bars if sub is None or (b[0] in sub and b[1] in sub)]
        verts = sorted(sub) if sub is not None else list(range(self.n))
        pos = {v: t for t, v in enumerate(verts)}
        d = self.d
        M = matrix(QQ, d * len(verts), len(bars), sparse=True)
        for c, (a, b) in enumerate(bars):
            u = self.w[b] - self.w[a]
            for t in range(d):
                M[d * pos[a] + t, c] = u[t]
                M[d * pos[b] + t, c] = -u[t]
        return len(bars) - M.rank(), len(bars)

    # ---------- incidence stresses
    def C_basis(self):
        d = self.d
        col = {ij: t for t, ij in enumerate(self.inc)}
        M = matrix(QQ, (d + 1) * (self.n + self.m), len(self.inc), sparse=True)
        for (i, j), t in col.items():
            for r in range(d + 1):
                M[(d + 1) * i + r, t] = self.H[j][r]
                M[(d + 1) * (self.n + j) + r, t] = self.V[i][r]
        K = M.right_kernel().basis()
        out = []
        for k in K:
            out.append({ij: k[t] for ij, t in col.items()})
        return out

    # ---------- resolution in a facet
    def facet_system(self, j):
        if not hasattr(self, '_fs'):
            self._fs = {}
        if j in self._fs:
            return self._fs[j]
        d = self.d
        F = sorted(self.fac[j])
        unk = [(i, i) for i in F] + [b for b in self.bars if b[0] in self.fac[j] and b[1] in self.fac[j]]
        col = {u: t for t, u in enumerate(unk)}
        pos = {v: t for t, v in enumerate(F)}
        M = matrix(QQ, (d + 1) * len(F), len(unk), sparse=True)
        for (a, b), t in col.items():
            for r in range(d + 1):
                if a == b:
                    M[(d + 1) * pos[a] + r, t] = self.V[a][r]
                else:
                    M[(d + 1) * pos[a] + r, t] = self.V[b][r]
                    M[(d + 1) * pos[b] + r, t] = self.V[a][r]
        Md = M.dense_matrix()
        unique = (Md.rank() == len(unk))
        self._fs[j] = (F, unk, col, pos, Md, unique)
        return self._fs[j]

    def resolve(self, j, alpha, Z):
        # alpha: dict i -> coefficient (i in F_j), Z in U_j.  Returns dict (a,b)->L_ab  (a<=b)
        d = self.d
        F, unk, col, pos, M, unique = self.facet_system(j)
        assert self.H[j] * Z == 0
        rhs = vector(QQ, (d + 1) * len(F))
        for i in F:
            for r in range(d + 1):
                rhs[(d + 1) * pos[i] + r] = alpha[i] * Z[r]
        x = M.solve_right(rhs)
        return {u: x[t] for u, t in col.items()}

    def Lget(self, L, a, b):
        return L.get((a, b) if a <= b else (b, a), 0)

    def in_S(self, L):
        # is the symmetric matrix L (dict) a stress: sum_k L_ik V_k = 0 for all i, support on bars+diag
        acc = [vector(QQ, self.d + 1) for _ in range(self.n)]
        for (a, b), x in L.items():
            if x == 0:
                continue
            assert a == b or (a, b) in self.barset
            if a == b:
                acc[a] += x * self.V[a]
            else:
                acc[a] += x * self.V[b]
                acc[b] += x * self.V[a]
        return all(v == 0 for v in acc)

    def smap(self, omega, A):
        # A: skew (d+1)x(d+1) matrix, acts H -> A*H
        tot = {}
        for j in range(self.m):
            Z = A * self.H[j]
            L = self.resolve(j, {i: omega[(i, j)] for i in self.fac[j]}, Z)
            for u, x in L.items():
                tot[u] = tot.get(u, 0) + x
        return tot

    # ---------- combinatorics of faces and quotients
    def face_numbers(self, lo, hi):
        # interval [lo, hi] in the face lattice (lo may be empty frozenset, hi may be the full set)
        full = frozenset(range(self.n))
        dl = -1 if not lo else self.dim[lo]
        dh = self.d if hi == full else self.dim[hi]
        mid = [f for f in self.faces if lo < f < hi]
        D = dh - dl - 1                         # dimension of the interval polytope
        lev = {}
        for f in mid:
            lev.setdefault(self.dim[f] - dl - 1, []).append(f)
        if D == 0:
            lev[0] = [hi]
        f0 = len(lev.get(0, [])); f1 = len(lev.get(1, [])); f2 = len(lev.get(2, []))
        f02 = sum(1 for a in lev.get(0, []) for b in lev.get(2, []) if a < b)
        return D, f0, f1, f2, f02

    def g12(self, lo, hi):
        D, f0, f1, f2, f02 = self.face_numbers(lo, hi)
        g1 = f0 - D - 1 if D >= 2 else 0
        if D <= 1:
            assert f0 == D + 1
        g2 = f1 + f02 - 3 * f2 - D * f0 + binomial(D + 1, 2) if D >= 4 else 0
        if D == 3:
            assert f1 + f02 - 3 * f2 - 3 * f0 + 6 == 0
        return g1, g2

def skew_basis(n):
    out = []
    for a in range(n):
        for b in range(a + 1, n):
            M = zero_matrix(QQ, n, n)
            M[a, b] = 1; M[b, a] = -1
            out.append(M)
    return out

def wedge(Vp, X):
    # H -> H(X) V_p - H(V_p) X
    return matrix(QQ, Vp).transpose() * matrix(QQ, X) - matrix(QQ, X).transpose() * matrix(QQ, Vp)
