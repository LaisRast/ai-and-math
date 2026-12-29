"""
First implementation of the linking pairing lk, in the triangulated complex X_T with fan
triangulations of the 2-faces.  Exact rational arithmetic with SageMath (QQ).
Library, used by compare_fan.py and compare_direct.py; shares no code with lk_random.py and
lk_direct.py.

A cone is (V, H): V_i in QQ^5 (vertices), H_j in QQ^5 (facet forms), H_j(V_i) >= 0, zero iff
incident.  The dual cone is (H, V).  z_L = sum_bars L_ik V_i^V_k [ik] is a 1-cycle with
coefficients in Lambda^2 W; Y a 2-chain with dY = z_L; c_M the 2-cocycle dual to z_M;
lk = <Y, c_M>.
"""
import sys, os, random
CODE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, CODE)
import paths
from hull_lib import homog, hull, Comb, read_firsching, parse_points
from sage.all import QQ, matrix, vector, zero_matrix

PAIRS = [(a, b) for a in range(5) for b in range(a + 1, 5)]


def wedge(X, Y):
    return vector(QQ, [X[a] * Y[b] - X[b] * Y[a] for a, b in PAIRS])


def sgn(x):
    return 1 if x > 0 else (-1 if x < 0 else 0)


class Cone:
    def __init__(self, V, H, apex=0, rev=False):
        self.V = [vector(QQ, v) for v in V]
        self.H = [vector(QQ, h) for h in H]
        n, m = len(V), len(H)
        self.n, self.m = n, m
        S = matrix(QQ, n, m, lambda i, j: self.V[i] * self.H[j])
        assert all(S[i, j] >= 0 for i in range(n) for j in range(m))
        self.slack = S
        self.fac = [tuple(i for i in range(n) if S[i, j] == 0) for j in range(m)]
        C = Comb(n, self.fac)
        assert C.sane()
        self.C = C
        # triangulation
        self.cyc = {}
        self.tri = {}       # G -> list of triangles (sorted tuples)
        bars = set(C.edges)
        for G in C.twofaces:
            cyc = C.cycle(G)
            if rev:
                cyc = cyc[::-1]
            k = apex % len(cyc)
            cyc = cyc[k:] + cyc[:k]
            self.cyc[G] = cyc
            a = cyc[0]
            self.tri[G] = [tuple(sorted((a, cyc[s], cyc[s + 1]))) for s in range(1, len(cyc) - 1)]
            for b in cyc[2:-1]:
                bars.add((min(a, b), max(a, b)))
        self.bars = sorted(bars)
        self.bidx = {e: t for t, e in enumerate(self.bars)}
        self.nb = len(self.bars)
        assert self.nb - 4 * n + 10 == C.g2
        self.g2 = C.g2
        self.tris = sorted(set(t for G in C.twofaces for t in self.tri[G]))
        self.tidx = {t: k for k, t in enumerate(self.tris)}
        self.triG = {t: G for G in C.twofaces for t in self.tri[G]}
        # stresses
        eq = matrix(QQ, 5 * n, self.nb + n)
        for t, (a, b) in enumerate(self.bars):
            for x in range(5):
                eq[5 * a + x, t] = self.V[b][x]
                eq[5 * b + x, t] = self.V[a][x]
        for i in range(n):
            for x in range(5):
                eq[5 * i + x, self.nb + i] = self.V[i][x]
        self.eq = eq
        self.SB = eq.right_kernel().basis_matrix()
        assert self.SB.nrows() == self.g2

    def dual(self, **kw):
        return Cone(self.H, self.V, **kw)

    # ---- orientation / chain complex of the boundary with triangulated 2-faces
    def eps(self, j, t):
        """sign of the triangle t (sorted vertices) in the boundary of the facet j"""
        G = self.triG[t]
        x = next(i for i in self.fac[j] if i not in G)
        y = next(i for i in range(self.n) if self.slack[i, j] != 0)
        return sgn(matrix(QQ, [self.V[t[0]], self.V[t[1]], self.V[t[2]], self.V[x], self.V[y]]).det())

    def complex(self):
        if hasattr(self, 'D2'):
            return
        D2 = matrix(QQ, self.nb, len(self.tris))
        for k, (a, b, c) in enumerate(self.tris):
            D2[self.bidx[(b, c)], k] += 1
            D2[self.bidx[(a, c)], k] -= 1
            D2[self.bidx[(a, b)], k] += 1
        D3 = matrix(QQ, len(self.tris), self.m)
        for G in self.C.twofaces:
            for j in self.C.two_facets[G]:
                for t in self.tri[G]:
                    D3[self.tidx[t], j] = self.eps(j, t)
        assert (D2 * D3).is_zero()
        assert D2.rank() == self.nb - self.n + 1          # H_1 = 0
        assert D3.rank() == self.m - 1 and D2.rank() + D3.rank() == len(self.tris)   # H_2 = 0
        self.D2, self.D3 = D2, D3

    def zcycle(self, Lrow):
        """Lambda^2-valued 1-chain of the stress with bar coefficients Lrow: nb x 10 matrix"""
        Z = matrix(QQ, self.nb, 10)
        for t, (a, b) in enumerate(self.bars):
            Z.set_row(t, Lrow[t] * wedge(self.V[a], self.V[b]))
        return Z

    def bounding(self, Lrow):
        self.complex()
        Z = self.zcycle(Lrow)
        Y = self.D2.solve_right(Z)
        assert self.D2 * Y == Z
        return Y


def cocycle(P, D, Mrow, side=0):
    """P a cone, D = its dual cone (vertices of D = facets of P).  Mrow: bar coefficients of a stress of D.
    Returns the Lambda^2 W*-valued 2-cochain on the triangles of P dual to z_M.
    side: 0/1 = which way round the edge the path of a diagonal of D goes."""
    c = matrix(QQ, len(P.tris), 10)
    PG = {frozenset(P.C.two_facets[G]): G for G in P.C.twofaces}        # pair of facets -> 2-face
    Dedge = set(D.C.edges)
    diag_face = {}
    for E in D.C.twofaces:                 # E = set of facets of P around an edge e of P
        cyc = D.C.cycle(E)
        e = tuple(sorted(set.intersection(*[set(P.fac[j]) for j in E])))
        assert len(e) == 2 and e in P.bidx
        diag_face[E] = (cyc, e)
    for t, (j, jp) in enumerate(D.bars):
        if Mrow[t] == 0:
            continue
        co = Mrow[t] * wedge(P.H[j], P.H[jp])
        if (j, jp) in Dedge:
            G = PG[frozenset((j, jp))]
            tau = P.tri[G][side % len(P.tri[G])]
            c[P.tidx[tau]] += P.eps(jp, tau) * co
        else:
            E = next(E for E in D.C.twofaces if j in E and jp in E)
            cyc, e = diag_face[E]
            L = len(cyc)
            step = 1 if side == 0 else -1
            path = [j]
            while path[-1] != jp:
                path.append(cyc[(cyc.index(path[-1]) + step) % L])
            for s in range(1, len(path)):
                G = PG[frozenset((path[s - 1], path[s]))]
                cand = [tt for tt in P.tri[G] if e[0] in tt and e[1] in tt]
                assert len(cand) == 1
                tau = cand[0]
                c[P.tidx[tau]] += P.eps(path[s], tau) * co
    P.complex()
    assert (P.D3.transpose() * c).is_zero(), "c_M is not a cocycle"
    return c


def lk_matrix(P, D, side=0):
    """matrix (lk(L_a, M_b)) for the bases P.SB, D.SB"""
    Ys = [P.bounding(P.SB[a]) for a in range(P.g2)]
    cs = [cocycle(P, D, D.SB[b], side) for b in range(D.g2)]
    return matrix(QQ, P.g2, D.g2, lambda a, b: sum(Ys[a][k] * cs[b][k] for k in range(len(P.tris))))


def lk_vec(P, D, Lrows, Mrows, side=0):
    """lk for lists of stresses given by bar coefficient vectors"""
    Ys = [P.bounding(L) for L in Lrows]
    cs = [cocycle(P, D, M, side) for M in Mrows]
    return matrix(QQ, len(Lrows), len(Mrows), lambda a, b: sum(Ys[a][k] * cs[b][k] for k in range(len(P.tris))))


def from_points(points, **kw):
    Pm = homog(points)
    fac, nor = hull(Pm)
    return Cone(Pm, nor, **kw)


def examples():
    from fractions import Fraction as Fr
    from itertools import product
    ex = {}
    tri = [(0, 0), (1, 0), (0, 1)]
    ex['D2xD2'] = [list(a) + list(b) for a in tri for b in tri]
    prism = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 1], [0, 1, 1]]
    ex['bipyr(prism)'] = [p + [0] for p in prism] + [[Fr(1, 3), Fr(1, 3), Fr(1, 2), 1], [Fr(1, 4), Fr(1, 3), Fr(2, 5), -1]]
    ex['cube'] = [list(p) for p in product((-1, 1), repeat=4)]
    ex['crosspolytope'] = [[(s if k == a else 0) for k in range(4)] for a in range(4) for s in (1, -1)]
    rng = random.Random(5)
    ex['crosspolytope-generic'] = [[(s * 7 if k == a else 0) + Fr(rng.randint(-9, 9), 10) for k in range(4)] for a in range(4) for s in (1, -1)]
    return ex


def census(nmax=9, need_g2=1, only_dependent=False):
    lines = {}
    with open(os.path.join(CODE, 'data', 'dependent-incidence-equations.tsv')) as fh:
        head = fh.readline().rstrip('\n').split('\t')
        for line in fh:
            r = dict(zip(head, line.rstrip('\n').split('\t')))
            lines[(int(r['n']), int(r['line']))] = r
    for n in range(5, nmax + 1):
        for ln, f, f03, pts in read_firsching(paths.firsching_file(n)):
            g2 = f03 - 3 * (f[0] + f[3]) + 10
            if g2 < need_g2:
                continue
            r = lines.get((n, ln))
            dependent = r is not None and r['corank'] != '0'
            if only_dependent and not dependent:
                continue
            yield '%d-%d' % (n, ln), f, g2, dependent, parse_points(pts)
