"""
Helper library of the independent re-checks stresses_check.py and census_check.py: 4-polytopes
given by rational vertices.  Pure Python, exact integer arithmetic.  Imports no other script.

  homog(points)            -> integer homogeneous 5-vectors
  hull(P)                  -> (facets as sorted tuples of vertex indices, normals)   brute force
  Comb(n, facets)          -> combinatorial data computed from the vertex-facet incidences only
"""
from fractions import Fraction
from itertools import combinations
from math import gcd
import ast
import sys
sys.set_int_max_str_digits(0)

_PAIRS = [(a, b) for a in range(5) for b in range(a + 1, 5)]
_LAPLACE = []
for omit in range(5):
    cols = [c for c in range(5) if c != omit]
    terms = []
    for ia in range(4):
        for ib in range(ia + 1, 4):
            rest = [cols[t] for t in range(4) if t not in (ia, ib)]
            sign = -1 if (ia + ib + 1) % 2 else 1
            terms.append(((cols[ia], cols[ib]), (rest[0], rest[1]), sign))
    _LAPLACE.append(((-1) ** omit, terms))


def homog(points):
    out = []
    for p in points:
        fr = [Fraction(x) for x in p]
        den = 1
        for x in fr:
            den = den * x.denominator // gcd(den, x.denominator)
        out.append(tuple(int(x * den) for x in fr) + (den,))
    return out


def _m2(a, b):
    return {(c, d): a[c] * b[d] - a[d] * b[c] for (c, d) in _PAIRS}


def normal4(m12, m34):
    """kernel vector of the 4x5 matrix with rows p,q,r,s, from the 2x2 minors of (p,q), (r,s)"""
    h = []
    for sg, terms in _LAPLACE:
        v = 0
        for ab, cd, s in terms:
            v += s * m12[ab] * m34[cd]
        h.append(sg * v)
    return h


def hull(P):
    n = len(P)
    m2 = {}
    for i in range(n):
        for j in range(i + 1, n):
            m2[(i, j)] = _m2(P[i], P[j])
    facets = []
    fsets = []
    normals = []
    for S in combinations(range(n), 4):
        ss = set(S)
        if any(ss <= F for F in fsets):
            continue
        h = normal4(m2[(S[0], S[1])], m2[(S[2], S[3])])
        if not any(h):
            continue
        vals = [sum(a * b for a, b in zip(h, p)) for p in P]
        pos = any(v > 0 for v in vals)
        neg = any(v < 0 for v in vals)
        if pos and neg:
            continue
        F = set(i for i, v in enumerate(vals) if v == 0)
        if neg:
            h = [-x for x in h]
        g = 0
        for x in h:
            g = gcd(g, x)
        h = tuple(x // g for x in h)
        fsets.append(F)
        facets.append(tuple(sorted(F)))
        normals.append(h)
    order = sorted(range(len(facets)), key=lambda t: facets[t])
    return [facets[t] for t in order], [normals[t] for t in order]


class Comb:
    """Combinatorics of a 4-polytope from its vertex-facet incidences."""

    def __init__(self, n, facets):
        self.n = n
        self.fv = [frozenset(F) for F in facets]
        self.m = len(self.fv)
        self.vf = [frozenset(j for j in range(self.m) if i in self.fv[j]) for i in range(n)]
        self.f03 = sum(len(F) for F in self.fv)
        self._faces()

    def closure(self, S):
        js = None
        for i in S:
            js = self.vf[i] if js is None else js & self.vf[i]
        if not js:
            return frozenset(range(self.n))
        out = None
        for j in js:
            out = self.fv[j] if out is None else out & self.fv[j]
        return out

    def _faces(self):
        n = self.n
        self.edges = []
        for a in range(n):
            for b in range(a + 1, n):
                if self.vf[a] & self.vf[b] and self.closure((a, b)) == frozenset((a, b)):
                    self.edges.append((a, b))
        self.eset = set(self.edges)
        two = {}
        for j in range(self.m):
            for k in range(j + 1, self.m):
                G = self.fv[j] & self.fv[k]
                if len(G) >= 3:
                    two.setdefault(G, set()).update((j, k))
        self.twofaces = sorted(two, key=sorted)
        self.two_facets = two
        self.f = (n, len(self.edges), len(self.twofaces), self.m)
        self.f02 = sum(len(G) for G in self.twofaces)
        self.g2 = self.f[1] + self.f02 - 3 * self.f[2] - 4 * n + 10
        self.g2b = self.f03 - 3 * (n + self.m) + 10
        self.euler = self.f[0] - self.f[1] + self.f[2] - self.f[3]
        self.nbr = [set() for _ in range(n)]
        for a, b in self.edges:
            self.nbr[a].add(b)
            self.nbr[b].add(a)

    def sane(self):
        """necessary conditions for the incidences to be those of a 4-polytope (cheap)"""
        if self.euler != 0 or self.g2 != self.g2b:
            return False
        for G in self.twofaces:
            if len(self.two_facets[G]) != 2:
                return False
            # edges inside G form one cycle
            deg = {v: 0 for v in G}
            for a in G:
                for b in G:
                    if a < b and (a, b) in self.eset:
                        deg[a] += 1
                        deg[b] += 1
            if any(d != 2 for d in deg.values()):
                return False
        for i in range(self.n):
            if len(self.vf[i]) < 4:
                return False
        return True

    def dual(self):
        return Comb(self.m, [tuple(sorted(self.vf[i])) for i in range(self.n)])

    def is_pyramid(self):
        return any(len(F) == self.n - 1 for F in self.fv)

    def simple_vertices(self):
        return [i for i in range(self.n) if len(self.vf[i]) == 4]

    def simplex_facets(self):
        return [j for j in range(self.m) if len(self.fv[j]) == 4]

    def tri(self, a, b, c):
        return frozenset((a, b, c)) in self.two_facets

    def missing_tetrahedra(self):
        out = []
        fs = set(self.fv)
        tris = [G for G in self.twofaces if len(G) == 3]
        tset = set(tris)
        for G in tris:
            a, b, c = sorted(G)
            for d in range(c + 1, self.n):
                if (frozenset((a, b, d)) in tset and frozenset((a, c, d)) in tset
                        and frozenset((b, c, d)) in tset):
                    T = frozenset((a, b, c, d))
                    if T not in fs:
                        out.append(tuple(sorted(T)))
        return out

    def cycle(self, G):
        """vertices of the 2-face G in cyclic order"""
        G = sorted(G)
        cyc = [G[0]]
        prev = None
        while True:
            cur = cyc[-1]
            nxt = [b for b in G if b != cur and b != prev and
                   ((min(cur, b), max(cur, b)) in self.eset)]
            nxt = [b for b in nxt if b not in cyc]
            if not nxt:
                break
            prev = cur
            cyc.append(nxt[0])
        assert len(cyc) == len(G)
        return cyc

    # ---- flag peeling (Proposition 2.12), d = 4 ----
    def _indep_vertices(self, N):
        if len(N) <= 3:
            return True
        if len(N) > 4:
            return False
        for u in N:
            rest = [x for x in N if x != u]
            if u not in self.closure(rest):
                return True
        return False

    def flag_peel(self, alive=None):
        """alive: set of incidences (i, j) still to be killed (default all).  A node can be deleted
        when the other ends of its alive incidences are flag independent; deleting kills them.
        Returns the set of incidences that cannot be removed."""
        D = self.dual()
        if alive is None:
            alive = set((i, j) for j in range(self.m) for i in self.fv[j])
        alive = set(alive)
        changed = True
        while changed and alive:
            changed = False
            for i in range(self.n):
                N = [j for j in self.vf[i] if (i, j) in alive]
                if N and D._indep_vertices(N):
                    for j in N:
                        alive.discard((i, j))
                    changed = True
            for j in range(self.m):
                N = [i for i in self.fv[j] if (i, j) in alive]
                if N and self._indep_vertices(N):
                    for i in N:
                        alive.discard((i, j))
                    changed = True
        return alive


def canon_key(n, facets):
    """isomorphism-invariant key (not a complete invariant): refined degree data"""
    C = facets if isinstance(facets, Comb) else Comb(n, facets)
    col = {('v', i): (len(C.vf[i]), len(C.nbr[i])) for i in range(C.n)}
    col.update({('f', j): (len(C.fv[j]),) for j in range(C.m)})
    for _ in range(4):
        new = {}
        for i in range(C.n):
            new[('v', i)] = hash((col[('v', i)], tuple(sorted(col[('f', j)] for j in C.vf[i])),
                                  tuple(sorted(col[('v', k)] for k in C.nbr[i]))))
        for j in range(C.m):
            new[('f', j)] = hash((col[('f', j)], tuple(sorted(col[('v', i)] for i in C.fv[j]))))
        col = new
    return (C.f, tuple(sorted(col[('v', i)] for i in range(C.n))),
            tuple(sorted(col[('f', j)] for j in range(C.m))))


def read_firsching(path):
    """yields (line number from 1, header f-vector, f03, points)"""
    with open(path) as fh:
        for ln, line in enumerate(fh, 1):
            line = line.strip()
            if not line:
                continue
            a = line.index(')') + 1
            f = ast.literal_eval(line[:a])
            rest = line[a:].strip()
            b = rest.index(' ')
            f03 = int(rest[:b])
            yield ln, f, f03, rest[b:].strip()


def parse_points(s):
    s = s.strip()
    if "'" in s:
        return [[Fraction(x) for x in row] for row in ast.literal_eval(s)]
    import re
    out = []
    for r in re.findall(r'\[([^\[\]]+)\]', s):
        out.append([Fraction(x.strip()) for x in r.split(',')])
    return out
