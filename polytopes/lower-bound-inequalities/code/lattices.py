"""Face lattices and toric g-numbers of polytopes, from the vertex sets of the facets. Plain Python 3, exact."""
from itertools import combinations
from math import comb


class Lattice:
    """all faces, as bit masks of their vertices; built from the facets by intersection"""
    def __init__(self, nv, facets):
        masks = [sum(1 << v for v in f) for f in facets]; self.full = (1 << nv) - 1
        S = {self.full}; new = {self.full}
        while new:
            new = {x & f for x in new for f in masks} - S; S |= new
        self.faces = sorted(S, key=lambda x: bin(x).count('1')); self.dim = {}
        for y in self.faces:                                # dimension = length of a longest chain
            self.dim[y] = max((self.dim[x] for x in self.dim if x & y == x), default=-2) + 1
        self.d = self.dim[self.full]; self.by = {}
        for x in self.faces: self.by.setdefault(self.dim[x], []).append(x)
        assert self.by[-1] == [0] and len(self.by[0]) == nv
        assert sum((-1) ** i * len(self.by[i]) for i in self.by) == 0


def toric(P, x=0):
    """the lists g_0, g_1, ... of the quotients y/x for all faces y that contain x"""
    g = {x: [1]}
    for y in P.faces:
        if y & x != x or y == x: continue
        e = P.dim[y] - P.dim[x] - 1; h = [0] * (e + 1)
        for z in g:
            if z & y == z:
                n = P.dim[y] - P.dim[z] - 1
                for i, a in enumerate(g[z]):
                    for j in range(n + 1): h[i + j] += a * (-1) ** (n - j) * comb(n, j)
        assert h == h[::-1]
        g[y] = [h[0]] + [h[i] - h[i - 1] for i in range(1, e // 2 + 1)]
    return g


# polytopes as pairs (number of vertices, vertex sets of the facets)
def simplex(d): return d + 1, [[j for j in range(d + 1) if j != i] for i in range(d + 1)]
def polygon(n): return n, [[i, (i + 1) % n] for i in range(n)]
def polar(P): return len(P[1]), [[j for j, f in enumerate(P[1]) if v in f] for v in range(P[0])]
def product(P, Q):
    (n, F), (m, G) = P, Q
    return n * m, [[a * m + b for a in f for b in range(m)] for f in F] + [[a * m + b for a in range(n) for b in g] for g in G]
def join(P, Q):
    (n, F), (m, G) = P, Q
    return n + m, [list(f) + [n + b for b in range(m)] for f in F] + [list(range(n)) + [n + b for b in g] for g in G]
def pyramid(P): return join(P, (1, [[]]))
def free_sum(P, Q): return polar(product(polar(P), polar(Q)))
segment = (2, [[0], [1]])
def bipyramid(P): return free_sum(P, segment)
def prism(P): return product(P, segment)
def hypersimplex(n, k):
    V = list(combinations(range(n), k))
    F = [[j for j, v in enumerate(V) if (i in v) == s] for i in range(n) for s in (True, False)]
    return len(V), [f for f in F if not any(set(f) < set(e) for e in F)]
