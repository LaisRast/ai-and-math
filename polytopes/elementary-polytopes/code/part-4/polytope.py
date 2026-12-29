"""Polytopes given by their vertex-facet incidences, and exact convex hulls of small point sets.

A polytope is Polytope(d, n, facets): dimension, number of vertices (named 0, ..., n-1), and the
facets as bit masks of vertices. All operations of Part IV that the other programs need are here:
sections, cuts, gluings, polars, pyramids, vertex figures, facets, g_2, isomorphism.
Only the Python standard library is used. Arithmetic with coordinates is exact.
"""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd


def bits(mask):
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def mask_of(elements):
    m = 0
    for i in elements:
        m |= 1 << i
    return m


class Polytope:
    def __init__(self, d, n, facets):
        self.d, self.n, self.facets = d, n, tuple(sorted(set(facets)))
        self.all = (1 << n) - 1
        self._dim = self._graph = self._sections = None

    # ---- faces ----
    def closure(self, x):
        """the smallest face that contains the vertex set x"""
        c = self.all
        for f in self.facets:
            if f & x == x:
                c &= f
        return c

    def dims(self):
        """dictionary face -> dimension, for all faces including the empty face and the polytope"""
        if self._dim is None:
            bottom = self.closure(0)
            level, k, dim = {bottom}, -1, {bottom: -1}
            while level:
                up = set()
                for x in level:
                    cand = {self.closure(x | 1 << v) for v in bits(self.all & ~x)}
                    up |= {c for c in cand if not any(e != c and e & c == e for e in cand)}
                k += 1
                for y in up:
                    if dim.setdefault(y, k) != k:
                        raise ValueError("the face lattice is not graded")
                level = up
            self._dim = dim
        return self._dim

    def faces(self, k):
        return [x for x, j in self.dims().items() if j == k]

    def f_vector(self):
        return [len(self.faces(k)) for k in range(self.d)]

    def check(self):
        """necessary conditions for a face lattice of a d-polytope"""
        dim = self.dims()
        assert dim[self.all] == self.d and dim.get(0) == -1
        assert all(dim[f] == self.d - 1 for f in self.facets)
        assert all(dim.get(1 << v) == 0 for v in range(self.n))
        assert sum((-1) ** (k % 2) for k in dim.values()) == 0
        for x, k in dim.items():
            if k == self.d - 2:
                assert sum(f & x == x for f in self.facets) == 2
        return True

    def graph(self):
        """(adjacency masks of the graph, masks of the related vertices)"""
        if self._graph is None:
            adj, rel = [0] * self.n, [0] * self.n
            for x, k in self.dims().items():
                if k in (1, 2):
                    for v in bits(x):
                        rel[v] |= x & ~(1 << v)
                        if k == 1:
                            adj[v] |= x & ~(1 << v)
            self._graph = adj, rel
        return self._graph

    def g1(self):
        return self.n - self.d - 1

    def g2(self):
        """toric g_2, from the number of bars"""
        if self.d < 3:
            return 0
        b = 0
        for x, k in self.dims().items():
            if k == 1:
                b += 1
            elif k == 2:
                b += bin(x).count("1") - 3
        return b - self.d * self.n + comb(self.d + 1, 2)

    def degree(self, x):
        """number of facets that contain the vertex set x"""
        return sum(f & x == x for f in self.facets)

    def is_simplex(self):
        return self.n == self.d + 1

    def apexes(self):
        return [v for v in range(self.n) if self.all & ~(1 << v) in self.facets]

    # ---- sections and cuts ----
    def is_section(self, s):
        """the definition: s has d elements, every d-1 of them lie in a facet, s does not"""
        return self.degree(s) == 0 and all(self.degree(s & ~(1 << a)) for a in bits(s))

    def sections(self):
        """all sections. The search extends sets of which every subset with at most d-1 elements
        lies in a facet; only the definition is used."""
        if self._sections is None:
            out = []

            def extend(s, size, first):
                if size == self.d:
                    if self.is_section(s):
                        out.append(s)
                    return
                for v in range(first, self.n):
                    t = s | 1 << v
                    if size + 1 == self.d or self.degree(t):
                        extend(t, size + 1, v + 1)
            extend(0, 0, 0)
            self._sections = out
        return self._sections

    def components(self, removed):
        adj, left, out = self.graph()[0], self.all & ~removed, []
        while left:
            comp, new = 0, left & -left
            while new:
                comp |= new
                nxt = 0
                for v in bits(new):
                    nxt |= adj[v]
                new = nxt & left & ~comp
            out.append(comp)
            left &= ~comp
        return out

    def ridges_cut(self, s):
        """M(s): the ridges of the simplex on s that are not faces"""
        return [t for t in (s & ~(1 << a) for a in bits(s)) if self.closure(t) != t]

    def m(self, s):
        return len(self.ridges_cut(s))

    def cut(self, s):
        """the two pieces at the section s, as pairs (piece, list of the old names of its vertices)"""
        sides = self.components(s)
        assert len(sides) == 2, "a section must separate the graph into two components"
        out = []
        for c in sides:
            names = bits(c | s)
            new = {v: i for i, v in enumerate(names)}
            fs = [f & (c | s) for f in self.facets if f & c] + [s]
            out.append((Polytope(self.d, len(names), [mask_of(new[v] for v in bits(f)) for f in fs]), names))
        return out

    # ---- other operations ----
    def face(self, x, k):
        """the k-face x as a polytope, with the old names of its vertices"""
        names = bits(x)
        new = {v: i for i, v in enumerate(names)}
        tr = {f & x for f in self.facets if f & x != x}
        tr = [t for t in tr if not any(t != u and t & u == t for u in tr)]
        return Polytope(k, len(names), [mask_of(new[v] for v in bits(t)) for t in tr]), names

    def vertex_figure(self, v):
        """P/v; its vertices are named by the neighbours of v"""
        names = bits(self.graph()[0][v])
        new = {u: i for i, u in enumerate(names)}
        return Polytope(self.d - 1, len(names),
                        [mask_of(new[u] for u in names if f >> u & 1) for f in self.facets if f >> v & 1]), names

    def polar(self):
        return Polytope(self.d, len(self.facets),
                        [mask_of(j for j, f in enumerate(self.facets) if f >> v & 1) for v in range(self.n)])

    # ---- isomorphism ----
    def colours(self):
        """colour refinement on the incidence graph: (vertex colours, facet colours), type invariant"""
        cv, cf = [0] * self.n, [0] * len(self.facets)
        mem = [bits(f) for f in self.facets]
        at = [[j for j, f in enumerate(self.facets) if f >> v & 1] for v in range(self.n)]
        for _ in range(4):
            cf = [hash((cf[j], tuple(sorted(cv[v] for v in mem[j])))) for j in range(len(mem))]
            cv = [hash((cv[v], tuple(sorted(cf[j] for j in at[v])))) for v in range(self.n)]
        return cv, cf

    def invariant(self):
        cv, cf = self.colours()
        return self.d, self.n, len(self.facets), hash((tuple(sorted(cv)), tuple(sorted(cf))))


def isomorphism(p, q):
    """a bijection of the vertices (list) that maps the facets of p to the facets of q, or None"""
    if p.invariant() != q.invariant():
        return None
    cp, cq = p.colours()[0], q.colours()[0]
    adj, adq = p.graph()[1], q.graph()[1]          # relatedness is preserved
    count = {c: cp.count(c) for c in cp}
    order, left = [], set(range(p.n))
    while left:                                     # rare colours and connected choices first
        v = min(left, key=lambda u: (count[cp[u]], -sum(adj[u] >> w & 1 for w in order), u))
        order.append(v)
        left.discard(v)
    fq, im, used = set(q.facets), [None] * p.n, set()

    def partial_ok(k):
        """the numbers of facets with a given trace on the first k vertices agree"""
        a, b = {}, {}
        for f in p.facets:
            t = mask_of(im[v] for v in order[:k] if f >> v & 1)
            a[t] = a.get(t, 0) + 1
        s = mask_of(im[v] for v in order[:k])
        for f in fq:
            b[f & s] = b.get(f & s, 0) + 1
        return a == b

    def rec(k):
        if k == p.n:
            return True
        v = order[k]
        for w in range(q.n):
            if w in used or cq[w] != cp[v]:
                continue
            if any((adj[v] >> u & 1) != (adq[w] >> im[u] & 1) for u in order[:k]):
                continue
            im[v] = w
            used.add(w)
            if partial_ok(k + 1) and rec(k + 1):
                return True
            used.discard(w)
            im[v] = None
        return False
    return list(im) if rec(0) else None


class Types:
    """gives every polytope a number; two polytopes get the same number iff they are isomorphic"""

    def __init__(self):
        self.table, self.rep = {}, []

    def number(self, p):
        bucket = self.table.setdefault(p.invariant(), [])
        for i in bucket:
            if self.rep[i].facets == p.facets or isomorphism(self.rep[i], p):
                return i
        self.rep.append(p)
        bucket.append(len(self.rep) - 1)
        return len(self.rep) - 1


# ---------- constructions ----------
def simplex(d):
    return Polytope(d, d + 1, [((1 << d + 1) - 1) & ~(1 << i) for i in range(d + 1)])


def polygon(r):
    return Polytope(2, r, [1 << i | 1 << (i + 1) % r for i in range(r)])


def pyramid(p, times=1):
    for _ in range(times):
        p = Polytope(p.d + 1, p.n + 1, [f | 1 << p.n for f in p.facets] + [p.all])
    return p


def hypersimplex(m):
    """Delta(m, 2): the vertices are the edges of the complete graph on m nodes"""
    e = list(combinations(range(m), 2))
    return Polytope(m - 1, len(e), [mask_of(k for k, x in enumerate(e) if i in x) for i in range(m)]
                    + [mask_of(k for k, x in enumerate(e) if i not in x) for i in range(m)])


def product(p, q):
    """vertex (i, j) has the number i * q.n + j"""
    return Polytope(p.d + q.d, p.n * q.n,
                    [mask_of(i * q.n + j for i in bits(f) for j in range(q.n)) for f in p.facets]
                    + [mask_of(i * q.n + j for i in range(p.n) for j in bits(f)) for f in q.facets])


def segment():
    return Polytope(1, 2, [1, 2])


def glue(p, t1, q, t2, beta, cut):
    """the gluing Gamma(p, t1, q, t2, beta, M). beta: dictionary, vertex of t1 -> vertex of t2; cut: the
    set M as a set of masks of ridges in t1. The vertices of p keep their names.
    Returns (incidence structure, does the vertex condition hold, names of the vertices of q)."""
    name = {b: a for a, b in beta.items()}
    k = p.n
    for v in range(q.n):
        if v not in name:
            name[v] = k
            k += 1
    side1 = [f for f in p.facets if f != t1]
    side2 = [mask_of(name[v] for v in bits(f)) for f in q.facets if f != t2]
    assert len(side1) == len(p.facets) - 1 and len(side2) == len(q.facets) - 1
    for tau in cut:
        g1 = next(f for f in side1 if f & tau == tau)
        g2 = next(f for f in side2 if f & tau == tau)
        side1.remove(g1)
        side2.remove(g2)
        side1.append(g1 | g2)
    ok = not any(all(t1 & ~(1 << a) in cut for a in bits(t1) if a != x)
                 and p.degree(1 << x) == p.d and q.degree(1 << beta[x]) == q.d for x in bits(t1))
    return Polytope(p.d, k, side1 + side2), ok, name


def simplex_facets(p):
    return [f for f in p.facets if bin(f).count("1") == p.d]


def block_name(p):
    """name of p as an element of the set B_d of building blocks, or None if it is not one"""
    d, names = p.d, p.apexes()
    if p.is_simplex():
        return "simplex"
    k = len(names)
    x = p.all
    for f in p.facets:                              # the intersection of the bases of all pyramids
        if bin(p.all & ~f).count("1") == 1:
            x &= f
    b = p.face(x, d - k)[0] if k else p
    if b.d == 3:
        return "pyr^%d(K)" % k if not b.sections() else None
    if b.d >= 4 and isomorphism(b, hypersimplex(b.d + 1)):
        return "pyr^%d(Delta(%d,2))" % (k, b.d + 1)
    return None


# ---------- exact linear algebra and convex hulls ----------
def reduce_rows(rows):
    """row reduction over the rationals: (pivot columns, reduced rows)"""
    m, piv, r = [[Fraction(x) for x in row] for row in rows], [], 0
    for c in range(len(m[0]) if m else 0):
        k = next((i for i in range(r, len(m)) if m[i][c]), None)
        if k is None:
            continue
        m[r], m[k] = m[k], m[r]
        h = m[r][c]
        m[r] = [x / h for x in m[r]]
        for i in range(len(m)):
            if i != r and m[i][c]:
                h = m[i][c]
                m[i] = [x - h * y for x, y in zip(m[i], m[r])]
        piv.append(c)
        r += 1
    return piv, m[:r]


def rank(rows):
    return len(reduce_rows(rows)[0])


def kernel_vector(rows, width):
    """integer vector that spans the kernel, or None if the kernel does not have dimension 1"""
    piv, m = reduce_rows(rows)
    if len(piv) != width - 1:
        return None
    free = next(c for c in range(width) if c not in piv)
    v = [Fraction(0)] * width
    v[free] = Fraction(1)
    for row, c in zip(m, piv):
        v[c] = -row[free]
    den = 1
    for x in v:
        den = den * x.denominator // gcd(den, x.denominator)
    return [int(x * den) for x in v]


def hull(points):
    """conv(points) by brute force over all d-subsets, exact. Returns (Polytope, facet forms), or None if the
    points do not span or if one of them is not a vertex. A facet form h has h.(x,1) >= 0 on the polytope."""
    d, n = len(points[0]), len(points)
    hom = [list(p) + [1] for p in points]
    if rank(hom) != d + 1:
        return None
    fac = {}
    for s in combinations(range(n), d):
        ms = mask_of(s)
        if any(ms & f == ms for f in fac):
            continue
        h = kernel_vector([hom[i] for i in s], d + 1)
        if h is None:
            continue
        val = [sum(a * b for a, b in zip(h, x)) for x in hom]
        if min(val) < 0 < max(val):
            continue
        if min(val) < 0:
            h, val = [-a for a in h], [-a for a in val]
        fac[mask_of(i for i in range(n) if val[i] == 0)] = h
    p = Polytope(d, n, list(fac))
    if any(p.closure(1 << v) != 1 << v for v in range(n)):
        return None
    return p, fac
