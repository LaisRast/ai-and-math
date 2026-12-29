"""Integer geometry for acnode_search_scan.py and acnode_search_build.py (a search, not part of any proof)."""
import itertools
from math import gcd


def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def det(a, b, c): return dot(a, cross(b, c))


def sgn(x): return (x > 0) - (x < 0)


def rich_lines(pts):
    out = set()
    for i, j in itertools.combinations(range(len(pts)), 2):
        l = cross(pts[i], pts[j])
        assert l != (0, 0, 0), "coinciding points"
        s = tuple(k for k in range(len(pts)) if dot(l, pts[k]) == 0)
        if len(s) >= 3: out.add(s)
    return sorted(out)


def prim(v):
    g = 0
    for c in v: g = gcd(g, abs(c))
    v = tuple(c//g for c in v)
    for c in v:
        if c != 0:
            return v if c > 0 else tuple(-x for x in v)


def circuits3(vecs, nl):
    """positive circuits of size 3 among coplanar vectors (list of (label, vector)); nl normal of the plane"""
    out = []
    for (a, u), (b, v), (c, w) in itertools.combinations(vecs, 3):
        if a == b or b == c or a == c: continue            # two copies of a doubled point
        s1, s2, s3 = sgn(det(v, w, nl)), sgn(det(w, u, nl)), sgn(det(u, v, nl))
        if s1 == s2 == s3 and s1 != 0: out.append((a, b, c))
    return out


def state(labels, circ):
    """'empty', 'tied' or 'partial'"""
    if not circ: return "empty"
    comp = {l: l for l in labels}
    def find(x):
        while comp[x] != x: x = comp[x]
        return x
    for t in circ:
        for x in t[1:]: comp[find(x)] = find(t[0])
    return "tied" if len({find(l) for l in labels}) == 1 else "partial"


def line_tables(pts, lines):
    """for every line: dict (tuple of codes per point: +1, -1, 0 = doubled) -> state"""
    T = []
    for l in lines:
        nl = cross(pts[l[0]], pts[l[1]])
        d = {}
        for code in itertools.product((1, -1, 0), repeat=len(l)):
            vecs = []
            for i, c in zip(l, code):
                if c == 0:
                    vecs += [(i, pts[i]), (i, tuple(-x for x in pts[i]))]
                else:
                    vecs.append((i, tuple(c*x for x in pts[i])))
            d[code] = state(l, circuits3(vecs, nl))
        T.append(d)
    return T
