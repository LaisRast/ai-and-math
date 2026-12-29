"""Helper library of small_examples.py: exact linear algebra and convex hulls with Python Fractions
(no Sage).  Imports no other script."""
from fractions import Fraction as Fr
from itertools import combinations


def rank(M):
    M = [list(map(Fr, r)) for r in M]
    if not M:
        return 0
    rows, cols = len(M), len(M[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c] / pv
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
        if r == rows:
            break
    return r


def nullspace(M, ncols=None):
    """Right nullspace basis of M (list of rows)."""
    M = [list(map(Fr, r)) for r in M]
    cols = len(M[0]) if M else ncols
    rows = len(M)
    pivcols = []
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [a / pv for a in M[r]]
        for i in range(rows):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        pivcols.append(c)
        r += 1
        if r == rows:
            break
    free = [c for c in range(cols) if c not in pivcols]
    basis = []
    for fc in free:
        v = [Fr(0)] * cols
        v[fc] = Fr(1)
        for i, pc in enumerate(pivcols):
            v[pc] = -M[i][fc]
        basis.append(v)
    return basis


def facets(pts):
    """Facets of conv(pts) (full-dim): list of (frozenset vertex idx, (a, beta)) with a.y <= beta."""
    pts = [list(map(Fr, p)) for p in pts]
    d = len(pts[0])
    n = len(pts)
    found = {}
    for S in combinations(range(n), d):
        # hyperplane through pts[S]: solve [p,1].(a,-beta)=0
        A = [p + [Fr(1)] for p in (pts[i] for i in S)]
        ns = nullspace(A)
        if len(ns) != 1:
            continue
        h = ns[0]
        a, beta = h[:d], -h[d]
        vals = [sum(x * y for x, y in zip(a, p)) - beta for p in pts]
        if all(v <= 0 for v in vals):
            pass
        elif all(v >= 0 for v in vals):
            a = [-x for x in a]; beta = -beta
            vals = [-v for v in vals]
        else:
            continue
        F = frozenset(i for i, v in enumerate(vals) if v == 0)
        if F not in found:
            found[F] = (a, beta)
    # keep only maximal (all are facets since d affinely independent points)
    return found


def vertices(pts):
    """indices of vertices of conv(pts)"""
    F = facets(pts)
    vs = set()
    for f in F:
        vs |= f
    # a point lying in facets whose intersection is just itself is a vertex; check
    res = []
    for i in vs:
        inter = None
        for f in F:
            if i in f:
                inter = set(f) if inter is None else inter & f
        if inter == {i}:
            res.append(i)
    return sorted(res)


def face_lattice(Fsets, nverts):
    """all nonempty faces as frozensets of vertices (intersections of facets), plus dims via chains"""
    faces = set(Fsets)
    frontier = set(Fsets)
    while frontier:
        new = set()
        for a in frontier:
            for b in Fsets:
                c = a & b
                if c and c not in faces:
                    new.add(c)
        faces |= new
        frontier = new
    return faces


def face_dims(faces, d):
    # dimension = length of longest chain below minus... use rank by containment
    faces = sorted(faces, key=len)
    dim = {}
    for f in faces:
        subs = [g for g in faces if g < f]
        dim[f] = 0 if not subs else 1 + max(dim[g] for g in subs)
    return dim


def fvector(pts):
    pts = [list(map(Fr, p)) for p in pts]
    d = len(pts[0])
    F = facets(pts)
    faces = face_lattice(list(F.keys()), len(pts))
    dims = face_dims(faces, d)
    fv = [0] * d
    for f, k in dims.items():
        fv[k] += 1
    return fv, F, dims


def g2_from(dims, d):
    f = [0] * d
    f02 = 0
    for g, k in dims.items():
        f[k] += 1
        if k == 2:
            f02 += len(g)
    from math import comb
    return f[1] + f02 - 3 * f[2] - d * f[0] + comb(d + 1, 2)


def centered(pts):
    pts = [list(map(Fr, p)) for p in pts]
    n = len(pts); d = len(pts[0])
    c = [sum(p[k] for p in pts) / n for k in range(d)]
    return [[p[k] - c[k] for k in range(d)] for p in pts]


def jacobian_corank(pts):
    """pts: vertices; recentre at vertex barycentre; return (mu, rank, c, NG, facets)"""
    pts = centered(pts)
    d = len(pts[0]); n = len(pts)
    F = facets(pts)
    Fl = list(F.items())
    m = len(Fl)
    b = []
    for (S, (a, beta)) in Fl:
        b.append([x / beta for x in a])  # beta > 0 since 0 interior
    rows = []
    for j, (S, _) in enumerate(Fl):
        for i in sorted(S):
            r = [Fr(0)] * (d * (n + m))
            for k in range(d):
                r[d * i + k] = b[j][k]
                r[d * n + d * j + k] = pts[i][k]
            rows.append(r)
    mu = len(rows)
    rk = rank(rows)
    NG = d * (n + m) - mu
    return mu, rk, mu - rk, NG, Fl, b, pts
