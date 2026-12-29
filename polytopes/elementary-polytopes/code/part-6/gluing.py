"""Polytopes as lists of facets, for the programs of Part VI.

A polytope is a list of facets, and a facet is a bitmask: bit v is set if the vertex v is in the facet.
Sections, merged ridges and gluings are as in Parts II and IV: `glue` replaces two simplex facets with the same
vertices by the union of the two polytopes, and merges the facets across the ridges (section minus a), a in `merged`.
"""
from itertools import combinations
from math import comb


def bits(mask):
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def mask(elements):
    return sum(1 << v for v in elements)


def simplex(d):
    full = (1 << d + 1) - 1
    return [full ^ (1 << i) for i in range(d + 1)]


def vertex_set(facets):
    out = 0
    for f in facets:
        out |= f
    return out


def pyramid(facets):
    """The apex gets the first free number."""
    base = vertex_set(facets)
    apex = 1 << base.bit_length()
    return [f | apex for f in facets] + [base]


def polar(facets):
    return [mask(j for j, f in enumerate(facets) if f >> v & 1) for v in bits(vertex_set(facets))]


def hypersimplex(m):
    """Delta(m, 2); vertices are the pairs of {0, ..., m-1} in lexicographic order."""
    pairs = list(combinations(range(m), 2))
    with_i = [mask(k for k, p in enumerate(pairs) if i in p) for i in range(m)]
    without_i = [mask(k for k, p in enumerate(pairs) if i not in p) for i in range(m)]
    return with_i + without_i if m > 3 else without_i


def count(facets, s):
    return sum(1 for f in facets if f & s == s)


def closure(facets, s):
    """Smallest face that contains s; -1 (all bits) if s lies in no facet."""
    out = -1
    for f in facets:
        if f & s == s:
            out &= f
    return out


def is_face(facets, s):
    return closure(facets, s) == s


def relabel(facets, image):
    return [mask(image[v] for v in bits(f)) for f in facets]


def glue(first, second, section, merged, d):
    """Glue along the common simplex facet `section`; `merged` is the mask of the a for which (section minus a) is merged.
    Returns None if the vertex condition fails."""
    assert section in first and section in second
    elements = bits(section)
    for p in elements:
        if (section ^ (1 << p)) & ~merged == 0:
            if count(first, 1 << p) == d and count(second, 1 << p) == d:
                return None
    left = [f for f in first if f != section]
    right = [f for f in second if f != section]
    for a in elements:
        if merged >> a & 1:
            ridge = section ^ (1 << a)
            (f,) = [f for f in left if f & ridge == ridge]
            (g,) = [g for g in right if g & ridge == ridge]
            left.remove(f)
            right.remove(g)
            left.append(f | g)
    return left + right


def glue_simplex(facets, section, merged, d):
    """Glue a simplex with one new vertex."""
    new = 1 << vertex_set(facets).bit_length()
    leaf = [section] + [section ^ (1 << a) | new for a in bits(section)]
    return glue(facets, leaf, section, merged, d)


def faces_by_dimension(facets, d):
    """List with the faces of dimension -1, 0, ..., d (index = dimension + 1)."""
    full = vertex_set(facets)
    found = {full}
    front = {full}
    while front:
        front = {a & f for a in front for f in facets} - found
        found |= front
    rank = {}
    for s in sorted(found, key=lambda x: x.bit_count()):
        rank[s] = 1 + max((rank[t] for t in rank if t & s == t), default=-2)
    out = [[] for _ in range(d + 2)]
    for s, r in rank.items():
        out[r + 1].append(s)
    assert out[-1] == [full]
    return out


def f_vector(facets, d):
    return [len(level) for level in faces_by_dimension(facets, d)[1:-1]]


def polygon_numbers(facets, d):
    """p_0, ..., p_(d-2) directly from the definition: polygons Psi/Theta with dim Psi = dim Theta + 3."""
    level = faces_by_dimension(facets, d)
    p = [0] * (d - 1)
    for t in range(-1, d - 2):
        for theta in level[t + 1]:
            above = [e for e in level[t + 2] if e & theta == theta]
            for psi in level[t + 4]:
                if psi & theta == theta:
                    p[d - 3 - t] += sum(1 for e in above if e & psi == e) - 3
    return p


def lambda_numbers(f, d):
    """The numbers lambda_0, ..., lambda_(d-2) that belong to an f-vector."""
    g = [f[k] - comb(d + 1, k + 1) for k in range(d)]
    lam = [0] * (d + 2)
    lam[0] = g[0]
    for k in range(d - 1, 1, -1):
        lam[d - k] = comb(d, k) * lam[0] - g[k] - lam[d - 1 - k]
    return lam[: d - 1]


def polygon_numbers_from_lambda(lam, d):
    e = list(lam) + [0, 0, 0]
    return [
        comb(d - j, 2) * e[j] - (d - j - 1) * (j + 1) * e[j + 1] + comb(j + 2, 2) * e[j + 2]
        for j in range(d - 1)
    ]


def canonical_form(facets):
    """The same tuple for isomorphic vertex-facet incidences, by colour refinement and backtracking."""
    n = vertex_set(facets).bit_length()
    at_vertex = [[j for j, f in enumerate(facets) if f >> v & 1] for v in range(n)]
    members = [bits(f) for f in facets]

    def refine(colour):
        k = len(set(colour))
        while True:
            of_facet = [tuple(sorted(colour[v] for v in f)) for f in members]
            key = [(colour[v], tuple(sorted(of_facet[j] for j in at_vertex[v]))) for v in range(n)]
            index = {t: i for i, t in enumerate(sorted(set(key)))}
            colour = [index[t] for t in key]
            if len(index) == k:
                return colour, k
            k = len(index)

    best = None
    stack = [refine([len(a) for a in at_vertex])]
    while stack:
        colour, k = stack.pop()
        if k == n:
            form = tuple(sorted(mask(colour[v] for v in f) for f in members))
            if best is None or form < best:
                best = form
            continue
        size = [0] * n
        for c in colour:
            size[c] += 1
        cell = min((c for c in range(n) if size[c] > 1), key=lambda c: (size[c], c))
        for v in range(n):
            if colour[v] == cell:
                split = [2 * c + 1 for c in colour]
                split[v] -= 1
                stack.append(refine(split))
    return best
