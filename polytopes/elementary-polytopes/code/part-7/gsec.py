"""
gsec.py -- library: the sections of a 4-polytope type (p2-def-section), their pieces and the
number m (p2-prop-cut); used for p7-prop-cut-classes by gsec_reps.py, gsec_classes.py,
gsec_census.py.  Second implementation (on top of fast_primes.py); pure Python.

A structure is that of fast_primes.py: (n, facets as bitmasks).
Section: four vertices, every three of them in a common facet, the four in no common facet.
By p2-prop-cut the two sides are the connected components of the graph of P without the
section T, and the piece on side k has the facets
   T  and  G & (side_k | T)  for the facets G with a vertex on side k.
Sections of the polar type: sections of the dual structure.
m(T) = number of triangles of T that are not 2-faces of P (each lies in exactly one facet).
A section is essential if both pieces have g_2 >= 1.

sections(S) -> list of (T, m, piece 1, piece 2, g_2 of piece 1, g_2 of piece 2, number of
components); summary(S) -> (sections, essential ones, sections of the polar, essential ones,
anomalies), where an anomaly is a section without exactly two sides or with g_2 of the pieces
negative or not adding up to g_2(S).

  python3 gsec.py

A small test: the simplex has no section; the product of two triangles (g_2 = 1) and its polar
have no essential section and no anomaly.
Expected output: `simplex (0, 0, 0, 0, 0)`, `product of triangles (9, 0, 0, 0, 0)`, last line
`gsec.py: simplex without section, product of triangles without essential section: True`.
Exit status 1 if not.
Runtime: below 1 second.
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp  # noqa: E402

PC = int.bit_count


def edges(S):
    """adjacency bitmasks of the graph of the type: uv is an edge iff the intersection of the facets through u, v is {u, v}"""
    n, F = S
    adj = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            inter = -1
            cnt = 0
            for G in F:
                if G >> u & 1 and G >> v & 1:
                    inter = G if cnt == 0 else inter & G
                    cnt += 1
            if cnt >= 3 and inter == (1 << u | 1 << v):
                adj[u] |= 1 << v
                adj[v] |= 1 << u
    return adj


def components(n, adj, removed):
    left = ((1 << n) - 1) & ~removed
    comps = []
    while left:
        s = left & -left
        comp = s
        fr = s
        while fr:
            v = fr.bit_length() - 1
            fr &= ~(1 << v)
            new = adj[v] & left & ~comp
            comp |= new
            fr |= new
        comps.append(comp)
        left &= ~comp
    return comps


def sections(S, adj=None):
    """list of (T, m, piece1, piece2, g2_1, g2_2); pieces as compressed structures of fast_primes.py"""
    n, F = S
    if adj is None:
        adj = edges(S)
    # pairs in >= 2 common facets, triples in a common facet
    tri = set()
    for G in F:
        vs = [v for v in range(n) if G >> v & 1]
        for t in itertools.combinations(vs, 3):
            tri.add(t)
    out = []
    by = {}
    for t in tri:
        by.setdefault(t[:2], []).append(t[2])
    seen = set()
    for (a, b, c) in tri:
        for d in by.get((a, b), ()):
            if d <= c:
                continue
            if (a, c, d) in tri and (b, c, d) in tri:
                T = 1 << a | 1 << b | 1 << c | 1 << d
                if T in seen:
                    continue
                seen.add(T)
                if any(G & T == T for G in F):
                    continue
                comps = components(n, adj, T)
                if len(comps) != 2:
                    out.append((T, None, None, None, None, None, len(comps)))
                    continue
                m = 0
                for x in (a, b, c, d):
                    t3 = T & ~(1 << x)
                    k = sum(1 for G in F if G & t3 == t3)
                    assert k in (1, 2), k
                    m += k == 1
                pcs = []
                for side in comps:
                    fac = {T}
                    for G in F:
                        if G & side:
                            fac.add(G & (side | T))
                    pcs.append(fp.compress(sorted(fac)))
                g = [fp.g2(Q) for Q in pcs]
                out.append((T, m, pcs[0], pcs[1], g[0], g[1], 2))
    return out


def summary(S):
    """(number of sections, number essential, number of polar sections, number essential polar, anomalies)"""
    res = []
    anom = 0
    for X in (S, fp.dual(S)):
        ss = sections(X)
        g = fp.g2(X)
        ess = 0
        for s in ss:
            if s[1] is None:
                anom += 1
                continue
            if s[4] + s[5] != g or s[4] < 0 or s[5] < 0:
                anom += 1
            if s[4] >= 1 and s[5] >= 1:
                ess += 1
        res += [len(ss), ess]
    return tuple(res) + (anom,)


if __name__ == "__main__":
    simplex = (5, tuple(31 & ~(1 << i) for i in range(5)))
    P = fp.product_of_triangles()
    a, b = summary(simplex), summary(P)
    print("simplex", a)
    print("product of triangles", b)
    ok = a == (0, 0, 0, 0, 0) and fp.g2(P) == 1 and b[1] == 0 and b[3] == 0 and b[4] == 0
    print("gsec.py: simplex without section, product of triangles without essential section:", ok)
    sys.exit(0 if ok else 1)
