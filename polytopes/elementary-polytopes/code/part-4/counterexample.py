"""The counterexample to Kalai's colouring conjecture: an elementary 4-polytope P with 14 vertices and a
triangulation Tr of its 2-faces for which the graph of all bars is not 5-colourable.

Starts from the coordinates and checks, in exact arithmetic,
  - the table of the facets and the table of the 2-faces in the text, entry by entry;
  - f = (14, 40, 42, 16), the six quadrilaterals with their cyclic orders, g_2 = 0;
  - the lists of bars used in the proof (two Moser spindles and the vertices r, f, F);
  - the graph G(P, Tr) has no 5-colouring and has the 6-colouring of the text; the graph of P is even
    4-colourable;
  - the four additional statements: critical edges, all 64 triangulations, the 12 sections, the rank 46;
  - the pyramids over P in dimensions 5, 6, 7 with one more colour for each dimension.
"""
from itertools import combinations, product as cartesian
from polytope import Polytope, bits, hull, mask_of, pyramid, rank

NAMES = "pqrsabefgABEFG"
UPPER = dict(a=(1, 1, 1, 1), b=(1, 1, 0, 2), e=(0, 2, 0, 1), f=(1, 0, 0, 3), g=(0, 1, 1, 1))
X = dict(p=(3, 0, 0, 0), q=(0, 0, 0, 0), r=(0, 3, 0, 0), s=(0, 0, 3, 0), **UPPER)
X.update({k.upper(): v[:3] + (-v[3],) for k, v in UPPER.items()})
IDX = {c: i for i, c in enumerate(NAMES)}


def M(word):
    return mask_of(IDX[c] for c in word)


def word(mask):
    return "".join(NAMES[i] for i in bits(mask))


def mirror(w):
    return "".join(c if c in "pqrs" else c.swapcase() for c in w)


def pairs(text):
    return {frozenset(w) for w in text.split()}


# ---- the tables of the text ----
TABLE = {   # name: (linear function as constant and coefficients of x, y, z, t; values at p q r s a b e f g A B E F G)
    "Z": ((0, 0, 0, 1, 0), (0, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1)),
    "X": ((0, 1, 0, 0, 0), (3, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0)),
    "Y": ((0, 0, 1, 0, 0), (0, 0, 3, 0, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1)),
    "S": ((3, -1, -1, -1, 0), (0, 3, 0, 0, 0, 1, 1, 2, 1, 0, 1, 1, 2, 1)),
    "D1": ((3, 0, -1, -1, -1), (3, 3, 0, 0, 0, 0, 0, 0, 0, 2, 4, 2, 6, 2)),
    "D2": ((9, -3, -2, -2, -2), (0, 9, 3, 3, 0, 0, 3, 0, 3, 4, 8, 7, 12, 7)),
    "D3": ((6, -2, -2, -1, -1), (0, 6, 0, 3, 0, 0, 1, 1, 2, 2, 4, 3, 7, 4)),
    "D4": ((9, -3, -1, -3, -2), (0, 9, 6, 0, 0, 1, 5, 0, 3, 4, 9, 9, 12, 7)),
    "D5": ((0, 6, 1, 1, -2), (18, 0, 3, 3, 6, 3, 0, 0, 0, 10, 11, 4, 12, 4)),
    "D6": ((0, 3, 1, 0, -1), (9, 0, 3, 0, 3, 2, 1, 0, 0, 5, 6, 3, 6, 2)),
}
ROWS = {    # facet: its 2-faces with the other facet; "~" marks the rows whose mirror images are to be added
    "Z": ("pqrbefBEF", "bpr:D3 bfp:D2 efq:D5 bfer:D1 ~", "fpFq:Y eqEr:X"),
    "X": ("qrsegEG", "egq:D5 gqs:D6 egsr:D1 ~", "eqEr:Z"),
    "Y": ("pqsfF", "fqs:D6 fps:D4 ~", "fpFq:Z"),
    "S": ("prsaA", "apr:D3 aps:D4 ars:D1 ~", ""),
    "D1": ("rsabefg", "afs:D4 abf:D2 abr:D3 ars:S efg:D5 fgs:D6 bfer:Z egsr:X", ""),
    "D2": ("pabf", "afp:D4 abp:D3 abf:D1 bfp:Z", ""),
    "D3": ("prab", "abp:D2 abr:D1 apr:S bpr:Z", ""),
    "D4": ("psaf", "afp:D2 afs:D1 aps:S fps:Y", ""),
    "D5": ("qefg", "fgq:D6 efg:D1 egq:X efq:Z", ""),
    "D6": ("qsfg", "fgq:D5 fgs:D1 gqs:X fqs:Y", ""),
}
QUADRILATERALS = ["bfer", "egsr", "BFEr", "EGsr", "fpFq", "eqEr"]
DIAGONALS = pairs("be gr BE Gr fF qr")
SPINDLE = pairs("ab ap bp as ps eg eq gq gs qs be")


def colouring(vertices, edges, k):
    """a proper colouring with at most k colours, or None; complete search"""
    nb = {v: set() for v in vertices}
    for e in edges:
        v, w = e
        nb[v].add(w)
        nb[w].add(v)
    col = {}

    def rec(used):
        if len(col) == len(vertices):
            return True
        v = max((u for u in vertices if u not in col),
                key=lambda u: (len({col[w] for w in nb[u] if w in col}), len(nb[u])))
        for c in range(min(used + 1, k)):
            if all(col.get(w) != c for w in nb[v]):
                col[v] = c
                if rec(max(used, c + 1)):
                    return True
                del col[v]
        return False
    return dict(col) if rec(0) else None


def main():
    P, forms = hull([X[c] for c in NAMES])
    P.check()
    assert P.f_vector() == [14, 40, 42, 16]

    facet = {}
    for name, (h, values) in TABLE.items():
        for bar in (False, True):
            g = h[:4] + (-h[4],) if bar else h
            val = [g[0] + sum(a * b for a, b in zip(g[1:], X[c])) for c in NAMES]
            if not bar:
                assert tuple(val) == values, name
            assert min(val) == 0
            facet[name + ("'" if bar and name[0] == "D" else "")] = mask_of(i for i in range(14) if val[i] == 0)
    assert len(facet) == 16 and set(facet.values()) == set(P.facets)
    print("table of the facets: agrees with the hull (16 facets)")

    two = set(P.faces(2))
    seen = set()
    for name, (verts, rows, single) in ROWS.items():
        assert facet[name] == M(verts)
        entries = [x.split(":") for x in rows.replace("~", "").split()]
        if "~" in rows:
            entries += [[mirror(w), n + "'" if n[0] == "D" else n] for w, n in entries]
        entries += [x.split(":") for x in single.split()]
        for w, other in entries:
            assert facet[name] & facet[other] == M(w) and M(w) in two
        assert {M(w) for w, _ in entries} == {x for x in two if x & facet[name] == x}
        assert len(entries) == len({M(w) for w, _ in entries})
        seen |= {M(w) for w, _ in entries} | {M(mirror(w)) for w, _ in entries}
    assert seen == two
    print("table of the 2-faces: agrees with the hull (42 faces of dimension 2)")

    edges = {frozenset(word(x)) for x in P.faces(1)}
    assert {x for x in two if bin(x).count("1") > 3} == {M(w) for w in QUADRILATERALS}
    for w in QUADRILATERALS:
        assert all(frozenset((w[i], w[(i + 1) % 4])) in edges for i in range(4))
    bars = edges | DIAGONALS
    assert all(sum(d <= set(w) for d in DIAGONALS) == 1 for w in QUADRILATERALS) and not DIAGONALS & edges
    assert len(bars) == 46 and P.g2() == 0 == len(bars) - 4 * 14 + 10
    print("f = (14, 40, 42, 16), 46 bars, g_2 = 0")

    # the bars as in the proof
    lower = {frozenset(mirror("".join(e))) for e in SPINDLE}
    proof = SPINDLE | lower | {frozenset("fF")}
    for apex, base in (("r", "abpsegq"), ("f", "abpsegq"), ("r", "ABpsEGq"), ("F", "ABpsEGq")):
        proof |= {frozenset((apex, c)) for c in base}
    assert proof == bars
    assert colouring("abpsegq", SPINDLE, 3) is None and colouring("abpsegq", SPINDLE, 4)
    assert colouring(NAMES, bars, 5) is None
    six = ["rf", "F", "bsB", "agAG", "pq", "eE"]
    assert sorted("".join(six)) == sorted(NAMES)
    assert not any(frozenset(e) in bars for c in six for e in combinations(c, 2))
    assert colouring(NAMES, edges, 4) and colouring(NAMES, edges, 3) is None
    print("the bars are those of the proof; no 5-colouring; the 6-colouring of the text is proper;")
    print("the graph of P has chromatic number 4")

    assert all(colouring(NAMES, bars - {e}, 5) for e in bars)
    print("without any one of the 46 edges the graph is 5-colourable")
    bad = [t for t in cartesian(*[(w[0] + w[2], w[1] + w[3]) for w in QUADRILATERALS])
           if colouring(NAMES, edges | {frozenset(x) for x in t}, 5) is None]
    assert [{frozenset(x) for x in t} for t in bad] == [DIAGONALS]
    print("among the 64 triangulations of the 2-faces only this one is not 5-colourable")

    sections = P.sections()
    assert all(len(P.components(s)) == 2 for s in sections)
    compatible = [s for s in sections if all(frozenset(e) in bars for e in combinations(word(s), 2))]
    assert len(sections) == 12 and not compatible and M("pqrs") in sections and P.m(M("pqrs")) == 4
    print("sections:", " ".join(sorted(word(s) for s in sections)), "- none is compatible with Tr")

    rows = []
    for e in bars:
        v, w = sorted(e)
        z = [a - b for a, b in zip(X[v], X[w])]
        rows.append([c for u in NAMES for c in (z if u == v else [-t for t in z] if u == w else [0] * 4)])
    assert rank(rows) == 46
    print("the rigidity matrix of the 46 bars has rank 46")

    G, V, Y = set(bars), list(NAMES), P
    for d in (5, 6, 7):
        Y = pyramid(Y)
        G |= {frozenset((str(d), v)) for v in V}
        V.append(str(d))
        quads = [x for x in Y.faces(2) if bin(x).count("1") > 3]
        assert Y.g2() == 0 and quads == [x for x in quads if x < 1 << 14] and len(quads) == 6
        assert colouring(V, G, d + 1) is None and colouring(V, G, d + 2)
    print("pyramids for d = 5, 6, 7: elementary, chromatic number d + 2")


main()
