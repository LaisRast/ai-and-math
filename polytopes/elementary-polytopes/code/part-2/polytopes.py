"""Library: combinatorial 3- and 4-polytopes given by their vertex-facet incidences.

A polytope is a pair (n, F): the vertices are 0, ..., n-1, and F is a tuple of integers, one for
every facet; bit v of the integer is set if the vertex v lies in the facet.  Everything is computed
from these incidences.  The names follow the text (Part II): section, piece, formal gluing, vertex
condition, edge condition, removal move, light element.
"""
import itertools
import os
import random

PC = int.bit_count


def bits(x):
    out = []
    while x:
        low = x & -x
        out.append(low.bit_length() - 1)
        x ^= low
    return out


def mask(vs):
    m = 0
    for v in vs:
        m |= 1 << v
    return m


def make(facets):
    """Polytope from vertex lists (or masks); the vertices that occur are relabelled 0, 1, ... in order."""
    fs = [f if isinstance(f, int) else mask(f) for f in facets]
    used = 0
    for f in fs:
        used |= f
    pos = {v: i for i, v in enumerate(bits(used))}
    return len(pos), tuple(sorted(mask(pos[v] for v in bits(f)) for f in fs))


def polar(P):
    n, F = P
    return len(F), tuple(mask(j for j, f in enumerate(F) if f >> v & 1) for v in range(n))


def f03(P):
    return sum(PC(f) for f in P[1])


def g2(P):
    """toric g_2 of a 4-polytope"""
    return f03(P) - 3 * (P[0] + len(P[1])) + 10


def level(P):
    return P[0] + len(P[1]) - 10


def is_simplex(P):
    return P[0] == 5 and len(P[1]) == 5


def degree(P, v):
    return sum(f >> v & 1 for f in P[1])


# ------------------------------------------------------------------ faces of a 4-polytope
def common(P):
    """dictionary {(u, v): list of the facets that contain u and v}, u < v"""
    d = {}
    for f in P[1]:
        for e in itertools.combinations(bits(f), 2):
            d.setdefault(e, []).append(f)
    return d


def graph(P):
    """adjacency masks: two vertices are adjacent iff they lie in at least three common facets"""
    adj = [0] * P[0]
    for (u, v), fs in common(P).items():
        if len(fs) >= 3:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def related(P):
    """masks: two different vertices are related iff they lie in at least two common facets"""
    rel = [0] * P[0]
    for (u, v), fs in common(P).items():
        if len(fs) >= 2:
            rel[u] |= 1 << v
            rel[v] |= 1 << u
    return rel


def two_faces(P):
    """{2-face: (facet, facet)}; two facets share a 2-face iff they have at least three common vertices"""
    return {a & b: (a, b) for a, b in itertools.combinations(P[1], 2) if PC(a & b) >= 3}


def cycle(adj, R):
    """the vertices of the 2-face R in cyclic order"""
    vs = bits(R)
    c = [vs[0]]
    prev = -1
    while True:
        nxt = [w for w in bits(adj[c[-1]] & R) if w != prev]
        prev = c[-1]
        if len(c) == len(vs):
            assert c[0] in nxt or len(vs) == 2
            return c
        c.append(nxt[0])


# ------------------------------------------------------------------ sections, cuts, gluings
def triples(S):
    """the four triangles of a four-element mask"""
    return [S ^ (1 << v) for v in bits(S)]


def sections(P):
    """all sets of four vertices of which every three lie in a common facet and the four in none"""
    tri = set()
    for f in P[1]:
        tri.update(itertools.combinations(bits(f), 3))
    third = {}
    for a, b, c in tri:
        third.setdefault((a, b), set()).add(c)
    out = []
    for (a, b), cs in third.items():
        for c, d in itertools.combinations(sorted(cs), 2):
            if (a, c, d) in tri and (b, c, d) in tri:
                S = mask((a, b, c, d))
                if not any(f & S == S for f in P[1]):
                    out.append(S)
    return sorted(out)


def M_of(P, S):
    """the triangles of the section S that are not 2-faces: those in only one facet"""
    return frozenset(t for t in triples(S) if sum(f & t == t for f in P[1]) == 1)


def sides(P, S, adj=None):
    """the vertex sets of the components of the graph without S"""
    adj = adj or graph(P)
    left = (1 << P[0]) - 1 & ~S
    out = []
    while left:
        comp = new = left & -left
        while new:
            grow = 0
            for v in bits(new):
                grow |= adj[v]
            new = grow & left & ~comp
            comp |= new
        out.append(comp)
        left &= ~comp
    return out


def piece(P, S, side):
    """facet masks (in the labels of P) of the piece at S on the given side"""
    return [S] + [f & (side | S) for f in P[1] if f & side]


def cut(P, S):
    """the two pieces, as facet lists in the labels of P"""
    s = sides(P, S)
    assert len(s) == 2
    return [piece(P, S, x) for x in s]


def glue(Q1, T1, Q2, T2, beta, M):
    """formal gluing; beta: dictionary vertices of T1 -> vertices of T2; M: set of triangles (masks) of T1.
    The vertices of Q1 keep their labels."""
    n = Q1[0]
    name = {w: v for v, w in beta.items()}
    for w in range(Q2[0]):
        if w not in name:
            name[w] = n
            n += 1
    F1 = [f for f in Q1[1] if f != T1]
    F2 = [mask(name[w] for w in bits(f)) for f in Q2[1] if f != T2]
    for t in M:
        (a,), (b,) = [f for f in F1 if f & T1 == t], [f for f in F2 if f & T1 == t]
        F1.remove(a)
        F2.remove(b)
        F1.append(a | b)
    return n, tuple(sorted(F1 + F2))


def vertex_condition(Q1, T1, Q2, T2, beta, M):
    return not any(sum(t >> p & 1 for t in M) == 3 and degree(Q1, p) == 4 and degree(Q2, beta[p]) == 4
                   for p in bits(T1))


def edge_condition(Q1, T1, Q2, T2, beta, M):
    for p, q in itertools.combinations(bits(T1), 2):
        e, e2 = 1 << p | 1 << q, 1 << beta[p] | 1 << beta[q]
        if (sum(t & e == e for t in M) == 2 and sum(f & e == e for f in Q1[1]) == 3
                and sum(f & e2 == e2 for f in Q2[1]) == 3):
            return False
    return True


# ------------------------------------------------------------------ light elements and removal moves
def simple_vertices(P):
    return [v for v in range(P[0]) if degree(P, v) == 4]


def tetrahedra(P):
    return [f for f in P[1] if PC(f) == 4]


def light(P):
    """light elements: ("v", vertex) and ("f", facet)"""
    return [("v", v) for v in simple_vertices(P)] + [("f", f) for f in tetrahedra(P)]


def far(P, X, Y, adj):
    (a, x), (b, y) = X, Y
    if X == Y:
        return False
    if a == b == "v":
        return not adj[x] >> y & 1
    if a == b == "f":
        return PC(x & y) < 3
    v, f = (x, y) if a == "v" else (y, x)
    return not f >> v & 1


def remove_vertex(P, v):
    """facet masks after the removal of the simple vertex v (labels of P are kept), and the number q"""
    at = [f for f in P[1] if f >> v & 1]
    assert len(at) == 4
    T = 0
    for i in range(4):
        e = at[i - 1] & at[i - 2] & at[i - 3]
        assert PC(e) == 2
        T |= e
    T ^= 1 << v
    rest = [f for f in P[1] if not f >> v & 1] + [f ^ (1 << v) for f in at if PC(f) > 4] + [T]
    return rest, sum(PC(f) == 4 for f in at)


def removal_moves(P):
    """all removal moves: (kind, place, result, q); a move of type II is a move of type I of the polar"""
    if is_simplex(P):
        return []
    out = []
    for v in simple_vertices(P):
        r, q = remove_vertex(P, v)
        out.append(("I", v, make(r), q))
    D = polar(P)
    for j, f in enumerate(P[1]):
        if PC(f) == 4:
            r, q = remove_vertex(D, j)
            out.append(("II", f, polar(make(r)), q))
    return out


# ------------------------------------------------------------------ 3-polytopes (n, faces)
def graph3(K):
    adj = [0] * K[0]
    for a, b in itertools.combinations(K[1], 2):
        if PC(a & b) == 2:
            u, v = bits(a & b)
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def triangular_sections(K):
    pair = set()
    for f in K[1]:
        pair.update(itertools.combinations(bits(f), 2))
    out = []
    for a, b, c in itertools.combinations(range(K[0]), 3):
        if (a, b) in pair and (a, c) in pair and (b, c) in pair:
            t = mask((a, b, c))
            if not any(f & t == t for f in K[1]):
                out.append(t)
    return out


def steps(K, tau=None):
    """steps on a 3-polytope: (result, q, image of tau); with tau only the tau-far steps.
    The result has the vertices of K relabelled."""
    out = []
    if K[0] == 4:
        return out
    adj = graph3(K)
    for v in range(K[0]):
        if PC(adj[v]) == 3 and not (tau and tau >> v & 1):
            at = [f for f in K[1] if f >> v & 1]
            r = [f for f in K[1] if not f >> v & 1] + [f ^ 1 << v for f in at if PC(f) > 3] + [adj[v]]
            low = (1 << v) - 1
            sh = lambda f: f & low | (f >> v + 1) << v
            out.append(((K[0] - 1, tuple(sorted(map(sh, r)))), sum(PC(f) == 3 for f in at),
                        sh(tau) if tau else None))
    for f in K[1]:
        if PC(f) == 3 and f != tau and not (tau and PC(f & tau) == 2):
            # polar move: the triangle f becomes a vertex on the three adjacent faces
            gone = [v for v in bits(f) if PC(adj[v]) == 3]
            new = K[0]
            r = [g | 1 << new if PC(g & f) == 2 else g for g in K[1] if g != f]
            kill = mask(gone)
            keep = [v for v in range(K[0] + 1) if not kill >> v & 1]
            pos = {v: i for i, v in enumerate(keep)}
            sh = lambda g: mask(pos[v] for v in bits(g & ~kill))
            out.append(((len(keep), tuple(sorted(map(sh, r)))), len(gone), sh(tau) if tau else None))
    return out


def pyramid(K):
    """pyramid over a polytope; the apex is the last vertex"""
    a = 1 << K[0]
    return K[0] + 1, tuple(sorted([a - 1] + [f | a for f in K[1]]))


def split_face(K, f, u, w):
    """add the diagonal u w of the face f"""
    c = cycle(graph3(K), f)
    i, j = sorted((c.index(u), c.index(w)))
    a, b = mask(c[i:j + 1]), mask(c[j:] + c[:i + 1])
    return K[0], tuple(sorted([g for g in K[1] if g != f] + [a, b]))


def three_polytopes(nmax):
    """all combinatorial 3-polytopes with at most nmax vertices, by Tutte's theorem: from the pyramids over
    polygons by adding diagonals of faces and, in the polar, splitting vertices.  {number of vertices: [polytopes]}"""
    seen = {}
    todo = [pyramid((k, tuple(1 << i | 1 << (i + 1) % k for i in range(k)))) for k in range(3, nmax)]
    while todo:
        K = todo.pop()
        c = canon(K)
        if c in seen:
            continue
        seen[c] = K
        for X, dual in ((K, False), (polar(K), True)):
            if dual and K[0] == nmax:
                continue
            adj = graph3(X)
            for f in X[1]:
                for u, w in itertools.combinations(bits(f), 2):
                    if not adj[u] >> w & 1:
                        Y = split_face(X, f, u, w)
                        todo.append(polar(Y) if dual else Y)
    out = {n: [] for n in range(4, nmax + 1)}
    for K in seen.values():
        out[K[0]].append(K)
    return out


# ------------------------------------------------------------------ canonical form
def canon(P):
    """canonical form of the incidence structure: colour refinement and individualization, minimum over all leaves"""
    n, F = P
    N = n + len(F)
    adj = [[n + j for j, f in enumerate(F) if f >> v & 1] for v in range(n)] + [bits(f) for f in F]
    best = [None]

    def refine(col):
        k = len(set(col))
        while True:
            sig = [(col[i], tuple(sorted([col[j] for j in adj[i]]))) for i in range(N)]
            rk = {s: i for i, s in enumerate(sorted(set(sig)))}
            col = [rk[s] for s in sig]
            if len(rk) == k:
                return col
            k = len(rk)

    def search(col):
        col = refine(col)
        cells = {}
        for i, c in enumerate(col):
            cells.setdefault(c, []).append(i)
        big = [(len(x), c) for c, x in cells.items() if len(x) > 1]
        if not big:
            form = tuple(sorted(mask(col[v] for v in adj[n + j]) for j in range(len(F))))
            if best[0] is None or form < best[0]:
                best[0] = form
            return
        cell = cells[min(big)[1]]
        for u in cell:
            search([2 * c + (i != u and c == col[u]) for i, c in enumerate(col)])

    search([(i >= n) * 1000 + len(adj[i]) for i in range(N)])
    return n, len(F), best[0]


# ------------------------------------------------------------------ building blocks
SIMPLEX = make(itertools.combinations(range(5), 4))
_pairs = list(itertools.combinations(range(5), 2))
HYP = make([[k for k, e in enumerate(_pairs) if i in e] for i in range(5)]
           + [[k for k, e in enumerate(_pairs) if i not in e] for i in range(5)])
_HYP = canon(HYP)


def is_hyp(P):
    return (P[0] == len(P[1]) == 10 and all(degree(P, v) == 5 for v in range(10))
            and sorted(map(PC, P[1])) == [4] * 5 + [6] * 5 and canon(P) == _HYP)


def apexes(P):
    """vertices v such that one facet contains all vertices but v"""
    full = (1 << P[0]) - 1
    return [bits(full ^ f)[0] for f in P[1] if PC(f) == P[0] - 1]


def block_kind(P):
    """name of a polytope without section: simplex, pyramid, hypersimplex or None"""
    if is_simplex(P):
        return "simplex"
    if apexes(P):
        return "pyramid"
    return "hypersimplex" if is_hyp(P) else None


def bipyramid3(k):
    return make([[i, (i + 1) % k, a] for i in range(k) for a in (k, k + 1)])


def antiprism3(k):
    return make([range(k), range(k, 2 * k)] + [[i, (i + 1) % k, k + i] for i in range(k)]
                + [[k + i, k + (i + 1) % k, (i + 1) % k] for i in range(k)])


def random_blocks():
    """building blocks for random gluings; the simplex is repeated"""
    all3 = three_polytopes(7)
    small = [K for n in range(5, 8) for K in all3[n] if any(PC(f) == 3 for f in K[1])]
    return ([SIMPLEX] * 25 + [pyramid(K) for K in small]
            + [pyramid(bipyramid3(k)) for k in (4, 5, 6)] * 3 + [pyramid(antiprism3(4))] * 3 + [HYP] * 10)


def random_gluing(rng, blocks, steps_, nmax=40, mbias=None, turn=0.15):
    """random elementary polytope: glue random blocks one after the other, sometimes pass to the polar"""
    P = rng.choice(blocks)
    for _ in range(steps_):
        if rng.random() < turn:
            P = polar(P)
        T1s = tetrahedra(P)
        if not T1s:
            P = polar(P)
            T1s = tetrahedra(P)
        if not T1s:
            return P
        Q = rng.choice(blocks)
        if P[0] + Q[0] > nmax:
            break
        for _try in range(50):
            data = random_data(rng, P, Q, mbias)
            if vertex_condition(*data):
                P = glue(*data)
                break
    return P


def random_data(rng, P, Q, mbias=None):
    T1, T2 = rng.choice(tetrahedra(P)), rng.choice(tetrahedra(Q))
    w = bits(T2)
    rng.shuffle(w)
    m = rng.choice(mbias or (0, 1, 2, 3, 4))
    return P, T1, Q, T2, dict(zip(bits(T1), w)), set(rng.sample(triples(T1), m))


# ------------------------------------------------------------------ the census
CENSUS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "census.txt")


def census():
    """{name: polytope}: the elementary 4-polytopes with at most nine vertices, written by census.py"""
    if not os.path.exists(CENSUS):
        raise SystemExit("data/census.txt is missing: run census.py first")
    out = {}
    for line in open(CENSUS):
        name, fs = line.split()
        out[name] = make([[int(c) for c in f] for f in fs.split(",")])
    return out
