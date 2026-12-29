"""Tests of statements of Part II on random gluings of simplices, pyramids and hypersimplices.

  python3 check_gluings.py TEST [seed number]      TEST = blocks, light, moves, transfer, edges, bend, marked, all

  blocks     cut along random sections until there is none: simplices, pyramids, hypersimplices; the types with
             only sections of flip kind, in P and P*, are pyramids or the hypersimplex or its polar
  light      at least four light elements, at least two far from each; flag-peelability
  moves      reduction to the simplex by removal moves
  transfer   the lemma on removal moves away from a section: the section survives, and the pieces are as stated;
             instances of its part (2) without the hypothesis in which the section is lost
  edges      gluings of 2-simplicial polytopes: 2-simplicial if and only if the edge condition holds; the edge
             condition implies the vertex condition
  bend       bend until no facet has a triangular section: g_2 = 0; all 2-faces are triangles; the number of bars
             in the star of a vertex; the inequality of the count for two stars, at all edges
  marked     the lemma on marked triangles for bipyramids, antiprisms, cuboctahedron, icosahedron; seed and number
             are not used
"""
import itertools
import random
import sys
from collections import Counter

from check_census import flips_needed, peelable
from polytopes import (PC, antiprism3, apexes, bipyramid3, bits, block_kind, common, cut, cycle,
                       edge_condition, far, g2, glue, graph, graph3, is_hyp, is_simplex, level, light, M_of, make,
                       mask, polar, random_blocks, random_data, random_gluing, remove_vertex, sections, sides, tetrahedra,
                       triangular_sections, two_faces, vertex_condition)

count = Counter()


def sample(rng, blocks, number, lo=2, hi=9, nmax=26):
    for _ in range(number):
        P = random_gluing(rng, blocks, rng.randint(lo, hi), nmax)
        assert g2(P) == 0
        yield polar(P) if rng.random() < 0.3 else P


def test_blocks(rng, blocks, number):
    for P in sample(rng, blocks, number):
        todo = [P]
        while todo:
            Q = todo.pop()
            secs = sections(Q)
            if secs:
                todo += [make(q) for q in cut(Q, rng.choice(secs))]
                count["cuts"] += 1
            else:
                kind = block_kind(Q)
                assert kind
                count["final pieces: " + kind] += 1
    for P in [p for p in sample(rng, blocks, number, 0, 2) if not is_simplex(p)]:
        D = polar(P)
        if all(len(M_of(X, S)) == 4 and any(PC(s) == 1 for s in sides(X, S)) for X in (P, D) for S in sections(X)):
            assert apexes(P) or is_hyp(P) or is_hyp(D)
            count["only sections of flip kind: " + ("pyramid" if apexes(P) else "hypersimplex or polar")] += 1


def test_light(rng, blocks, number):
    for P in sample(rng, blocks, number):
        if is_simplex(P):
            continue
        adj = graph(P)
        L = light(P)
        assert len(L) >= 4 and all(sum(far(P, X, Y, adj) for Y in L) >= 2 for X in L)
        assert peelable(P)
        count["polytopes"] += 1
        count["polytopes with four light elements"] += len(L) == 4
        count["largest level"] = max(count["largest level"], level(P))


def test_moves(rng, blocks, number):
    for P in sample(rng, blocks, number, 2, 6, 18):
        start = level(P)
        while not is_simplex(P):
            k, P = flips_needed(P)
            count["reducing moves after %d flips" % k] += 1
        count["polytopes reduced to the simplex"] += 1
        count["largest level"] = max(count["largest level"], start)


def move_at_vertex(F, v):
    n = max(f.bit_length() for f in F)
    return tuple(sorted(remove_vertex((n, F), v)[0]))


def move_at_facet(F, T):
    """move of type II in the given labels: the new vertex gets the label 60"""
    at = [f for f in F if PC(f & T) == 3]
    assert len(at) == 4
    gone = mask(v for v in bits(T) if sum(f >> v & 1 for f in F) == 4)
    return tuple(sorted((f | 1 << 60 if f in at else f) & ~gone for f in F if f != T))


def side_facets(F, S, side):
    return tuple(sorted([S] + [f & (side | S) for f in F if f & side]))


def test_transfer(rng, blocks, number):
    for P in sample(rng, blocks, number, 2, 6, 20):
        F = P[1]
        adj = graph(P)
        for S in rng.sample(sections(P), min(6, len(sections(P)))):
            for side in sides(P, S, adj):
                other = (1 << P[0]) - 1 & ~(side | S)
                Q1, Q2 = side_facets(F, S, side), side_facets(F, S, other)
                if PC(side) == 1:
                    continue
                simple1 = [v for v in bits(side) if sum(f >> v & 1 for f in Q1) == 4]
                for v in simple1:
                    F2 = move_at_vertex(F, v)
                    assert side_facets(F2, S, side & ~(1 << v)) == move_at_vertex(Q1, v)
                    assert side_facets(F2, S, other) == Q2 and not any(f & S == S for f in F2)
                    count["part (1)"] += 1
                for T in Q1:
                    if T == S or PC(T) != 4 or PC(T & S) == 3:
                        continue
                    assert T in F
                    ok = not any(sum(f >> v & 1 for f in F) == 4 for v in bits(T & S))
                    F2 = move_at_facet(F, T)
                    if ok:
                        new = (side | 1 << 60)
                        assert side_facets(F2, S, new) == move_at_facet(Q1, T) and side_facets(F2, S, other) == Q2
                        assert not any(f & S == S for f in F2)
                        count["part (2)"] += 1
                    else:
                        count["part (2) without the hypothesis, a vertex of the section is deleted"] += 1


def two_simplicial(P):
    return all(PC(r) == 3 for r in two_faces(P))


def test_edges(rng, blocks, number):
    simplicial = [P for P in blocks if two_simplicial(P)]
    pool = simplicial[:]
    for _ in range(number):
        P, Q = rng.choice(pool), rng.choice(simplicial)
        if P[0] > 16 or not tetrahedra(P) or not tetrahedra(Q):
            continue
        data = random_data(rng, P, Q)
        v, e = vertex_condition(*data), edge_condition(*data)
        assert v or not e
        if not v:
            count["vertex condition fails, edge condition too"] += 1
            continue
        R = glue(*data)
        assert two_simplicial(R) == e
        count["edge condition holds, 2-simplicial" if e else "edge condition fails, not 2-simplicial"] += 1
        if e:
            pool.append(R)


def facet_polytope(P, F, faces):
    """the facet F as a 3-polytope, with the list of its vertices"""
    vs = bits(F)
    pos = {v: i for i, v in enumerate(vs)}
    return (len(vs), tuple(sorted(mask(pos[v] for v in bits(r)) for r in faces if r & F == r))), vs


def bend_once(P, rng):
    faces = list(two_faces(P))
    facets = list(P[1])
    rng.shuffle(facets)
    for F in facets:
        K, vs = facet_polytope(P, F, faces)
        T = triangular_sections(K)
        if T:
            t = rng.choice(T)
            adj = graph3(K)
            comp = new = 1 << next(v for v in range(K[0]) if not t >> v & 1)
            while new:
                grow = 0
                for v in bits(new):
                    grow |= adj[v]
                new = grow & ~t & ~comp
                comp |= new
            back = lambda m: mask(vs[i] for i in bits(m))
            A, B = back(comp | t), back((1 << K[0]) - 1 & ~comp)
            assert A | B == F and PC(A & B) == 3 and PC(B) > 3
            return P[0], tuple(sorted([f for f in P[1] if f != F] + [A, B]))
    return None


def bars(P):
    """a framework of Kalai: the edges and the diagonals at one vertex of every 2-face and, as all facets
    are triangulated on their boundary, nothing else"""
    adj = graph(P)
    B = {1 << u | 1 << v for u in range(P[0]) for v in bits(adj[u]) if u < v}
    for r in two_faces(P):
        c = cycle(adj, r)
        B |= {1 << c[0] | 1 << w for w in c[2:-1]}
    return B


def star_counts(P):
    n, F = P
    B = bars(P)
    assert len(B) == 4 * n - 10
    con = common(P)
    pair = lambda u, v: len(con.get((min(u, v), max(u, v)), ()))
    V, star = [], []
    for u in range(n):
        at = [f for f in F if f >> u & 1]
        Vu = 0
        for f in at:
            Vu |= f
        S = {b for b in B if any(f & b == b for f in at)}
        remote = sum(pair(u, p) == 1 for p in bits(Vu) if p != u)
        assert len(S) == 4 * PC(Vu) - 10 - remote
        count["vertices: bars in the star"] += 1
        V.append(Vu)
        star.append(S)
    for (u, v), fs in con.items():
        if len(fs) < 3:
            continue
        Vuv = 0
        for f in fs:
            Vuv |= f
        extra = [b for b in star[u] & star[v] if not any(f & b == b for f in fs)]
        Y = V[u] & V[v] & ~Vuv
        Y0 = mask(y for y in bits(Y) if pair(u, y) == 1 == pair(v, y))
        bound = len(fs) - 3 + 2 * PC(Y0) + 3 * PC(Y & ~Y0)
        assert len(extra) >= bound
        count["edges: count for two stars"] += 1
        count["edges: count for two stars, equality"] += len(extra) == bound
        count["edges with Y not empty"] += Y != 0
        if Y == Y0:
            good = [b for b in extra if not b & Y]
            assert len(extra) - len(good) <= 2 * PC(Y)
            for b in good:
                S = b | 1 << u | 1 << v
                assert all(any(f & t == t for f in F) for t in (S ^ 1 << x for x in bits(S)))
                assert not any(f & S == S for f in F)
                count["extra bars that give a section"] += 1


def test_bend(rng, blocks, number):
    for P in sample(rng, blocks, number, 1, 6, 20):
        before = set(sections(P))
        while True:
            Q = bend_once(P, rng)
            if Q is None:
                break
            P = Q
            now = set(sections(P))
            assert g2(P) == 0 and now <= before
            before = now
            count["bendings"] += 1
        assert two_simplicial(P)
        count["polytopes bent completely"] += 1
        star_counts(P)


def test_marked():
    cubo = make([[i for i, p in enumerate(PTS) if f(p)] for f in CUBO])
    ico = icosahedron()
    assert (cubo[0], len(cubo[1]), ico[0], len(ico[1])) == (12, 14, 12, 20)
    for K in [bipyramid3(k) for k in range(4, 10)] + [antiprism3(k) for k in range(4, 9)] + [cubo, ico]:
        assert not triangular_sections(K)
        adj = graph3(K)
        tri = [f for f in K[1] if PC(f) == 3]
        edges = lambda t: [t ^ 1 << v for v in bits(t)]
        for j in range(1, 5):
            for H in itertools.combinations(tri, j):
                hedges = [e for t in H for e in edges(t)]
                rest = [t for t in tri if t not in H]
                kappa = sum(all(e in hedges for e in edges(t)) for t in rest)
                nfar = sum(not any(e in hedges for e in edges(t)) for t in rest)
                n4 = 0
                for v in range(K[0]):
                    at = [t for t in H if t >> v & 1]
                    n4 += PC(adj[v]) == 4 and (len(at) == 1 or len(at) == 2 and PC(at[0] & at[1]) == 2)
                assert nfar + n4 >= 8 - j - kappa and kappa <= j and (j > 2 or kappa == 0)
                if kappa == j == 4:
                    assert K[0] == 6
                count["sets of marked triangles"] += 1
                count["sets of marked triangles, equality"] += nfar + n4 == 8 - j - kappa


PTS = [p for p in itertools.product((-1, 0, 1), repeat=3) if sorted(map(abs, p)) == [0, 1, 1]]
CUBO = ([lambda p, i=i, s=s: p[i] == s for i in range(3) for s in (-1, 1)]
        + [lambda p, s=s: sum(a * b for a, b in zip(s, p)) == 2 for s in itertools.product((-1, 1), repeat=3)])


def icosahedron():
    """two apexes 10, 11 and the pentagonal antiprism without its two pentagons"""
    n, F = antiprism3(5)
    top, bottom = mask(range(5)), mask(range(5, 10))
    out = [f for f in F if f not in (top, bottom)]
    for i in range(5):
        out += [mask((i, (i + 1) % 5, 10)), mask((5 + i, 5 + (i + 1) % 5, 11))]
    return 12, tuple(sorted(out))


TESTS = {"blocks": (test_blocks, 1000), "light": (test_light, 3000), "moves": (test_moves, 150),
         "transfer": (test_transfer, 300), "edges": (test_edges, 5000), "bend": (test_bend, 500)}


def main(a):
    if not a or a[0] not in list(TESTS) + ["marked", "all"]:
        print(__doc__)
        return
    for name in list(TESTS) + ["marked"] if a[0] == "all" else [a[0]]:
        count.clear()
        if name == "marked":
            test_marked()
        else:
            f, number = TESTS[name]
            seed = int(a[1]) if len(a) > 1 else 1
            f(random.Random(seed), random_blocks(), int(a[2]) if len(a) > 2 else number)
        print(name)
        for k in sorted(count):
            print("  ", k, count[k])


if __name__ == "__main__":
    main(sys.argv[1:])
