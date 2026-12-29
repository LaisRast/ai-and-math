"""Tests of statements of Part II on all elementary 4-polytopes with at most nine vertices and their polars.

  python3 check_census.py [i k]      only every k-th type, beginning with the i-th (0 <= i < k)

The counters that are printed are sums over the types, so the runs for i = 0, ..., k-1 can be added.
Every violation of a statement stops the program.  Needs data/census.txt (census.py).

What is tested, for P = census type or polar of one:
  related      three pairwise related vertices lie in a facet; the sections are the sets of four pairwise
               related vertices in no facet; rigid cores for U = a vertex and U = the ends of an edge
  sections     two sides, pieces with g_2 = 0, level formula, number q = 4 - m at a simplex piece; pieces
               computed from the facets have exactly the sections of P that do not cross; crossing sections
  light        at least four light elements, at least two far from each of them; the identities (3), (4)
  blocks       cutting along random sections until there is none gives only simplices, pyramids, hypersimplices
  moves        reduction to the simplex by removal moves
  peeling      flag-peelability
About four minutes for all types; the numbers are quoted in the text.
"""
import itertools
import random
import sys
from collections import Counter

from polytopes import (PC, apexes, bits, block_kind, canon, census, cut, degree, far, g2, graph, is_simplex, level,
                       light, make, mask, M_of, polar, related, removal_moves, sections, sides, tetrahedra, triples)

count, lists = Counter(), {}


def note(key, name):
    lists.setdefault(key, []).append(name)


def test_related(P, secs, adj):
    n, F = P
    rel = related(P)
    S = set(secs)
    cliques4 = 0
    for a in range(n):
        for b in bits(rel[a] >> a + 1 << a + 1):
            ab = rel[a] & rel[b]
            for c in bits(ab >> b + 1 << b + 1):
                t = 1 << a | 1 << b | 1 << c
                assert any(f & t == t for f in F)
                count["triples of pairwise related vertices"] += 1
                for d in bits((ab & rel[c]) >> c + 1 << c + 1):
                    q = t | 1 << d
                    assert any(f & q == q for f in F) != (q in S)
                    cliques4 += q in S
                    count["quadruples of pairwise related vertices"] += 1
    assert cliques4 == len(S)
    edges = [(u, v) for u in range(n) for v in bits(adj[u]) if u < v]
    for U in [(u,) for u in range(n)] + edges:
        W = mask(U)
        for u in U:
            W |= rel[u]
        um = mask(U)
        near = [f for f in F if f & um]
        for x in bits(W):
            for y in bits(rel[x] & W):
                if x < y:
                    assert any(f >> x & f >> y & 1 for f in near)
                    count["related pairs in W_U"] += 1


def test_sections(P, secs, adj, tag):
    pieces = {}
    for S in secs:
        s = sides(P, S, adj)
        assert len(s) == 2
        m = len(M_of(P, S))
        Q = [make(q) for q in cut(P, S)]
        assert all(g2(q) == 0 for q in Q) and level(P) == level(Q[0]) + level(Q[1]) + 4 - m
        kind = "simplex" if any(map(is_simplex, Q)) else "proper"
        for side, q in zip(s, Q):
            if PC(side) == 1:
                v = bits(side)[0]
                assert adj[v] == S and sum(PC(f) == 4 for f in P[1] if f >> v & 1) == 4 - m
        count[tag, "m", m, kind] += 1
        pieces[S] = (s, m, kind)
    # crossing sections, and the sections of the pieces
    cross = set()
    for S in secs:
        for R in secs:
            if R != S and all(R & x for x in pieces[S][0]):
                cross.add((S, R))
                for x in bits(R & pieces[S][0][0]):
                    for y in bits(R & pieces[S][0][1]):
                        assert not adj[x] >> y & 1
    for S, R in cross:
        assert (R, S) in cross and pieces[S][1] >= 2
        count["crossing pairs of sections"] += S < R
    if len(secs) <= 40:
        for S in secs:
            have = []
            for q in cut(P, S):
                have += sections_of_masks(q)
            assert sorted(have) == [R for R in secs if R != S and (S, R) not in cross]
            count["cuts with the sections of the pieces compared"] += 1
    return pieces


def sections_of_masks(facets):
    used = 0
    for f in facets:
        used |= f
    vs = bits(used)
    return [mask(vs[i] for i in bits(s)) for s in sections(make(facets))]


def test_light(P, adj, name):
    L = light(P)
    assert len(L) >= 4
    least = min(sum(far(P, X, Y, adj) for Y in L) for X in L)
    assert least >= 2
    count["polytopes with", len(L) if len(L) < 5 else "five or more", "light elements"] += 1
    if len(L) == 4:
        note("four light elements", (name, sum(X[0] == "v" for X in L)))
    if tetrahedra(P) and min(sum(far(P, X, Y, adj) for Y in L) for X in L if X[0] == "f") == 2:
        note("defect 2 at a tetrahedral facet", name)
    n4 = sum(degree(P, v) - 4 for v in range(P[0])) + sum(PC(f) - 4 for f in P[1])
    assert n4 == 2 * level(P)


def test_blocks(P, rng, name):
    todo = [P]
    while todo:
        Q = todo.pop()
        secs = sections(Q)
        if secs:
            todo += [make(q) for q in cut(Q, rng.choice(secs))]
            count["cuts of the decomposition"] += 1
        else:
            kind = block_kind(Q)
            assert kind
            count["final pieces", kind] += 1
            if kind == "hypersimplex":
                note("hypersimplex as a piece", name)


def flips_needed(P, seen=None):
    """smallest number of flips before a removal move with q >= 1, and the result of this move"""
    front, seen, k = [P], {canon(P)}, 0
    while True:
        new = []
        for Q in front:
            mv = removal_moves(Q)
            for m in mv:
                if m[3]:
                    return k, m[2]
            new += [m[2] for m in mv]
        front = []
        for Q in new:
            c = canon(Q)
            if c not in seen:
                seen.add(c)
                front.append(Q)
        assert front, "flip class without a move with q >= 1"
        k += 1


def test_moves(P, name, tag):
    if all(m[3] == 0 for m in removal_moves(P)):
        note(tag + ": only flips", name)
    while not is_simplex(P):
        k, P = flips_needed(P)
        count["reducing moves after", k, "flips"] += 1


def peelable(P):
    """A set of at least five elements is never flag-independent, and subsets of flag-independent sets are
    flag-independent; so it is enough to delete nodes greedily."""
    n, F = P
    D = polar(P)[1]
    for_v = {v: D[v] for v in range(n)}
    left = {("v", v) for v in range(n)} | {("f", j) for j in range(len(F))}
    V, G = (1 << n) - 1, (1 << len(F)) - 1

    def independent(N, sets):
        """N: at most four nodes; sets: the other nodes; one of the four is not in the closure of the others"""
        if PC(N) <= 3:
            return True
        if PC(N) > 4:
            return False
        return any(any(s & (N ^ 1 << x) == N ^ 1 << x and not s >> x & 1 for s in sets) for x in bits(N))

    progress = True
    while left and progress:
        progress = False
        for kind, i in list(left):
            if kind == "v" and independent(for_v[i] & G, D):
                V &= ~(1 << i)
            elif kind == "f" and independent(F[i] & V, F):
                G &= ~(1 << i)
            else:
                continue
            left.discard((kind, i))
            progress = True
    return not left


def main(i, k):
    rng = random.Random(i)
    for name, P0 in list(census().items())[i::k]:
        if is_simplex(P0):
            continue
        has, kinds = [], []
        for tag, P in (("P", P0), ("P*", polar(P0))):
            adj = graph(P)
            secs = sections(P)
            test_related(P, secs, adj)
            pieces = test_sections(P, secs, adj, tag)
            has.append(bool(secs))
            kinds += [(m, kind) for _, m, kind in pieces.values()]
            if not secs:
                note("no section in " + tag, name)
                assert apexes(P)
            test_light(P, adj, name + "*" * (tag == "P*"))
            test_blocks(P, rng, name + "*" * (tag == "P*"))
            assert peelable(P)
            count["polytopes tested"] += 1
        assert any(has)
        if all(x == (4, "simplex") for x in kinds):
            note("only sections of flip kind", name)
            assert apexes(P0)
        if all(x[1] == "simplex" for x in kinds):
            count["types without proper section in P and P*"] += 1
        test_moves(P0, name, "P")
    for key in sorted(count, key=str):
        print(key, count[key])
    for key in sorted(lists):
        print(key, ":", lists[key])


if __name__ == "__main__":
    a = [int(x) for x in sys.argv[1:]] or [0, 1]
    main(*a)
