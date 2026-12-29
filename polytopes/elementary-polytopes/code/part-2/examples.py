"""Checks of the examples of Part II, and counts over the census.  Needs data/census.txt (census.py).

  python3 examples.py        about half a minute
"""
import itertools
from fractions import Fraction as Q

from check_gluings import move_at_facet, side_facets, two_simplicial
from glue_coordinates import hull
from polytopes import (HYP, PC, SIMPLEX, apexes, antiprism3, bipyramid3, bits, canon, census, cut, g2, glue,
                       is_simplex, level, light, M_of, make, mask, polar, pyramid, sections, sides,
                       simple_vertices, tetrahedra)


def word(s):
    return mask(map(int, s))


def hypersimplex():
    D = polar(HYP)
    assert g2(HYP) == g2(D) == 0 and not sections(HYP) and len(sections(D)) == 5
    for S in sections(D):
        assert len(M_of(D, S)) == 4 and sorted(PC(s) for s in sides(D, S)) == [1, 5]
    print("hypersimplex: no section; its polar has five, all of flip kind")


def not_transferable():
    names = "yvuxdbza"
    pts = [(0, 0, 1), (1, 0, 1), (0, 1, 0), (1, 1, 0), (0, -1, 0), (1, -1, 0), (Q(1, 2), 0, -1)]
    F = hull([p + (0,) for p in pts] + [(0, 0, 0, 1)])
    P = 8, tuple(sorted(F))
    name = next(k for k, X in census().items() if canon(X) == canon(P))
    m = lambda s: mask(names.index(c) for c in s)
    S, T = m("xyab"), m("yuda")
    assert S in sections(P) and T in P[1]
    side = m("udz")
    assert sorted(sides(P, S)) == sorted([side, m("v")])
    Q1 = side_facets(P[1], S, side)
    octahedron = bipyramid3(4)
    assert canon(make(Q1)) == canon(pyramid(octahedron)) and T in Q1
    y = names.index("y")
    assert y in simple_vertices(P) and sum(f >> y & 1 for f in Q1) == 5
    assert all(not f >> y & 1 for f in move_at_facet(P[1], T)) and any(f >> y & 1 for f in move_at_facet(Q1, T))
    print("the lemma on moves away from a section, part (2), needs its hypothesis: example of type", name)


def pieces_not_prime():
    """no section with m = 0, but a piece with a section with m = 0"""
    prime = lambda X: all(M_of(X, S) for S in sections(X))
    P = make(map(word, "01246 01356 0125 0234 0235 0346 1234 1235 1346".split()))
    assert g2(P) == 0 and prime(P) and not all(prime(make(q)) for S in sections(P) for q in cut(P, S))
    found = [(k, X[0], len(X[1]), "2-simplicial" if two_simplicial(X) else "not 2-simplicial") for k, X in census().items() if X[0] <= 7 and prime(X)
             and not all(prime(make(q)) for S in sections(X) for q in cut(X, S))]
    name = next(k for k, X in census().items() if canon(X) == canon(P))
    print("no section with m = 0, but a piece with one: example of type", name, "with at most 7 vertices:", found)


def degenerate_facet():
    P = make(map(word, "01234 0126 013456 02456 12356 2345".split()))
    assert g2(P) == 0 and apexes(P) == [2]
    assert word("1246") in sections(P) and word("2346") in sections(P)
    print("degenerate facet: the facets given are those of a pyramid over the prism with two sections 1246, 2346")


def two_sums():
    """(19, 37): a connected sum of nine simplices and one hypersimplex, and one of five pyramids over octahedra"""
    def add(P, X):
        T1, T2 = tetrahedra(P)[0], tetrahedra(X)[0]
        return glue(P, T1, X, T2, dict(zip(bits(T1), bits(T2))), set())
    A = HYP
    for _ in range(9):
        A = add(A, SIMPLEX)
    O = pyramid(bipyramid3(4))
    B = O
    for _ in range(4):
        B = add(B, O)
    for X in (A, B):
        assert g2(X) == 0 and (X[0], len(X[1])) == (19, 37) and sum(PC(f) == 6 for f in X[1]) == 5
    print("two connected sums with (f_0, f_3) = (19, 37) and five octahedral facets")


def irreducible_pyramids():
    for K in [bipyramid3(k) for k in range(4, 9)] + [antiprism3(k) for k in range(4, 9)]:
        P = pyramid(K)
        assert not sections(P)
        for S in sections(polar(P)):
            assert len(M_of(polar(P), S)) == 4 and 1 in [PC(s) for s in sides(polar(P), S)]
    print("pyramids over bipyramids and antiprisms, k = 4, ..., 8: only sections of flip kind, also in the polar")


def counts():
    C = census()
    form = {canon(P) for P in C.values()}
    both = sum(canon(polar(P)) in form for P in C.values())
    sums = proper = 0
    no_m = []
    for k, P in C.items():
        kinds = {len(M_of(X, S)) for X in (P, polar(P)) for S in sections(X) if min(map(PC, sides(X, S))) > 1}
        sums += 0 in kinds
        proper += bool(kinds)
        if kinds == {0}:
            no_m.append(k)
    print("census: %d types, %d with polar in the census, %d with level <= 9, %d pyramids" %
          (len(C), both, sum(level(P) <= 9 for P in C.values()), sum(bool(apexes(P)) for P in C.values())))
    print("types with a proper section in P or P*: %d, with a proper one with m = 0: %d, only such with m = 0: %s"
          % (proper, sums, no_m))
    print("largest number of facets:", max(len(P[1]) for P in C.values()))
    P = C["9-547"]
    print("9-547:", (P[0], len(P[1])), "self-polar:", canon(P) == canon(polar(P)), "simple vertices:",
          len(simple_vertices(P)), "tetrahedral facets:", len(tetrahedra(P)))
    print("8-106 is the polar of 9-82:", canon(C["8-106"]) == canon(polar(C["9-82"])))


if __name__ == "__main__":
    hypersimplex()
    not_transferable()
    pieces_not_prime()
    degenerate_facet()
    two_sums()
    irreducible_pyramids()
    counts()
