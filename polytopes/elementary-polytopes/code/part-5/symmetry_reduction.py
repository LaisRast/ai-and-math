"""Tests of the lemma on two crossing sections, of the theorem on polytopes with only sections of flip kind, and
of the reduction theorem for the symmetry group, for random gluings.

  python3 symmetry_reduction.py D SEED NUMBER [all]
  python3 symmetry_reduction.py list            all elementary 4-polytopes with at most nine vertices

D: dimension; NUMBER: number of types; "all": also gluings of polytopes that are not elementary (then only the
statements for all polytopes are tested).  The families of sections in the reduction theorem are defined by
the face lattice, so they are invariant under all automorphisms, and no group has to be computed.
"""
import random
import sys
from collections import Counter
from itertools import combinations

from automorphism_groups import uncrossed
from elementary_types import read
from polytopes import (bits, canon, closure, cross, dual, graph, hypersimplex, polar, random_types,
                       sections, size)

COUNT = Counter()


def polar_section(facets, d):
    """m of the set of facets as a section of the polar, or None"""
    def common(sets):
        x = -1
        for f in sets:
            x &= f
        return x
    if len(set(facets)) != d or common(facets):
        return None
    ridges = [common(f for f in facets if f != g) for g in facets]
    return None if 0 in ridges else sum(size(r) == 1 for r in ridges)


def crossing_lemma(P, d, A, B):
    """A = Sigma, B = Sigma'"""
    s, _, side1, side2 = A
    t = B[0]
    E, E1, D = bits(t & side1), bits(t & side2), s & t
    phi = {(p, q): closure(P, 1 << p | 1 << q) & s for p in E for q in E1}
    assert all(size(r) == 2 for r in phi.values())
    if len(E) == len(E1) == 1:
        COUNT["crossing pairs, parts of size 1 and 1"] += 1
        return
    alpha = {}
    for i, part, other in ((0, E, E1), (1, E1, E)):
        if len(other) > 1:
            for p in part:
                x = -1
                for pair, r in phi.items():
                    if pair[i] == p:
                        x &= r
                assert size(x) == 1
                alpha[p] = x
    for (p, q), r in phi.items():
        alpha.setdefault(p, r & ~alpha.get(q, 0))
        alpha.setdefault(q, r & ~alpha[p])
    assert all(alpha[p] | alpha[q] == r for (p, q), r in phi.items())
    assert len(set(alpha.values())) == len(E) + len(E1)

    def G(c):
        a = 1 << c if D >> c & 1 else alpha[c]
        (g,) = [f for f in P[1] if f & s == s & ~a]
        assert g & t == t & ~(1 << c)
        return g

    if len(E) > 1 and len(E1) > 1:
        m = polar_section([G(c) for c in bits(t)], d)
        assert m is not None and m <= size(D) <= d - 4
        COUNT["crossing pairs, both parts >= 2: section of the polar"] += 1
        return
    u = E[0] if len(E) == 1 else E1[0]
    side = side1 if len(E) == 1 else side2
    for h in P[1]:
        if h & s == s & ~alpha[u]:
            if h >> u & 1:
                assert side == 1 << u
                COUNT["crossing pairs, one part of size 1: N(u)"] += 1
            else:
                m = polar_section([G(c) for c in bits(t) if c != u] + [h], d)
                assert m is not None and m <= d - 1
                COUNT["crossing pairs, one part of size 1: section of the polar"] += 1


def flip_kind(A, d):
    return A[1] == d and min(size(A[2]), size(A[3])) == 1


def marked(P, d):
    """simple vertices that lie in exactly one simplex facet, with this facet (index)"""
    out = []
    for v, star in enumerate(dual(P)[1]):
        s = [j for j in bits(star) if size(P[1][j]) == d]
        if size(star) == d and len(s) == 1:
            out.append((v, s[0]))
    return out


def invariant_family(S, d):
    for name, X in (("m <= d-2", [A for A in S if A[1] <= d - 2]), ("m = d-1", [A for A in S if A[1] == d - 1]),
                    ("not of flip kind", [A for A in S if not flip_kind(A, d)])):
        if any(not any(cross(A, B) for B in X) for A in X):
            return name


def reduction(P, d, special):
    if P[0] == d + 1 or any(size(f) == P[0] - 1 for f in P[1]):
        COUNT["case (1): simplex or pyramid"] += 1
        return
    S = sections(P, d)
    if S and all(flip_kind(A, d) for A in S):
        COUNT["not a pyramid, only sections of flip kind"] += 1
        assert canon(P) == special[1]
    if canon(P) in special:
        COUNT["case (1): hypersimplex or its polar"] += 1
        return
    Q = dual(P)
    T = sections(Q, d)
    if min([A[1] for A in S + T]) >= d - 1:
        COUNT["no section with m <= d-2 in P and in the polar"] += 1
        assert sorted((f, v) for v, f in marked(P, d)) == marked(Q, d)
        if min([A[1] for A in S + T]) == d:
            COUNT["   all sections of P and of the polar with m = d"] += 1
    name = invariant_family(S, d) or invariant_family(T, d)
    if name:
        COUNT["case (2), sections with " + name] += 1
        return
    ends = [v for v, _ in marked(P, d)]
    assert any(graph(P)[u] >> v & 1 for u, v in combinations(ends, 2)), P
    COUNT["only case (3)"] += 1


if __name__ == "__main__":
    use_list = sys.argv[1] == "list"                     # the list of elementary_types.py
    d, seed, number = (4, 0, 0) if use_list else map(int, sys.argv[1:4])
    elementary = "all" not in sys.argv
    H = hypersimplex(d + 1)
    special = [canon(H), canon(polar(H))]
    weights = [1] * (d - 1) + [6, 12]                       # mostly gluings with m >= d - 1
    for P in read() if use_list else random_types(d, random.Random(seed), number, weights, elementary):
        COUNT["types"] += 1
        for A, B in combinations(sections(P, d), 2):
            if cross(A, B):
                crossing_lemma(P, d, A, B)
                crossing_lemma(P, d, B, A)
        uncrossed(P, d)
        if elementary:
            reduction(P, d, special)
    for k in sorted(COUNT):
        print("  ", k + ":", COUNT[k])
    print("no statement failed")
