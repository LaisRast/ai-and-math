"""Tests on all 3-polytopes K with 5 to 8 vertices and on the pyramids over them (Part II, sections on pyramids
and on the rooted Steinitz lemma).

  python3 check_pyramids.py       a few seconds

  sections     the sections of pyr(K) are the sets {apex, x, y, z} for the triangular sections {x, y, z} of K, and
               m = 1 + number of non-edges among x y, y z, z x
  six-cycles   for every induced 6-cycle of the vertex-face graph its vertices or its faces are a triangular section
  irreducible  the condition on degrees and the condition on induced 6-cycles hold together exactly for the bases
               all of whose sections, of K and of the polar, are of flip kind
  steps        every K is reduced to the tetrahedron by steps; the K without a step with q >= 1
  rooted       from every K and every triangular face tau one reaches by tau-far steps with q = 0 a 3-polytope that
               has a tau-far step with q >= 1; the smallest number of steps with q = 0
"""
import itertools
from collections import Counter

from polytopes import (PC, bits, canon, graph3, M_of, mask, polar, pyramid, sections, steps, three_polytopes,
                       triangular_sections)


def six_cycles(K):
    """the induced 6-cycles (x, R1, y, R2, z, R3) of the vertex-face graph: pairs (vertex set, tuple of faces)"""
    n, F = K
    for t in itertools.combinations(range(n), 3):
        x, y, z = t
        lists = [[f for f in F if f >> a & 1 and f >> b & 1 and not f >> c & 1]
                 for a, b, c in ((x, y, z), (y, z, x), (z, x, y))]
        for R in itertools.product(*lists):
            yield mask(t), R


def side_sizes(K, t, adj):
    left = (1 << K[0]) - 1 & ~t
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


def only_flips(K):
    """every triangular section has a side with one vertex, and this vertex lies on no triangle"""
    adj = graph3(K)
    for t in triangular_sections(K):
        s = side_sizes(K, t, adj)
        assert len(s) == 2
        if not any(PC(c) == 1 and all(PC(f) > 3 for f in K[1] if f & c) for c in s):
            return False
    return True


def flips_first(K, tau=None):
    front, seen, k = [(K, tau)], {marked(K, tau)}, 0
    while True:
        new = []
        for X, t in front:
            st = steps(X, t)
            for r, q, t2 in st:
                if q:
                    return k, r, t2
            new += [(r, t2) for r, q, t2 in st]
        front = []
        for X, t in new:
            c = marked(X, t)
            if c not in seen:
                seen.add(c)
                front.append((X, t))
        assert front
        k += 1


def marked(K, tau):
    """canonical form of K with the marked face tau (one more vertex on the face tau)"""
    if tau is None:
        return canon(K)
    a = 1 << K[0]
    return canon((K[0] + 1, tuple(f | a if f == tau else f for f in K[1])))


def main():
    all3 = three_polytopes(8)
    print("3-polytopes with 4, ..., 8 vertices:", [len(all3[n]) for n in range(4, 9)])
    count = Counter()
    irreducible, no_step, degrees_only = [], [], []
    for n in range(5, 9):
        for K in all3[n]:
            adj = graph3(K)
            T = triangular_sections(K)
            P = pyramid(K)
            a = 1 << n
            assert sections(P) == sorted(t | a for t in T)
            for t in T:
                nu = sum(not adj[x] >> y & 1 for x, y in itertools.combinations(bits(t), 2))
                assert len(M_of(P, t | a)) == 1 + nu
                count["triangular sections"] += 1
            D = polar(K)
            T, TD = set(T), set(triangular_sections(D))
            index = {f: j for j, f in enumerate(K[1])}
            good = True
            for t, R in six_cycles(K):
                count["induced 6-cycles"] += 1
                one, two = t in T, mask(index[f] for f in R) in TD
                assert one or two
                if one and two:
                    good = False
            degrees = not any(PC(adj[v]) == 3 and PC(f) == 3 for f in K[1] for v in bits(f))
            irr = only_flips(K) and only_flips(D)
            assert irr == (degrees and good)
            f = (n, sum(map(PC, adj)) // 2, len(K[1]))
            if irr:
                irreducible.append(f)
            if degrees:
                degrees_only.append(f)
            if all(q == 0 for _, q, _ in steps(K)):
                no_step.append(f)
            X = K
            while X[0] > 4:
                _, X, _ = flips_first(X)
            for tau in K[1]:
                if PC(tau) == 3:
                    k, r, t = flips_first(K, tau)
                    assert t in r[1]
                    count["pairs (K, tau) with %d steps with q = 0" % k] += 1
    for k in sorted(count):
        print(k, count[k])
    print("section-irreducible, f-vectors:", irreducible)
    print("condition on the degrees alone:", degrees_only)
    print("no step with q >= 1:", no_step)


if __name__ == "__main__":
    main()
