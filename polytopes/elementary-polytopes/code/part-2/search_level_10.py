"""Exhaustive search for elementary 4-polytopes with f_0 = f_3 = 10 without simple vertex and without tetrahedral
facet, first program (Part II, the computation on the case (10, 10)).

  python3 search_level_10.py [i k]        search; with i and k only every k-th node at depth 3 is expanded, and the
                                          numbers of nodes below depth 3 of the k parts are to be added
  python3 search_level_10.py control [j [i k]]    the j-th control, j = 1, 2, 3; i and k as above

In such a polytope every facet has five vertices, so it is a square pyramid or a triangular bipyramid, and every
vertex lies in five facets.  The program looks for all sets of at most NF facets of these two kinds, given with
their 2-faces and edges, on at most NV vertices, such that
  - every vertex lies in at most MAXDEG facets,
  - every 2-face lies in exactly two facets, and the set is connected through 2-faces,
  - two facets meet in a common face of both (for a square with the same edges) or in at most one vertex.
The search takes a 2-face that lies in only one facet and adds a second facet in all possible ways; new vertices are
introduced in order.  Controls: with bipyramids only and MAXDEG = 6 the polar of the hypersimplex; with square
pyramids only, NF = 12 and MAXDEG = 6 the bipyramid over the cube; with NV = NF = 9 nothing.
About two minutes for the search.
"""
import sys
from collections import Counter
from functools import lru_cache

from polytopes import HYP, canon, make, polar


LIST = {}


def finish(kind, verts, two, edges):
    """(kind, vertices, 2-faces, edges, all proper faces and the facet, number); equal facets get the same tuple"""
    verts, two, edges = frozenset(verts), frozenset(two), frozenset(edges)
    points = {frozenset(), verts} | two | edges | {frozenset((v,)) for v in verts}
    return LIST.setdefault((kind, two), (kind, verts, two, edges, frozenset(points), len(LIST)))


@lru_cache(None)
def bipyramid(a, b, e):
    pairs = [frozenset((e[i], e[j])) for i, j in ((0, 1), (0, 2), (1, 2))]
    return finish("bipyramid", (a, b) + tuple(e), [p | {x} for x in (a, b) for p in pairs],
                  [frozenset((x, y)) for x in (a, b) for y in e] + pairs)


@lru_cache(None)
def square_pyramid(a, c):
    pairs = [frozenset((c[i], c[(i + 1) % 4])) for i in range(4)]
    return finish("pyramid", (a,) + tuple(c), [frozenset(c)] + [p | {a} for p in pairs],
                  [frozenset((a, y)) for y in c] + pairs)


MEET = {}


def compatible(F, G):
    key = F[5], G[5]
    if key not in MEET:
        MEET[key] = meet_well(F, G)
    return MEET[key]


def meet_well(F, G):
    I = F[1] & G[1]
    if len(I) <= 1:
        return True
    if I == F[1] or I not in F[4] or I not in G[4]:
        return False
    return len(I) < 4 or {e for e in F[3] if e <= I} == {e for e in G[3] if e <= I}


class Search:
    def __init__(self, NV=10, NF=10, MAXDEG=5, kinds=("bipyramid", "pyramid"), part=(0, 1)):
        self.NV, self.NF, self.MAXDEG, self.kinds, self.part = NV, NF, MAXDEG, kinds, part
        self.nodes = Counter()
        self.at3 = 0
        self.results = []
        for F in (bipyramid(0, 1, (2, 3, 4)), square_pyramid(0, (1, 2, 3, 4))):
            if F[0] in kinds:
                self.run([F], 5, Counter(F[1]), {f: 1 for f in F[2]}, {f: F for f in F[2]})

    def second_facets(self, face, owner, nv):
        """all facets of the two kinds with the 2-face `face`; new vertices are nv, nv + 1"""
        NV = self.NV
        if len(face) == 4:
            a = min(face)
            nb = [x for x in face if frozenset((a, x)) in owner[3]]
            (opposite,) = face - {a} - set(nb)
            return [square_pyramid(k, (a, nb[0], opposite, nb[1])) for k in range(min(nv + 1, NV)) if k not in face]
        out = []
        for a in sorted(face):
            q, r = sorted(face - {a})
            for s in range(min(nv + 1, NV)):
                if s in face:
                    continue
                for t in range(min(nv + (s == nv) + 1, NV)):
                    if t not in face and t != s:
                        out.append(bipyramid(a, t, (q, r, s)))
                        out.append(square_pyramid(a, (q, r, s, t)))
        return out

    def run(self, facets, nv, deg, cover, owner):
        self.nodes[len(facets)] += 1
        if len(facets) == 3:
            self.at3 += 1
            if (self.at3 - 1) % self.part[1] != self.part[0]:
                return
        face = next((f for f, c in cover.items() if c == 1), None)
        if face is None:
            self.results.append([sorted(F[1]) for F in facets])
            return
        if len(facets) == self.NF:
            return
        seen = set()
        for G in self.second_facets(face, owner[face], nv):
            if G[0] not in self.kinds or G[5] in seen:
                continue
            seen.add(G[5])
            if (any(deg[v] >= self.MAXDEG for v in G[1]) or any(cover.get(f, 0) >= 2 for f in G[2])
                    or not all(compatible(F, G) for F in facets)):
                continue
            new = [f for f in G[2] if f not in cover]
            for f in G[2]:
                cover[f] = cover.get(f, 0) + 1
            for f in new:
                owner[f] = G
            deg.update(G[1])
            facets.append(G)
            if sum(c == 1 for c in cover.values()) <= 6 * (self.NF - len(facets)):
                self.run(facets, max(nv, max(G[1]) + 1), deg, cover, owner)
            facets.pop()
            deg.subtract(G[1])
            for f in G[2]:
                cover[f] -= 1
            for f in new:
                del cover[f], owner[f]

    def types(self):
        return {canon(make(s)) for s in self.results}


def control(j, part):
    """j = 1, 2, 3; a complex is found again and again, so every part finds it or finds nothing"""
    cube = polar(make([[x, 2 + y, 4 + z] for x in (0, 1) for y in (0, 1) for z in (0, 1)]))
    data = {1: ((10, 10, 6, ("bipyramid",)), "the polar of the hypersimplex", {canon(polar(HYP))}),
            2: ((10, 12, 6, ("pyramid",)), "the bipyramid over the cube",
                {canon(make([f | 1 << x for f in cube[1] for x in (8, 9)]))}),
            3: ((9, 9, 5), "nothing", set())}
    arguments, name, want = data[j]
    a = Search(*arguments, part=part)
    got = a.types()
    assert got <= want
    print("control %d," % j, arguments, "part", part, "nodes:", sum(a.nodes.values()), "found:", name if got else "nothing")


def main(a):
    if a[:1] == ["control"]:
        for j in [int(a[1])] if a[1:] else (1, 2, 3):
            control(j, tuple(map(int, a[2:])) or (0, 1))
        return
    part = tuple(map(int, a)) or (0, 1)
    s = Search(part=part)
    print("part %d of %d: nodes at depth <= 3: %d, below: %d, closed complexes: %d"
          % (part + (sum(v for d, v in s.nodes.items() if d <= 3), sum(v for d, v in s.nodes.items() if d > 3),
                     len(s.results))))


if __name__ == "__main__":
    main(sys.argv[1:])
