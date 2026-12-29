"""All elementary 4-polytopes with at most nine vertices, generated from the classification.

  python3 elementary_types.py              writes data/elementary_types.txt

By the classification every elementary 4-polytope is a building block or a gluing of a building block B with
a smaller elementary polytope Q.  The blocks with at most nine vertices are the simplex and the pyramids over
the 3-polytopes with at most eight vertices without section, other than the tetrahedron.  (The hypersimplex has
ten vertices.)  The 3-polytopes are generated from the wheels by splitting faces and vertices (Tutte).
No list of other authors is used.  Expected numbers for 5, ..., 9 vertices: 1, 3, 16, 240, 5953.
Every line of the output: number of vertices, then the facets as bit masks.
"""
import os
import sys
import time
from itertools import combinations, permutations

from polytopes import automorphisms, bits, canon, closure, glue, mask, polar, pyramid, sections, simplex, size

HERE = os.path.dirname(os.path.abspath(__file__))


def wheel(k):
    return pyramid((k, tuple(sorted(1 << i | 1 << (i + 1) % k for i in range(k)))))


def split_faces(P):
    n, F = P
    for f in F:
        for a, b in combinations(bits(f), 2):
            if closure(P, 1 << a | 1 << b) != f:
                continue                                     # an edge
            nb = {v: [w for w in bits(f) if w != v and closure(P, 1 << v | 1 << w) != f] for v in bits(f)}
            half, last, cur = {a}, a, nb[a][0]
            while cur != b:
                half.add(cur)
                last, cur = cur, next(w for w in nb[cur] if w != last)
            half = mask(half | {b})
            yield n, tuple(sorted([g for g in F if g != f] + [half, f & ~half | 1 << a | 1 << b]))


def three_polytopes(largest):
    """types with at most `largest` vertices, by the number of edges"""
    found, faces = {}, 2 * largest - 4
    for e in range(6, 3 * largest - 5):
        new = {}
        if e % 2 == 0 and e // 2 + 1 <= largest:
            new[canon(wheel(e // 2))] = wheel(e // 2)
        for P in found.get(e - 1, {}).values():
            for Q in list(split_faces(P)) + [polar(R) for R in split_faces(polar(P))]:
                if Q[0] <= largest and len(Q[1]) <= faces:
                    new.setdefault(canon(Q), Q)
        found[e] = new
    return [P for level in found.values() for P in level.values()]


def main():
    start = time.time()
    K = three_polytopes(8)
    print("3-polytopes with 4, ..., 8 vertices:", [sum(P[0] == n for P in K) for n in range(4, 9)])
    prime = [P for P in K if P[0] > 4 and not sections(P, 3)]
    print("without section, not the tetrahedron:", [sum(P[0] == n for P in prime) for n in range(5, 9)])
    blocks = [simplex(4)] + [pyramid(P) for P in prime]
    level = {n: {} for n in range(5, 10)}
    for n in level:
        for B in blocks:
            if B[0] == n:
                level[n].setdefault(canon(B), B)
        for B in blocks:
            for Q in list(level.get(n + 4 - B[0], {}).values()) if B[0] < n else []:
                t2s = [g for g in B[1] if size(g) == 4]
                if B[0] == 5:
                    t2s = t2s[:1]
                for t1 in [f for f in Q[1] if size(f) == 4]:
                    for t2 in t2s:
                        for image in [bits(t1)] if B[0] == 5 else permutations(bits(t1)):
                            for m in range(5):
                                for M in combinations(bits(t1), m):
                                    R = glue(Q, B, 4, t1, t2, image, M)
                                    if R is not None:
                                        level[n].setdefault(canon(R), R)
        print(n, "vertices:", len(level[n]), "types", round(time.time() - start, 1), "s", flush=True)
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    with open(os.path.join(HERE, "data", "elementary_types.txt"), "w") as out:
        for n in level:
            for P in level[n].values():
                print(n, *P[1], file=out)


def read():
    name = os.path.join(HERE, "data", "elementary_types.txt")
    if not os.path.exists(name):
        sys.exit("run elementary_types.py first")
    with open(name) as f:
        lines = [list(map(int, line.split())) for line in f]
    return [(x[0], tuple(sorted(x[1:]))) for x in lines]


if __name__ == "__main__":
    main()
