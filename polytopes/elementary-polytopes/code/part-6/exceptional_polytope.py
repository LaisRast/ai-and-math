"""Test of p6-lem-exceptional for K' with 7 or 8 vertices. Usage: exceptional_polytope.py (needs SageMath with nauty)

For all 3-polytopes K' with 7 or 8 vertices and all triangles tau_0 of K': if the conditions (i) and (ii) in the proof hold
and the own costs are at most 2, then (K', tau_0) is the polytope Y of the lemma with its triangle x_1 x_2 x_3,
up to an automorphism. The own costs are the sum of deg(v) - 3 over the vertices v outside tau_0 and of f_0(R) - 3 over
the free faces R.
"""

from sage.all import graphs, Graph


def faces(G):
    G.is_planar(set_embedding=True)
    return [frozenset(a for a, b in f) for f in G.faces()]


def admissible(G, fs, t):
    A = [f for f in fs if f != t and len(f & t) == 2]
    free = [f for f in fs if f != t and f not in A]
    outer = [v for v in G if v not in t]
    simple = [v for v in outer if G.degree(v) == 3]
    if sum(G.degree(v) - 3 for v in outer) + sum(len(f) - 3 for f in free) > 2:
        return False
    if any(sum(v in f for f in A) + sum(v in f and len(f) > 3 for f in free) < 2 for v in simple):  # (i)
        return False
    return all(len(f) > 3 or sum(v in f for v in simple) <= 1 for f in free)  # (ii)


names = "x1 x2 x3 q v v' u".split()
Y_faces = ["x1 x2 x3", "x1 x2 q", "x1 v q", "x2 v' q", "q v u v'", "x2 x3 u v'", "x1 x3 u v"]
Y_faces = [frozenset(names.index(x) for x in f.split()) for f in Y_faces]
Y = Graph([(a, b) for a in range(7) for b in range(a) if sum(a in f and b in f for f in Y_faces) == 2])
assert set(faces(Y)) == set(Y_faces)
triangles_of_Y = {frozenset(p(x) for x in range(3)) for p in Y.automorphism_group()}

total = found = 0
for n in (7, 8):
    for e in range((3 * n + 1) // 2, 3 * n - 5):
        for G in graphs.nauty_geng(f"{n} {e}:{e} -C -d3"):
            if not G.is_planar() or G.vertex_connectivity() < 3:
                continue
            total += 1
            fs = faces(G)
            for t in fs:
                if len(t) == 3 and admissible(G, fs, t):
                    same, p = G.is_isomorphic(Y, certificate=True)
                    assert same and frozenset(p[x] for x in t) in triangles_of_Y, (fs, t)
                    found += 1
assert total == 34 + 257 and found == len(triangles_of_Y)
print(f"{total} polytopes, {found} admissible pairs, all of them (Y, x_1 x_2 x_3) up to automorphisms")
