"""
Export the tower of the 24-cell minus four incidences (class C_4, Proposition 4.8) for
cell24_pointcount.py: incidences, the removed set E (found again by a search for the smallest
k with P - E flag-peelable), and the construction order.

Usage: python3 cell24_tower.py [OUT.json]     (default data/cell24-tower.json)
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sage.all import QQ, Polyhedron, polytopes  # noqa: E402
from peeler import Peeler  # noqa: E402

P = Polyhedron(vertices=polytopes.twenty_four_cell().vertices_list(), base_ring=QQ)
V = [tuple(v) for v in P.vertices_list()]
inc = []
for j, q in enumerate(P.inequality_generator()):
    for i, v in enumerate(P.vertex_generator()):
        if q.eval(v) == 0:
            inc.append((i, j))
pe = Peeler(len(V), P.n_facets(), inc)
k, E = pe.min_k(4)
assert k == 4
order, core = pe.peel(E)
assert not core[0] and not core[1]
order = [[kind, int(x)] for kind, x in order[::-1]]
json.dump({"nV": len(V), "nH": P.n_facets(), "inc": [[int(i), int(j)] for i, j in inc],
           "E": [[int(i), int(j)] for i, j in E], "order": order}, open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "cell24-tower.json"), "w"))
print("k =", k, "E =", E, "nodes:", len(order))
