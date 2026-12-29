"""The 126 types in data/vertex-orders.tsv are pairwise combinatorially different
(Theorem 3.2): their vertex-facet incidence graphs (for side 'dual' with the roles of
vertices and facets exchanged, so that all graphs describe the primal type) are pairwise
non-isomorphic.  Pure Python (networkx), facets computed by check_nine.py.
Usage: python3 check_iso.py"""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_nine import rows, facets
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
gs = []
for label, side, NG, pts in rows():
    F = list(facets(pts).values())
    a, b = ("v", "f") if side == "primal" else ("f", "v")
    G = nx.Graph()
    for i in range(len(pts)): G.add_node((a, i), kind=a)
    for j, f in enumerate(F):
        G.add_node((b, j), kind=b)
        for i in f: G.add_edge((a, i), (b, j))
    key = (sorted(d for _, d in G.degree()), tuple(sorted((G.nodes[u]["kind"], G.degree(u)) for u in G)))
    gs.append((label, key, G))
same = 0
for (l1, k1, G1), (l2, k2, G2) in itertools.combinations(gs, 2):
    if k1 == k2 and GraphMatcher(G1, G2, node_match=lambda x, y: x["kind"] == y["kind"]).is_isomorphic():
        same += 1; print("ISOMORPHIC", l1, l2)
print("types", len(gs), "isomorphic pairs", same)
