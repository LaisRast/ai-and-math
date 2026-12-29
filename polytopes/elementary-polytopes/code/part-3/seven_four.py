# The type 7-4 as a relaxed pushed pyramid: L is the square pyramid, D = {o} for a vertex o of its base, and the push at o stops
# at a point v of the edge from o to the apex of L. Exact convex hull, compared with the facets of 7-4 given in the text.
from fractions import Fraction as Fr
from itertools import permutations
from hull import facets
base = [[0, 0, 0], [2, 0, 0], [2, 2, 0], [0, 2, 0]]
top, a, eps = [1, 1, 2], [Fr(1), Fr(1), Fr(1), Fr(1)], Fr(1, 3)
o = base[0]
v = [Fr(x + y, 2) for x, y in zip(o, top)]
W = [[Fr(c) for c in p] + [Fr(0)] for p in base[1:] + [top, v]]
s = [(1 - eps) * x + eps * y for x, y in zip(o + [0], a)]
F = [frozenset(i for i in range(7) if f >> i & 1) for f in facets(W + [s, a], 4)]
T = {frozenset(map(int, f)) for f in ("0123", "0124", "01345", "02346", "12356", "12456", "3456")}
iso = any({frozenset(p[i] for i in f) for f in F} == T for p in permutations(range(7)))
print("vertices 7, facets", sorted(map(sorted, F)), "has the type 7-4:", iso)
