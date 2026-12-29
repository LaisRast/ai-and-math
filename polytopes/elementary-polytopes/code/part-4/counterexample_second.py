"""Second check of the counterexample. It shares no code with counterexample.py or polytope.py.
Facets: all hyperplanes through 4 of the 14 points (integer determinants). Faces: intersections of facets.
Colourings: all partitions of the first vertices into at most k independent sets are listed, for one vertex
after the other; so this is not a backtracking search."""
from itertools import combinations, product

P = {'p': (3, 0, 0, 0), 'q': (0, 0, 0, 0), 'r': (0, 3, 0, 0), 's': (0, 0, 3, 0),
     'a': (1, 1, 1, 1), 'b': (1, 1, 0, 2), 'e': (0, 2, 0, 1), 'f': (1, 0, 0, 3), 'g': (0, 1, 1, 1),
     'A': (1, 1, 1, -1), 'B': (1, 1, 0, -2), 'E': (0, 2, 0, -1), 'F': (1, 0, 0, -3), 'G': (0, 1, 1, -1)}


def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1) ** j * m[0][j] * det([r[:j] + r[j + 1:] for r in m[1:]]) for j in range(len(m)))


facets = set()
for t in combinations(P, 4):
    val = {v: det([list(P[u]) + [1] for u in t] + [list(P[v]) + [1]]) for v in P}
    if any(val.values()) and not min(val.values()) < 0 < max(val.values()):
        facets.add(frozenset(v for v in P if val[v] == 0))
assert len(facets) == 16

meets = set(facets)
while True:
    more = {x & f for x in meets for f in facets} | meets
    if more == meets:
        break
    meets = more
assert all(frozenset(v) in meets for v in P)


def dim(x):                 # length of a longest chain of faces below x
    below = [y for y in meets if y < x]
    return -1 if not below else 1 + max(dim(y) for y in below)


D = {x: dim(x) for x in meets}
f = [sum(1 for x in D if D[x] == k) for k in range(4)]
edges = {x for x in D if D[x] == 1}
quads = {x for x in D if D[x] == 2 and len(x) > 3}
assert f == [14, 40, 42, 16] and all(len(x) == 2 for x in edges)
assert quads == {frozenset(w) for w in ('bfer', 'egsr', 'BFEr', 'EGsr', 'fpFq', 'eqEr')}
f02 = sum(len(x) for x in D if D[x] == 2)
assert f[1] + f02 - 3 * f[2] - 4 * f[0] + 10 == 0
print('f =', f, ' quadrilaterals:', len(quads), ' g_2 = 0')


def colourable(bars, k):
    """is there a partition of the 14 vertices into at most k independent sets?"""
    nb = {v: {w for b in bars if v in b for w in b if w != v} for v in P}
    states = {frozenset()}
    for v in P:                                     # partitions of the first vertices into independent sets
        nxt = set()
        for s in states:
            for c in s:
                if not c & nb[v]:
                    nxt.add(s - {c} | {c | {v}})
            if len(s) < k:
                nxt.add(s | {frozenset(v)})
        states = nxt
    return bool(states)


bad = []
for choice in product(*[[frozenset(x) for x in combinations(sorted(w), 2) if frozenset(x) not in edges]
                        for w in quads]):
    if not colourable(edges | set(choice), 5):
        bad.append(set(choice))
assert bad == [{frozenset(x) for x in ('be', 'gr', 'BE', 'Gr', 'fF', 'qr')}]
bars = edges | bad[0]
assert len(bars) == 46 and colourable(bars, 6) and colourable(edges, 5)
print('one of the 64 triangulations is not 5-colourable; it is 6-colourable; the graph of P is 5-colourable')
assert all(colourable(bars - {b}, 5) for b in bars)
print('every edge is critical')

sections = [set(s) for s in combinations(P, 4) if not any(set(s) <= x for x in facets)
            and all(any(set(t) <= x for x in facets) for t in combinations(s, 3))]
assert len(sections) == 12 and not any(all(frozenset(x) in bars for x in combinations(s, 2)) for s in sections)
print('12 sections, none compatible with the triangulation')
