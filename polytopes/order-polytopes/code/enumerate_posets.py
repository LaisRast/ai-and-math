"""
Census section (Section 8), "How this was computed": the numbers of posets.

All posets with at most N elements up to isomorphism, built by adding a new maximal element above every
down-set of a poset with one element less and keeping one representative per canonical form of the
transitive closure.  Prints, for n = 1..N, the number of posets and how many have width <= 2 and >= 3.
The text: 1, 2, 5, 16, 63, 318, 2045 posets with 1, ..., 7 elements, and 0, 0, 1, 6, 37, 243, 1820 of
them have width at least 3.  For n <= 6 the vertices and facets computed by lib.order_polytope (filters,
edges of the extended Hasse diagram) are compared with O(P) built by Sage from its defining inequalities.

Writes data/posets.pkl (dict n -> list of (n, covers)), which census.py, unique_slack.py and
subdivide.py read; the index of a poset in this list is the poset number used there.

Usage: python3 enumerate_posets.py 7
"""
import time, sys, os, pickle
from lib import all_posets, width, check_against_definition, DATA

N = int(sys.argv[1]) if len(sys.argv) > 1 else 7
t = time.time()
A = all_posets(N)
for n in range(1, N + 1):
    ws = [width(*P) for P in A[n]]
    print("n = %d: %d posets; width <= 2: %d; width >= 3: %d" % (n, len(A[n]), sum(w <= 2 for w in ws), sum(w >= 3 for w in ws)), flush=True)
print("enumeration: %.1f s" % (time.time() - t))
t = time.time()
for n in range(1, min(6, N) + 1):
    for P in A[n]: check_against_definition(*P)
print("vertices and facets agree with the definition of O(P) for all posets with <= %d elements (%.1f s)" % (min(6, N), time.time() - t))
os.makedirs(DATA, exist_ok=True)
pickle.dump(A, open(os.path.join(DATA, 'posets.pkl'), 'wb'))
print("written: data/posets.pkl")
