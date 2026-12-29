"""
census_incidences.py -- the vertex-facet incidences of all types with at most 9 vertices of
[Fir20] with g_2 = G, computed with Sage (Polyhedron over QQ) from Firsching's coordinates.
Checks f_0, f_3 and f_03 against the header of each line.  Input of the second implementation
(census_classes.py and the scripts that follow it).

  python3 census_incidences.py G

Writes output/census_g{G}.pkl = list of (name "n-line", n, tuple of facet bitmasks).
Expected output: `1 20299 by number of vertices [(6, 1), (7, 11), (8, 371), (9, 19916)]` for G = 1
(first paragraph of p7-sec-one), `2 44211 by number of vertices [(7, 3), (8, 381), (9, 43827)]`
for G = 2 (first paragraph of p7-sec-two), `0 6213 by number of vertices [(5, 1), (6, 3), (7, 16),
(8, 240), (9, 5953)]` for G = 0 (only used by gsec_census.py).
Runtime: about 1 minute each (single thread).
"""
import os
import pickle
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from removal_moves import structure_of  # noqa: E402
from firsching import parse  # noqa: E402
from paths import firsching_file, output_file  # noqa: E402

if __name__ == "__main__":
    G = int(sys.argv[1])
    out = []
    for n in (5, 6, 7, 8, 9):
        for ln, l in enumerate(open(firsching_file(n))):
            if not l.strip():
                continue
            f, f03, pts = parse(l)
            if f03 - 3 * (f[0] + f[3]) + 10 != G:
                continue
            S, _ = structure_of(pts)
            assert len(S[0]) == f[0] and len(S[1]) == f[3] and sum(len(F) for F in S[1]) == f03
            out.append((f"{n}-{ln+1}", len(S[0]), tuple(sorted(sum(1 << v for v in F) for F in S[1]))))
    pickle.dump(out, open(output_file(f"census_g{G}.pkl"), "wb"))
    print(G, len(out), "by number of vertices", sorted(Counter(n for _, n, _ in out).items()))
