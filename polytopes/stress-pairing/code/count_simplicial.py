"""
Of the 1070 types with at most 8 vertices and g_2 >= 1, 39 are simplicial and none is simple.  Counted in
two ways: from the number f_03 in the lists (f_03 = 4 f_3, f_03 = 4 f_0), and from the facets computed from
the coordinates.

  python3 count_simplicial.py             (8 seconds; needs gmpy2 and the downloaded lists)
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paths  # noqa: E402
import firsching  # noqa: E402
from lk_random import Cone, Q, cone_from_points  # noqa: E402

byn = Counter()
simplicial = simple = 0
simplicial2 = simple2 = 0
g2s = Counter()
for n in range(5, 9):
    with open(paths.firsching_file(n)) as fh:
        for ln, line in enumerate(fh, 1):
            f, f03, pts = firsching.parse(line)
            g2 = f03 - 3 * (f[0] + f[3]) + 10
            if g2 < 1:
                continue
            byn[n] += 1
            simplicial += f03 == 4 * f[3]
            simple += f03 == 4 * f[0]
            C = Cone(cone_from_points([[Q(x) for x in p] for p in pts]))
            assert C.fvec == f and C.g2 == g2, (n, ln)
            sl = all(len(F) == 4 for F in C.F)
            sp = all(len(v) == 4 for v in C.vf)
            simplicial2 += sl
            simple2 += sp
            if sl:
                g2s[g2] += 1
tot = sum(byn.values())
print("types with g2 >= 1 by number of vertices:", dict(sorted(byn.items())))
print("simplicial (flag number):", simplicial, " simplicial (facets):", simplicial2, " by g2:", dict(sorted(g2s.items())))
print("simple (flag number):", simple, " simple (facets):", simple2)
ok = (tot, simplicial, simple) == (1070, 39, 0) and simplicial == simplicial2 and simple == simple2
print("count_simplicial: %d types with at most 8 vertices and g2 >= 1, simplicial %d, simple %d, both counts agree: %s"
      % (tot, simplicial, simple, ok))
sys.exit(0 if ok else 1)
