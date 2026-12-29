"""
lk_direct.py on four examples (product of two triangles, bipyramid over the triangular prism, 4-cube,
cross-polytope): lk is independent of all choices (orientations of the edges and 2-faces, vertices p, q
of the orientation rule, orders of the pairs, arcs, bounding chain); lk_{P*} is the transpose; the
opposite orientation of W gives -lk; planar stresses of P and of P* give 0; the rank is g_2.

  python3 direct_examples.py              (20 seconds; pure Python)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lk_direct  # noqa: E402

allok = True
cnt = 0
for name, pts in lk_direct.examples().items():
    res, A, _ = lk_direct.test(name, pts)
    cnt += 1
    allok &= (all(res["sym"]) and res["minus_o"] and res["choice_indep"] and res["planar_zero"]
              and res["g2"][0] == res["g2"][1] == res["rank"] and res["rank"] >= 1)
allok &= cnt == 4
print("direct_examples: %d examples, independent of all choices, symmetric, planar stresses give 0, rank = g2: %s"
      % (cnt, allok))
sys.exit(0 if allok else 1)
