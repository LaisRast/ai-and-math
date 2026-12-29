"""
Census section (Section 8), "How this was computed": the certificate for the poset {0, 1} < {2, 3, 4} < {5, 6} (ordinal sum
of antichains of sizes 2, 3, 2; poset number 351 of the n = 7 list in data/posets.pkl), the only poset of
width >= 3 with <= 7 elements, other than the 3 + 25 projectively unique ones, for which census.py finds no
certificate.  The 3-cube face {t_0 = t_1 = 0, t_5 = t_6 = 1} is replaced by a cube with a tilted top facet
(z = 1 + x/2); a frustum would not do, it is a projective image of the cube.  The new realization is
verified from scratch (lib.verify_realization) and its slack matrix has a 2x2 submatrix with four non-zero
entries and non-zero determinant, so O(P) is not projectively unique.

Usage: python3 certificate_2_3_2.py
"""
from lib import *
P232 = load_posets()[7][351]
n = 7; covers = [(a, b) for a in (0, 1) for b in (2, 3, 4)] + [(a, b) for a in (2, 3, 4) for b in (5, 6)]
assert same_poset(P232, (n, covers)), "poset 351 of data/posets.pkl is not 2+3+2"
facets, H, V, filters = order_polytope(n, covers); cof = cofacets(H, V)
lam = QQ(1) / 2
def phi(c):
    x, y, z = c
    return (x, y, z * (1 + lam * x))       # top facet tilted: z = 1 + x/2
V2 = matrix(QQ, [[r[0], r[1], r[2]] + list(phi((r[3], r[4], r[5]))) + [r[6], r[7]] for r in V.rows()])
H2 = realization_from_V(V2, cof, H.nrows()); assert H2 is not None
assert verify_realization(H2, V2, cof)
mn = nonunit_minor(V2 * H2.transpose()); assert mn is not None
S2 = V2 * H2.transpose(); i1, i2, j1, j2 = mn
print("poset 351 = 2+3+2, width %d" % width(n, covers))
print("O(2+3+2): %d vertices, %d facets; second realization verified; slack minor rows %s cols %s = [[%s, %s], [%s, %s]]"
      % (V.nrows(), H.nrows(), (i1, i2), (j1, j2), S2[i1, j1], S2[i1, j2], S2[i2, j1], S2[i2, j2]))
