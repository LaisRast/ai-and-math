"""
hyperplane_stresses.py -- which of the 126 obstructed realizations of Firsching's census
(data/02b-leftovers.tsv, corank > 0; all have c = 1) carry a stress "from a hyperplane" in the
sense of Proposition 6.1?  Exact over QQ.

For the stress omega (unique up to a factor) the script tests:
  (1) the vertices i with omega_ij != 0 for some j span an affine hyperplane E of R^4;
  (2) E is not a facet hyperplane;
  (3) every non-zero column omega_.j is supported on a 2-face G of F_j that lies in E;
  (4) for the two facets F, F' through such a G, with H_E = s H_F + s' H_F', the columns are
      s alpha and s' alpha for one dependency alpha = alpha^G;
  (5) the sum of the alpha^G vanishes at every vertex.
(1)-(5) say that omega is the stress constructed in the proof of Proposition 6.1 from E, the
2-faces G and the dependencies alpha^G.

  python3 hyperplane_stresses.py

Expected output: 125 of 126 pass; the exception is 9-38552, f = (9, 28, 32, 13), g_2 = 4, whose
stress is non-zero at all nine vertices.  Runtime: a few seconds.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from incidence import data, stresses  # noqa: E402
from firsching import parse  # noqa: E402
from paths import data_file, firsching_file  # noqa: E402


def test(pts):
    from sage.all import QQ, matrix, vector
    D = data(pts)
    V, H, F = D["V"], D["H"], D["facets"]
    om = stresses(D=D)
    assert len(om) == 1
    om = om[0]
    X = sorted({i for (i, j) in om})
    M = matrix(QQ, [V[i] for i in X])
    if M.rank() != 4:
        return D, "support spans rank %d, %d support vertices" % (M.rank(), len(X))
    HE = M.right_kernel().basis()[0]
    inE = frozenset(i for i in range(len(V)) if HE * V[i] == 0)
    if any(matrix(QQ, [HE, h]).rank() == 1 for h in H):
        return D, "E is a facet hyperplane"
    cols = {}
    for (i, j), x in om.items():
        cols.setdefault(j, {})[i] = x
    alpha = {}
    for j, col in cols.items():
        # the 2-faces of F_j inside E: intersections F_j & F_k that lie in E and span a plane
        Gs = [F[j] & F[k] for k in range(len(H)) if k != j and F[j] & F[k] <= inE
              and matrix(QQ, [V[i] for i in F[j] & F[k]]).rank() == 3]
        Gs = [G for G in Gs if set(col) <= G]
        if len(Gs) != 1:
            return D, "column %d not supported on one 2-face in E" % j
        G = Gs[0]
        pair = [k for k in range(len(H)) if G <= F[k]]
        assert len(pair) == 2
        s = matrix(QQ, [H[k] for k in pair]).solve_left(HE)
        assert s[0] != 0 and s[1] != 0
        a = {i: col.get(i, 0) / s[pair.index(j)] for i in G}
        if G in alpha and alpha[G] != a:
            return D, "columns at a 2-face not proportional to (s, s')"
        alpha[G] = a
    for G, a in alpha.items():
        assert sum(a[i] * V[i] for i in G) == 0
        if sum(1 for k in range(len(H)) if G <= F[k] and k in cols) != 2:
            return D, "only one column at a 2-face"
    for i in range(len(V)):
        if sum(a.get(i, 0) for a in alpha.values()) != 0:
            return D, "sum of the dependencies not zero"
    return D, None


def main():
    left = [l.rstrip("\n").split("\t") for l in open(data_file("02b-leftovers.tsv"))][1:]
    obs = [(int(c[0]), int(c[1])) for c in left if int(c[6]) > 0]
    lines = {n: open(firsching_file(n)).read().split("\n") for n in (8, 9)}
    good = 0
    for n, ln in obs:
        D, why = test(parse(lines[n][ln - 1])[2])
        if why is None:
            good += 1
        else:
            print("not from a hyperplane: %d-%d f = %s g2 = %d: %s" % (n, ln, D["f"], D["g2"], why))
    print("obstructed realizations:", len(obs), " stress from a hyperplane:", good)


if __name__ == "__main__":
    main()
