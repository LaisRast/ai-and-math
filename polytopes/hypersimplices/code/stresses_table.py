#!/usr/bin/env python3
"""Computes the numbers of Table 1 (Section 1) directly.

    python3 stresses_table.py [n k ...]     # default: (6,3) (7,3) (8,4) (10,5), the rows of Table 1

For each (n, k), exactly, at G_0 = 11^T - k Id and at the rational point
Gamma_ij = (x_i - x_j + k - 1)/(x_i - x_j - 1), x_i = 7i (eps = 1, g = 0) of the family:

  matrix model:       binom(n,k) - rank df, where df is the Jacobian of the principal k-minors
                      (Proposition 3.5 says that this is the number of independent stresses);
  incidence Jacobian: the corank of the Jacobian of the incidence equations (Section 2.4) of the
                      cone C(G), computed from its rays and facets in homogeneous coordinates;
                      this does not use Proposition 3.5.

Needs SageMath's Python; 10 seconds to 1 minute for the four rows, most of it for (10,5).
"""
import itertools
import sys

from sage.all import QQ, ZZ, binomial, matrix, vector, lcm, gcd


def ksets(n, k):
    return [list(I) for I in itertools.combinations(range(n), k)]


def standard_G(n, k):
    return matrix(QQ, n, n, lambda i, j: 1 - k if i == j else 1)


def rational_G(n, k, spacing=7):
    x = [QQ(spacing * i) for i in range(n)]
    return matrix(QQ, n, n, lambda i, j: (x[i] - x[j] + k - 1) / (x[i] - x[j] - 1))


def minors_rank(G, k):
    """rank of the Jacobian of the principal k-minors w.r.t. the n^2 entries."""
    n = G.nrows()
    rows = {}
    Is = ksets(n, k)
    for r, I in enumerate(Is):
        adj = G.matrix_from_rows_and_columns(I, I).adjugate()     # d det / dM_ab = adj_ba
        for a in range(k):
            for b in range(k):
                if adj[b, a] != 0:
                    rows[(r, I[a] * n + I[b])] = adj[b, a]
    return matrix(QQ, len(Is), n * n, rows).rank()


def primitive(v):
    """the integer vector on the ray of v (rescaling a vertex or a facet does not change the corank)."""
    d = lcm([c.denominator() for c in v])
    w = [ZZ(c * d) for c in v]
    g = gcd(w)
    return [c // g for c in w]


def incidence_corank(G, k):
    """rays V_I of C(G) (support I, V_I^T G_{.,I} = 0), facets e_i and the columns of G;
    returns (#vertices, #facets, #incidences, corank of the incidence Jacobian)."""
    n = G.nrows()
    V = []
    for I in ksets(n, k):
        K = G.matrix_from_rows_and_columns(I, I).left_kernel().basis()
        assert len(K) == 1
        v = vector(QQ, n)
        for a, i in enumerate(I):
            v[i] = K[0][a]
        if v[I[0]] < 0:
            v = -v
        V.append(v)
    H = [vector(QQ, [1 if a == i else 0 for a in range(n)]) for i in range(n)] + [G.column(j) for j in range(n)]
    # sanity: every V lies in C(G) (all H >= 0 on V)
    assert all(h * v >= 0 for h in H for v in V)
    inc = [(i, j) for i in range(len(V)) for j in range(len(H)) if H[j] * V[i] == 0]
    assert len(inc) == n * len(V)
    Vz, Hz = [primitive(v) for v in V], [primitive(h) for h in H]
    nV = len(V)
    J = matrix(ZZ, len(inc), (nV + len(H)) * n, sparse=False)
    for r, (i, j) in enumerate(inc):
        for a in range(n):
            J[r, i * n + a] = Hz[j][a]                # d/dV_i <H_j, V_i>
            J[r, (nV + j) * n + a] = Vz[i][a]         # d/dH_j <H_j, V_i>
    return nV, len(H), len(inc), len(inc) - J.rank()


def row(n, k):
    N = binomial(n, k)
    NG = 2 * n * (n - 1) - N
    out = {}
    for name, G in (("G_0", standard_G(n, k)), ("rational x_i = 7i", rational_G(n, k))):
        r = minors_rank(G, k)
        fv, fh, mu, c_inc = incidence_corank(G, k)
        out[name] = (N - r, c_inc)
        print(f"  ({n},{k}) at {name}: vertices = {fv}, facets = {fh}, incidences = {mu}; rank df = {r}; "
              f"corank (matrix model) = {N - r}; corank (incidence Jacobian) = {c_inc}", flush=True)
    c0, cg = out["G_0"][0], out["rational x_i = 7i"][0]
    print(f"({n},{k}) | vertices, facets = {N}, {2 * n} | NG = {NG} | corank at G_0 = {c0} (binom(n,k)-binom(n,2) = {N - binomial(n, 2)}) "
          f"| corank generic = {cg} (binom(n,k)-n(n-3) = {N - n * (n - 3)}) | NG + corank generic = {NG + cg} (n^2+n = {n * n + n}) "
          f"| incidence coranks agree: {out['G_0'][0] == out['G_0'][1] and cg == out['rational x_i = 7i'][1]}",
          flush=True)


if __name__ == "__main__":
    a = [int(v) for v in sys.argv[1:]]
    pairs = list(zip(a[::2], a[1::2])) if a else [(6, 3), (7, 3), (8, 4), (10, 5)]
    for n, k in pairs:
        row(n, k)
