#!/usr/bin/env python3
"""Checks the computed step in the proof of Theorem 8.1 (n = 6, k = 3) and Remark 8.6 (all pairs there).

    python3 family.py n k       (with SageMath's Python; about 1 second for each pair)

The matrix is the rational point of the family with x_i = 7i, eps = 1, g = 0,
    Gamma_ij = (x_i - x_j + k - 1) / (x_i - x_j - 1).
Everything is exact, over QQ:
  - all principal k-minors vanish, and the principal k x k submatrices have rank k - 1;
  - the cone {z >= 0, z^T Gamma >= 0} has exactly the rays and the ray-facet incidences of the
    cone over Delta(n,k), that is, Gamma is a hypersimplex matrix;
  - the rank of the Jacobian of the binom(n,k) minors, which should be n^2 - 3n.
"""
import itertools
import sys

from sage.all import QQ, Polyhedron, binomial, matrix, vector


def ksets(n, k):
    return [list(I) for I in itertools.combinations(range(n), k)]


def minors_jacobian(G, k):
    """Jacobian of all principal k-minors with respect to the n^2 entries."""
    n = G.nrows()
    rows = {}
    for r, I in enumerate(ksets(n, k)):
        adj = G.matrix_from_rows_and_columns(I, I).adjugate()     # d det / dM_ab = adj_ba
        for a in range(k):
            for b in range(k):
                if adj[b, a] != 0:
                    rows[(r, I[a] * n + I[b])] = adj[b, a]
    return matrix(QQ, binomial(n, k), n * n, rows)


def rational_G(n, k):
    x = [QQ(7 * i) for i in range(n)]
    return matrix(QQ, n, n, lambda i, j: (x[i] - x[j] + k - 1) / (x[i] - x[j] - 1))


def is_hypersimplex_matrix(G, k):
    n = G.nrows()
    ieqs = [[0] + [1 if a == i else 0 for a in range(n)] for i in range(n)]
    ieqs += [[0] + list(G.column(j)) for j in range(n)]
    C = Polyhedron(ieqs=ieqs, base_ring=QQ)
    rays = [vector(QQ, r) for r in C.rays()]
    if len(rays) != binomial(n, k) or C.lines():
        return False
    seen = set()
    for r in rays:
        support = frozenset(i for i in range(n) if r[i] != 0)
        tight = frozenset(j for j in range(n) if r * G.column(j) == 0)
        if len(support) != k or tight != support:
            return False
        seen.add(support)
    return len(seen) == binomial(n, k)


if __name__ == "__main__":
    n, k = int(sys.argv[1]), int(sys.argv[2])
    G = rational_G(n, k)
    sub = [G.matrix_from_rows_and_columns(I, I) for I in ksets(n, k)]
    r = minors_jacobian(G, k).rank()
    print(f"({n},{k}): minors vanish {all(M.det() == 0 for M in sub)}; ranks k-1 {all(M.rank() == k - 1 for M in sub)}; "
          f"hypersimplex matrix {is_hypersimplex_matrix(G, k)}; rank of the {binomial(n, k)} minors {r} "
          f"(n^2 - 3n = {n * n - 3 * n}); corank {binomial(n, k) - r} (binom(n,k) - n(n-3) = {binomial(n, k) - n * (n - 3)})")
