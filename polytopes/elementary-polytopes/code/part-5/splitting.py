"""Splitting of vertices of the hypersimplex Delta(m,2): exact check of the example with coordinates.

  python3 splitting.py

For a set of disjoint pairs {i,j} the vertex e_i + e_j is replaced by e_i + e_j +- eps (e_i - e_j).  The program
glues simplices as in the text, and checks for several eps in (0,1) that every facet of the resulting
combinatorial polytope is the zero set of an affine function that is positive at all other points; it compares
lambda, and checks that the two ends of each pair form an edge as in the proposition on splitting.
"""
from fractions import Fraction
from itertools import combinations

from polytopes import closure, dual, glue, hypersimplex, lam, simplex, size


def null_vector(rows, n):
    """the vector orthogonal to all rows, if it is unique up to a factor"""
    A, piv = [list(r) for r in rows], []
    for c in range(n):
        r = len(piv)
        p = next((i for i in range(r, len(A)) if A[i][c]), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c]:
                A[i] = [x - A[i][c] * y for x, y in zip(A[i], A[r])]
        piv.append(c)
    if len(piv) != n - 1:
        return None
    (f,) = [c for c in range(n) if c not in piv]
    h = [Fraction(int(c == f)) for c in range(n)]
    for i, c in enumerate(piv):
        h[c] = -A[i][f]
    return h


def check(m, pairs, eps):
    d, names = m - 1, list(combinations(range(m), 2))
    P = hypersimplex(m)
    points = [[Fraction(int(i in v)) for i in range(m)] for v in names]
    for i, j in pairs:
        T = sum(1 << k for k, v in enumerate(names) if i in v)
        ij = names.index((i, j))
        image = [k for k, v in enumerate(names) if i in v]
        S = simplex(d)
        # the ridge opposite to the vertex il of T_i lies in O_l; it is united for l != j
        P = glue(P, S, d, T, S[1][0], image, [k for k in image if k != ij])
        v = list(points[ij])
        y = list(v)
        y[i], y[j], v[i], v[j] = y[i] + eps, y[j] - eps, v[i] - eps, v[j] + eps
        points[ij] = v
        points.append(y)
    assert P[0] == len(points) and lam(P, d) == m * (m - 1) // 2 + len(pairs)
    for f in P[1]:
        h = null_vector([points[k] for k in range(P[0]) if f >> k & 1], m)
        value = [sum(a * b for a, b in zip(h, p)) for p in points]
        assert all((value[k] == 0) == bool(f >> k & 1) for k in range(P[0]))
        assert min(value) >= 0 or max(value) <= 0
    stars = dual(P)[1]
    ends = [(names.index(p), len(names) + k) for k, p in enumerate(pairs)]
    for v, y in ends:
        assert closure(P, 1 << v | 1 << y) == 1 << v | 1 << y
        for a, b in ((v, y), (y, v)):
            at = [f for j, f in enumerate(P[1]) if stars[a] >> j & 1]
            small = [f for f in at if size(f) == d]
            assert len(at) == d and len(small) == 1 and not small[0] >> b & 1


if __name__ == "__main__":
    count = 0
    for m in (5, 6, 7):
        for k in range(1, m // 2 + 1):
            for eps in (Fraction(1, 10), Fraction(1, 2), Fraction(9, 10)):
                check(m, [(2 * i, 2 * i + 1) for i in range(k)], eps)
                count += 1
    print(count, "polytopes realized, lambda and the edges as stated")
