#!/usr/bin/env python3
"""A second implementation of the main computations; it shares no code with the other programs.

    python3 independent_checks.py quad n   # Proposition 7.1, n = 6, 7 (over QQ), 8 (over GF(32003)):
                                           #   the ideal of Q_n from the equations with a base vertex
                                           #   (other generators), its Hilbert series, the Hilbert
                                           #   series after n+1 random linear forms, and the Jacobian
                                           #   rank at another rational point and, for n = 8, also at
                                           #   a point of Ell_n from a random smooth cubic over GF(p).
    python3 independent_checks.py tan n k  # Proof of Theorem 8.1 (6 3) and Remark 8.6 (7 3):
                                           #   the rank of the Jacobian of the principal k-minors at
                                           #   x_i = 7i, eps = 1, g = 0 and at a second random rational
                                           #   point, and the rank of dGamma, which should be 3n.

Needs SageMath's Python; 1 to 7 seconds for each command.
"""
import itertools
import random
import sys

from sage.all import GF, QQ, PolynomialRing, binomial, ideal, matrix

P0 = 32003


def random_curve_points(K, m, rnd):
    """random cubic Y^2 = 4X^3 - g2 X - g3 over K and m points with distinct X."""
    while True:
        g2, g3 = K(rnd.randrange(1, P0)), K(rnd.randrange(1, P0))
        if g2 ** 3 == 27 * g3 ** 2:
            continue
        pts = []
        while len(pts) < m:
            X = K(rnd.randrange(P0))
            f = 4 * X ** 3 - g2 * X - g3
            if f != 0 and f.is_square() and all(X != Q[0] for Q in pts):
                Y = f.sqrt()
                pts.append((X, Y if rnd.random() < .5 else -Y))
        return g2, g3, pts


def ell_point(pts):
    m = len(pts)
    a = {(i, j): (pts[i - 1][1] + pts[j - 1][1]) / (2 * (pts[i - 1][0] - pts[j - 1][0]))
         for i, j in itertools.combinations(range(1, m + 1), 2)}
    sg = {i: pts[i - 1][0] for i in range(1, m + 1)}
    return a, sg


def base_vertex_quadrics(n, K):
    """The ideal of Q_n from Lemma 6.6 (base vertex): sum_T mu_T E_T(a), mu orthogonal to the point sums on m = n-1 points."""
    m = n - 1
    prs = list(itertools.combinations(range(1, m + 1), 2))
    R = PolynomialRing(K, ['a%d_%d' % pq for pq in prs], order='degrevlex')
    g = dict(zip(prs, R.gens()))
    def A(i, j):
        return g[(i, j)] if i < j else -g[(j, i)]
    tri = list(itertools.combinations(range(1, m + 1), 3))
    W = matrix(QQ, len(tri), m, lambda r, c: 1 if (c + 1) in tri[r] else 0)
    L = W.left_kernel().basis_matrix()
    L = L.denominator() * L
    E = [A(i, j) * A(j, l) + A(j, l) * A(l, i) + A(l, i) * A(i, j) for i, j, l in tri]
    gens = [sum(K(L[r, t]) * E[t] for t in range(len(tri))) for r in range(L.nrows())]
    return R, ideal(gens), prs


def cmd_quad(n, p=None, seed=7):
    rnd = random.Random(seed)
    if p is None:
        p = 0 if n <= 7 else P0
    K = GF(p) if p else QQ
    R, I, prs = base_vertex_quadrics(n, K)
    N = R.ngens()
    print(f"Q_{n} over {K}: {len(I.gens())} quadrics (C(n,3)-C(n,2) = {binomial(n,3)-binomial(n,2)}), {N} variables", flush=True)
    hs = I.hilbert_series()
    t = hs.parent().gen() if not hasattr(hs, 'numerator') else hs.numerator().parent().gen()
    num, den = hs.numerator(), hs.denominator()
    print(f"   Hilbert series ({num}) / ({den.factor()}); h(1) = {num(1)}", flush=True)
    keep = N - (n + 1)
    S = PolynomialRing(K, ['z%d' % i for i in range(keep)], order='degrevlex')
    imgs = [None] * N
    order = list(range(N)); rnd.shuffle(order)          # which variables are eliminated: random choice
    zs = list(S.gens())
    for pos, idx in enumerate(order):
        imgs[idx] = zs[pos] if pos < keep else sum(K(rnd.randint(-99, 99)) * z for z in zs)
    Jb = ideal([R.hom(imgs, S)(f) for f in I.gens()])
    hs2 = Jb.hilbert_series()
    print(f"   modulo {n+1} random linear forms: Hilbert series {hs2}; regular sequence (Cohen-Macaulay): {hs2 * den == num * (1 - t) ** (n + 1)}", flush=True)
    # rational (cuspidal) elliptic point, zeta = 1/x, exact over K (reduction of a QQ-point if p > 0)
    xr = [K(v) for v in [0, 2, 5, 11, 17, 26, 40, 61, 95][:n]]
    pt = {R.gens()[i]: 1 / (xr[0] - xr[pq[0]]) + 1 / (xr[pq[0]] - xr[pq[1]]) + 1 / (xr[pq[1]] - xr[0]) for i, pq in enumerate(prs)}
    vals = [f.subs(pt) for f in I.gens()]
    Jm = matrix(K, [[f.derivative(v).subs(pt) for v in R.gens()] for f in I.gens()])
    print(f"   rational point zeta = 1/x, x = (0,2,5,11,17,26,40,61): on Q_n: {all(v == 0 for v in vals)}; Jacobian rank {Jm.rank()} (codim {N-(n+1)})", flush=True)
    if p:
        g2, g3, pts = random_curve_points(K, n - 1, rnd)
        a, sg = ell_point(pts)
        pt = {R.gens()[i]: a[pq] for i, pq in enumerate(prs)}
        vals = [f.subs(pt) for f in I.gens()]
        Jm = matrix(K, [[f.derivative(v).subs(pt) for v in R.gens()] for f in I.gens()])
        print(f"   smooth-cubic elliptic point over GF(p) on Q_n: {all(v == 0 for v in vals)}; Jacobian rank {Jm.rank()} (codim {N-(n+1)})", flush=True)


def rat_G(n, k, x, eps):
    return matrix(QQ, n, n, lambda i, j: (x[i] - x[j] + (k - 1) * eps) / (x[i] - x[j] - eps))


def minors_jacobian(G, k):
    n = G.nrows()
    rows = []
    for I in itertools.combinations(range(n), k):
        B = G.matrix_from_rows_and_columns(list(I), list(I))
        assert B.det() == 0
        adj = B.adjugate()
        row = [0] * (n * n)
        for u, i in enumerate(I):
            for v, j in enumerate(I):
                row[i * n + j] = adj[v, u]          # d det = sum adj_ji dG_ij
        rows.append(row)
    return matrix(QQ, rows)


def dGamma_rank(n, k, x, eps):
    """rank of dGamma at (d = d' = 1, x, eps, g = 0), via log-derivatives; zeta = 1/z, d sigma/dg2 = -z^5/240, dg3: -z^7/840."""
    rows = []
    for i in range(n):
        for j in range(n):
            Aa = x[i] - x[j] + (k - 1) * eps; Bb = x[i] - x[j] - eps
            r = [QQ(0)] * (3 * n + 3)
            r[i] += 1; r[n + j] += 1
            if i != j:
                r[2 * n + i] += 1 / Aa - 1 / Bb
                r[2 * n + j] -= 1 / Aa - 1 / Bb
            r[3 * n] = (k - 1) / Aa + 1 / Bb
            r[3 * n + 1] = -(Aa ** 4 - Bb ** 4) / 240
            r[3 * n + 2] = -(Aa ** 6 - Bb ** 6) / 840
            rows.append(r)
    return matrix(QQ, rows).rank()


def cmd_tan(n, k, seed=3):
    rnd = random.Random(seed)
    pts = [("x_i = 7i, eps = 1", [QQ(7 * i) for i in range(n)], QQ(1))]
    xs = rnd.sample(range(-60, 60), n)
    pts.append((f"random x = {xs}, eps = 2/7", [QQ(v) / 3 for v in xs], QQ(2) / 7))
    for name, x, eps in pts:
        G = rat_G(n, k, x, eps)
        J = minors_jacobian(G, k)
        print(f"({n},{k}) {name}: rank Jacobian of the {J.nrows()} minors = {J.rank()}, dim T_G V = {n*n - J.rank()} (3n = {3*n}); "
              f"rank dGamma = {dGamma_rank(n, k, x, eps)}", flush=True)


if __name__ == "__main__":
    args = [int(v) for v in sys.argv[2:]]
    {"quad": cmd_quad, "tan": cmd_tan}[sys.argv[1]](*args)
