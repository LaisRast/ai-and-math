#!/usr/bin/env python3
"""Repeats four computations that the text does by hand, and the data of one figure.

    python3 hand_checks.py      (plain Python 3, no packages; less than a second)

1. Lemma 4.4 (2): Table 2, computed with exact fractions from the derivatives, has rank 6.
2. Corollary 6.5: with nu(ijl) = (-1)^(i+j+l) on the eight triples {0,1} x {2,3} x {4,5} the sums
   of nu c^2 and nu c'^2 are 0, and the sum of nu (c + c')^2 is 1/1260 (exact).
3. Proposition 4.1 (1) for a genuinely elliptic point, in floating point: the entries are quotients
   of the theta function theta_1, which differ from the sigma quotients by a scaling.
4. Lemma 6.9 for points of a cubic modulo a prime (exact): equation (6.1).
5. Figure 4: (a, s) satisfies (6.1); the fixed points of phi_tau are (Y_1 +- Y)/(2(X_1 - tau_0)) for
   tau = 2.4, and there is no real fixed point for tau = 0.5 (floating point).
"""
import cmath
import itertools
import math
from fractions import Fraction as F


def rank(rows):
    rows, r = [list(row) for row in rows], 0
    for col in range(len(rows[0])):
        piv = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(r + 1, len(rows)):
            f = rows[i][col] / rows[r][col]
            rows[i] = [x - f * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


# 1. Table 2
def derivatives(x, triple):
    """d c_ijl / d(x_1..x_4, 20 g_2, 28 g_3) at g = 0, from zeta(u) = 1/u - g_2 u^3/60 - g_3 u^5/140."""
    i, j, l = triple
    row = [F(0)] * 6
    for a, b in ((i, j), (j, l), (l, i)):
        u = F(x[a] - x[b])
        if a > 0:
            row[a - 1] -= 1 / u ** 2
        if b > 0:
            row[b - 1] += 1 / u ** 2
        row[4] -= u ** 3 * F(20, 60)
        row[5] -= u ** 5 * F(28, 140)
    return row


x = (0, 1, -1, 2, -2)
print("1. Table 2:")
T = [derivatives(x, (0, j, l)) for j, l in ((1, 2), (1, 3), (2, 4), (3, 4), (1, 4), (2, 3))]
for row in T:
    print("     ", "  ".join(f"{str(v):>5}" for v in row))
print("   rank", rank(T))


# 2. the certificate that c + c' is not in Q_6
def czeta(x, t):
    i, j, l = t
    return F(1, x[i] - x[j]) + F(1, x[j] - x[l]) + F(1, x[l] - x[i])


tri = list(itertools.product((0, 1), (2, 3), (4, 5)))
c = {t: czeta((0, 1, 2, 3, 4, 5), t) for t in tri}
d = {t: czeta((0, 1, 3, 7, 15, 31), t) for t in tri}
print("2. sums of nu c^2, nu c'^2, nu (c + c')^2:",
      *(sum((-1) ** sum(t) * v(t) ** 2 for t in tri) for v in (c.get, d.get, lambda t: c[t] + d[t])))


# 3. principal minors at an elliptic point
def theta1(z, q=0.23):
    return 2 * sum((-1) ** n * q ** ((n + 0.5) ** 2) * cmath.sin((2 * n + 1) * z) for n in range(12))


def det(A):
    A, D = [list(r) for r in A], 1
    for i in range(len(A)):
        p = max(range(i, len(A)), key=lambda r: abs(A[r][i]))
        if p != i:
            A[i], A[p], D = A[p], A[i], -D
        D *= A[i][i]
        for r in range(i + 1, len(A)):
            f = A[r][i] / A[i][i]
            A[r] = [u - f * v for u, v in zip(A[r], A[i])]
    return D


y = (0.11, 0.52 + 0.2j, 0.97, 1.31 - 0.3j, 1.83, 2.29, 2.61 + 0.1j)
print("3. elliptic point, largest |principal k-minor| and smallest |principal m-minor|, m = k - 1, k + 1:")
for n, k in ((6, 3), (7, 3), (7, 4)):
    G = [[theta1(y[i] - y[j] + (k - 1) * 0.13) / theta1(y[i] - y[j] - 0.13) for j in range(n)] for i in range(n)]
    m = {s: [abs(det([[G[a][b] for b in I] for a in I])) for I in itertools.combinations(range(n), s)]
         for s in (k - 1, k, k + 1)}
    print(f"   ({n},{k}): {max(m[k]):.1e}, {min(m[k - 1]):.2f}, {min(m[k + 1]):.2f}")

# 4. points on Y^2 = 4X^3 - g_2 X - g_3 modulo a prime, with distinct X
p, g2, g3 = 10007, 1234, 567
root = {v * v % p: v for v in range(p)}
P = [(X, root[f]) for X in range(1, 40) for f in [(4 * X ** 3 - g2 * X - g3) % p] if f in root][:8]


def am(i, j):
    return (P[i][1] + P[j][1]) * pow(2 * (P[i][0] - P[j][0]), -1, p) % p


print("4. equation (6.1) for all triples of 8 points of a cubic modulo 10007:",
      all((am(i, j) * am(j, l) + am(j, l) * am(l, i) + am(l, i) * am(i, j) + P[i][0] + P[j][0] + P[l][0]) % p == 0
          for i, j, l in itertools.combinations(range(8), 3)))


# 5. the figure
def cub(X):
    return 4 * X ** 3 - 4 * X


Q = [(X, e * math.sqrt(cub(X))) for X, e in ((1.25, 1), (1.6, -1), (2.1, 1))]


def a(i, j):
    return (Q[i][1] + Q[j][1]) / (2 * (Q[i][0] - Q[j][0]))


def s(i, j):
    return a(i, j) ** 2 - Q[i][0] - Q[j][0]


def fixed_points(tau):
    M = [[1, 0], [0, 1]]
    for i, j in ((0, 1), (1, 2), (2, 0)):
        N = [[-a(i, j), a(i, j) ** 2 + tau - s(i, j)], [1, -a(i, j)]]
        M = [[sum(N[r][t] * M[t][q] for t in range(2)) for q in range(2)] for r in range(2)]
    (u, v), (w, t) = M
    disc = (t - u) ** 2 + 4 * v * w
    return None if disc < 0 else sorted((u - t + e * math.sqrt(disc)) / (2 * w) for e in (1, -1))


E = a(0, 1) * a(1, 2) + a(1, 2) * a(2, 0) + a(2, 0) * a(0, 1)
Y = math.sqrt(cub(2.4))
print(f"5. E_123(a) + s_1 + s_2 + s_3 = {E + sum(q[0] for q in Q):.1e}")
print("   fixed points for tau = 2.4:", [round(v, 9) for v in fixed_points(2.4)],
      "expected", [round(v, 9) for v in sorted((Q[0][1] + e * Y) / (2 * (Q[0][0] - 2.4)) for e in (1, -1))])
print("   real fixed points for tau = 0.5:", fixed_points(0.5))
