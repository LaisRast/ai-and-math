"""
The example "product of two triangles".  Part 1 verifies the hand computation: L^0 is a stress, Y bounds z_L,
the incidence numbers, and <Y, c_M> = 2 with the contributions of the 2-faces.  Part 2 computes
lk_P(L^0, M^0) and lk_{P*}(M^0, L^0) with lk_direct.py; both must be 2.  The edges e_ij, e'_ij of the text are
the keys ("h", i, j), ("v", i, j), the basis vectors a_i, b_j are the coordinates x_i, y_j.

  python3 check_example.py                (1 second; pure Python)
"""
from fractions import Fraction as Fr
from itertools import combinations
import os, sys

# coordinates on W = {(x, y) in R^3 + R^3 : sum x = sum y}: (x0, x1, x2, y1, y2)
def V(i, j):
    v = [Fr(0)] * 5
    v[i] = Fr(1)
    if j > 0:
        v[2 + j] = Fr(1)
    return v
X = [[Fr(int(c == i)) for c in range(5)] for i in range(3)]          # forms x_i (facets A_i)
Yf = [[Fr(1), Fr(1), Fr(1), Fr(-1), Fr(-1)],                          # y_0 = sum x - y_1 - y_2
      [Fr(0), Fr(0), Fr(0), Fr(1), Fr(0)], [Fr(0), Fr(0), Fr(0), Fr(0), Fr(1)]]

def det(M):
    M = [r[:] for r in M]; n = len(M); d = Fr(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None: return Fr(0)
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d
def sgn(x): return (x > 0) - (x < 0)
PAIRS = list(combinations(range(5), 2))
def wedge(a, b): return [a[p] * b[q] - a[q] * b[p] for p, q in PAIRS]
def add(a, b, s=1): return [x + s * y for x, y in zip(a, b)]
def sc(s, a): return [s * x for x in a]
def dot(a, b): return sum(x * y for x, y in zip(a, b))
Z10 = [Fr(0)] * 10
m = lambda i: i % 3
eps = lambda i, k: {0: 0, 1: 1, 2: -1}[(k - i) % 3]

# the stress L0 and the cycle z_L (rule: from (i,.) to (i+1,.), first factor first)
z = {}   # oriented edges: ('h', i, j): (i,j)->(i+1,j);  ('v', i, j): (i,j)->(i,j+1)
def addz(key, val): z[key] = add(z.get(key, Z10), val)
for i in range(3):
    for j in range(3):
        for dj in (1, -1):
            Lval = eps(i, i + 1) * eps(j, j + dj)
            coef = sc(Fr(Lval), wedge(V(i, j), V(m(i + 1), m(j + dj))))
            addz(('h', i, j), coef)
            if dj == 1: addz(('v', m(i + 1), j), coef)
            else: addz(('v', m(i + 1), m(j - 1)), sc(-1, coef))
# equilibrium of L0
for i in range(3):
    for j in range(3):
        row = [Fr(0)] * 5
        for k in range(3):
            for l in range(3):
                row = add(row, sc(Fr(eps(i, k) * eps(j, l)), V(k, l)))
        assert row == [Fr(0)] * 5

# the chain Y of the example
def g(j): return add(add(V(0, j), V(0, m(j + 1))), sc(2, V(0, m(j - 1))), -1)
Ysq = {(i, j): sc(Fr(1, 3), wedge(V(i, j), g(j))) for i in range(3) for j in range(3)}
omega2 = wedge(add(V(0, 1), V(0, 0), -1), add(V(0, 2), V(0, 0), -1))
Yt1 = {j: sc(Fr(2, 3), omega2) for j in range(3)}
Yt2 = {i: sc(Fr(2, 3), wedge(add(V(m(i - 1), 0), V(i, 0), -1),
                             add(add(V(i, 0), V(i, 1)), V(i, 2)))) for i in range(3)}
# boundary: dS_ij = h_ij + v_{i+1,j} - h_{i,j+1} - v_ij ; dT1_j = sum_i h_ij ; dT2_i = sum_j v_ij
bd = {}
def addb(key, val): bd[key] = add(bd.get(key, Z10), val)
for (i, j), s in Ysq.items():
    addb(('h', i, j), s); addb(('v', m(i + 1), j), s)
    addb(('h', i, m(j + 1)), sc(-1, s)); addb(('v', i, j), sc(-1, s))
for j in range(3):
    for i in range(3): addb(('h', i, j), Yt1[j])
for i in range(3):
    for j in range(3): addb(('v', i, j), Yt2[i])
assert all(bd[k] == z[k] for k in z) and set(bd) == set(z)
print("dY = z_L: ok")

# incidence numbers [F : G] by the orientation rule, o = sign det in these coordinates
def inc(a, b, c, p, q): return sgn(det([a, b, c, p, q]))
total = Fr(0)
for i in range(3):
    for j in range(3):   # S_ij = A_{i-1} cap B_{j-1}, oriented ((i,j),(i+1,j),(i+1,j+1))
        a, b, c = V(i, j), V(m(i + 1), j), V(m(i + 1), m(j + 1))
        sB = inc(a, b, c, V(m(i - 1), j), V(i, m(j - 1)))      # [B_{j-1} : S_ij]
        sA = inc(a, b, c, V(i, m(j - 1)), V(m(i - 1), j))      # [A_{i-1} : S_ij]
        assert (sA, sB) == (1, -1)
        cM = sc(Fr(-1) * sB, wedge(X[m(i - 1)], Yf[m(j - 1)]))  # M = -1, order (A, B)
        total += dot(Ysq[(i, j)], cM)
sq = total
for j in range(3):       # T1_j = B_{j+1} cap B_{j-1}, oriented ((0,j),(1,j),(2,j))
    s = inc(V(0, j), V(1, j), V(2, j), V(0, m(j + 1)), V(0, m(j - 1)))   # [B_{j-1} : T1_j]
    assert s == 1
    total += dot(Yt1[j], sc(Fr(s), wedge(Yf[m(j + 1)], Yf[m(j - 1)])))
t1 = total - sq
for i in range(3):       # T2_i = A_{i+1} cap A_{i-1}, oriented ((i,0),(i,1),(i,2))
    s = inc(V(i, 0), V(i, 1), V(i, 2), V(m(i + 1), 0), V(m(i - 1), 0))   # [A_{i-1} : T2_i]
    assert s == 1
    total += dot(Yt2[i], sc(Fr(s), wedge(X[m(i + 1)], X[m(i - 1)])))
print("squares:", sq, " triangles D x {j}:", t1, " triangles {i} x D:", total - sq - t1)
print("lk_o(L0, M0) =", total)
assert total == 2

# Part 2: comparison with lk_direct.py
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lk_direct
verts = [(i, j) for i in range(3) for j in range(3)]
C = lk_direct.Cone([V(i, j) for i, j in verts], X + Yf)
L = {}
for a, b in combinations(range(9), 2):
    L[(a, b)] = Fr(eps(verts[a][0], verts[b][0]) * eps(verts[a][1], verts[b][1]))
for a in range(9): L[(a, a)] = Fr(0)
d = [1, 1, 1, -1, -1, -1]
M = {(a, b): Fr(d[a] * d[b]) for a in range(6) for b in range(a, 6)}
v1, v2 = C.lk(L, M), C.polar().lk(M, L)
print("lk_direct.py: lk_P(L0, M0) =", v1, "  lk_{P*}(M0, L0) =", v2)
ok = total == 2 and v1 == 2 and v2 == 2 and (sq, t1, total - sq - t1) == (0, 2, 0)
print("check_example: dY = z_L, lk_o(L0, M0) = 2, lk_direct.py gives 2 for lk_P and for lk_P*: %s" % ok)
sys.exit(0 if ok else 1)
