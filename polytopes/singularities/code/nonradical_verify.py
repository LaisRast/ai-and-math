"""
Exact verification of the 12-polytope with non-radical slack ideal (Lemma 6.5 and Theorem 6.1).
Input: JSON with
   points   the core configuration (integer homogeneous coordinates), "forced" its forced lines
   gale     the Gale vectors (points with signs, doubled points as p and -p, free helpers)
   helpers  [{"line": [...], "vector": [...]}]
Everything is integer / rational arithmetic (Sage only for ranks over QQ).

Checks:
 A. (configuration) forced lines are whole geometric lines of the point set; with the forced
    collinearities the configuration has exactly ONE first-order flex v modulo projective maps
    and scalings, and there is a stress w with Q_w(v) != 0.
 B. (Gale diagram) no zero vector; sum condition after positive rescaling: every open half-space
    contains >= 2 vectors (checked as: after deleting any one vector the rest positively spans R^3).
 C. (cofacets) all positive circuits of size 2, 3, 4 by enumeration.  Size 2: exactly the doubled
    pairs.  Size 3: each lies on a forced line (with its helper), and on each forced line they
    connect all vectors; no positive circuit of size 3 elsewhere.  f = number of positive circuits.
 D. (tangent space, Gale side) rank of the Jacobian of the equations
        g_i ^ g_j = 0 (cofacets {i,j}),   det(g_i, g_j, g_k) = 0 (cofacets {i,j,k})
    at G; kernel dimension K.  Family M of solutions: GL_3, one scaling per vector, one parameter
    per free helper: dimension k = N + 8 + (#helpers); its tangent generators have rank k (checked).
    Expected K = k + 1.
 E. (tangent space, slack side) the slack matrix S (N x f) from the positive dependencies, rank
    d + 1, and the dimension of {Sdot supported on supp S, Sdot in T_S(rank <= d+1)} computed as
    dim ker of the incidence Jacobian minus (d+1)^2:  expected (N + f - 1) + #helpers + 1.
Usage: python3 nonradical_verify.py [FILE.json] [noslack]   (default data/nonradical-d12.json)
"""
import itertools, json, sys
from fractions import Fraction as Fr
from sage.all import QQ, matrix, vector


def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def det(a, b, c): return dot(a, cross(b, c))
def sgn(x): return (x > 0) - (x < 0)


def pos_spanning(V):
    """V spans R^3 positively: no closed half-space contains all vectors (V spans R^3)."""
    if matrix(QQ, V).rank() < 3: return False
    for u, w in itertools.combinations(V, 2):
        nrm = cross(u, w)
        if nrm == (0, 0, 0): continue
        s = [sgn(dot(nrm, x)) for x in V]
        if all(t >= 0 for t in s) or all(t <= 0 for t in s): return False
    return True


def main():
    import os
    args = [a for a in sys.argv[1:] if a != 'noslack']; noslack = 'noslack' in sys.argv[1:]
    fn = args[0] if args else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'nonradical-d12.json')
    D = json.load(open(fn))
    pts = [tuple(p) for p in D["points"]]; forced = [tuple(l) for l in D["forced"]]
    G = [tuple(g) for g in D["gale"]]; N = len(G); d = N - 4
    nh = len(D["helpers"]); n = len(pts)
    # ---------- A
    for i, j in itertools.combinations(range(n), 2): assert cross(pts[i], pts[j]) != (0, 0, 0)
    rich = set()
    for i, j in itertools.combinations(range(n), 2):
        l = cross(pts[i], pts[j]); s = tuple(k for k in range(n) if dot(l, pts[k]) == 0)
        if len(s) >= 3: rich.add(s)
    assert all(tuple(sorted(l)) in rich for l in forced)
    unforced = sorted(rich - {tuple(sorted(l)) for l in forced})
    rows, trip = [], []
    for l in forced:
        for k in l[2:]:
            i, j = l[0], l[1]; r = [0]*(3*n)
            for v, g in ((i, cross(pts[j], pts[k])), (j, cross(pts[k], pts[i])), (k, cross(pts[i], pts[j]))):
                for c in range(3): r[3*v+c] = g[c]
            rows.append(r); trip.append((i, j, k))
    J = matrix(QQ, rows)
    flex = 3*n - J.rank() - (n + 8)
    W = J.left_kernel().basis_matrix()
    triv = []
    for a in range(3):
        for b in range(3):
            t = [0]*(3*n)
            for i in range(n): t[3*i+a] = pts[i][b]
            triv.append(t)
    for i in range(n):
        t = [0]*(3*n)
        for c in range(3): t[3*i+c] = pts[i][c]
        triv.append(t)
    Tm = matrix(QQ, triv); assert Tm.rank() == n + 8
    assert flex == 1 and W.nrows() >= 1
    v = [b for b in J.right_kernel().basis_matrix().rows() if Tm.stack(matrix(QQ, [list(b)])).rank() > n + 8][0]
    vv = lambda i: tuple(v[3*i+c] for c in range(3))
    h = vector(QQ, [det(vv(i), vv(j), pts[k]) + det(vv(i), pts[j], vv(k)) + det(pts[i], vv(j), vv(k)) for (i, j, k) in trip])
    obs = W*h
    assert obs != 0
    # independence of the choice of v modulo trivial motions: the bilinear pairing with trivial motions vanishes
    for t in Tm.rows():
        tt = lambda i: tuple(t[3*i+c] for c in range(3))
        hb = vector(QQ, [det(vv(i), tt(j), pts[k]) + det(tt(i), vv(j), pts[k]) + det(vv(i), pts[j], tt(k)) + det(tt(i), pts[j], vv(k))
                         + det(pts[i], vv(j), tt(k)) + det(pts[i], tt(j), vv(k)) for (i, j, k) in trip])
        ht = vector(QQ, [det(tt(i), tt(j), pts[k]) + det(tt(i), pts[j], tt(k)) + det(pts[i], tt(j), tt(k)) for (i, j, k) in trip])
        assert W*hb == 0 and W*ht == 0
    print(f"A. core: {n} points, {len(rich)} lines with >= 3 points, {len(forced)} forced, unforced: {unforced}")
    print(f"   conditions {len(rows)}, rank {J.rank()}, flexes modulo trivial: {flex}, stresses: {W.nrows()}, Q_w(v) = {list(obs)} != 0;"
          " pairing with trivial motions = 0")
    # ---------- B
    assert all(g != (0, 0, 0) for g in G)
    for i in range(N):
        assert pos_spanning(G[:i] + G[i+1:]), ("vector", i, "is not a vertex / not a polytope")
    print(f"B. Gale diagram of a polytope: N = {N} vertices, dimension d = {d}")
    # ---------- C
    c2 = [(i, j) for i, j in itertools.combinations(range(N), 2) if cross(G[i], G[j]) == (0, 0, 0) and dot(G[i], G[j]) < 0]
    par = [(i, j) for i, j in itertools.combinations(range(N), 2) if cross(G[i], G[j]) == (0, 0, 0) and dot(G[i], G[j]) > 0]
    assert not par
    in2 = set(c2)
    c3 = []
    for i, j, k in itertools.combinations(range(N), 3):
        if det(G[i], G[j], G[k]) != 0: continue
        if cross(G[i], G[j]) == (0, 0, 0) or cross(G[i], G[k]) == (0, 0, 0) or cross(G[j], G[k]) == (0, 0, 0): continue
        nl = cross(G[i], G[j])
        s = (sgn(det(G[j], G[k], nl)), sgn(det(G[k], G[i], nl)), sgn(det(G[i], G[j], nl)))
        if s[0] == s[1] == s[2] != 0: c3.append((i, j, k))
    c4 = []
    for q in itertools.combinations(range(N), 4):
        a, b, c, e = [G[i] for i in q]
        co = (det(b, c, e), -det(a, c, e), det(a, b, e), -det(a, b, c))
        if 0 in co: continue
        if all(x > 0 for x in co) or all(x < 0 for x in co): c4.append(q)
    # which projective point / helper each Gale vector is
    def point_of(g):
        for i, p in enumerate(pts):
            if cross(g, p) == (0, 0, 0): return i
        return None
    pt = [point_of(g) for g in G]
    hvec = {tuple(hh["vector"]): tuple(hh["line"]) for hh in D["helpers"]}
    dbl = sorted({pt[i] for i, j in c2}); assert all(pt[i] == pt[j] and pt[i] is not None for i, j in c2)
    assert sorted(dbl) == sorted(D["doubled"])
    members = []
    for l in forced:
        nl = cross(pts[l[0]], pts[l[1]])
        members.append([i for i in range(N) if dot(nl, G[i]) == 0])
    for l, mem in zip(forced, members):
        assert sorted({pt[i] for i in mem if pt[i] is not None}) == sorted(l)
        assert sum(1 for i in mem if pt[i] is None) == sum(1 for hl in hvec.values() if hl == l) <= 1
    owner = {}
    for t in c3:
        own = [a for a, mem in enumerate(members) if set(t) <= set(mem)]
        assert len(own) == 1, ("3-cofacet not on a forced line", t)
        owner.setdefault(own[0], []).append(t)
    for a, mem in enumerate(members):
        comp = {i: i for i in mem}
        def find(x):
            while comp[x] != x: x = comp[x]
            return x
        for t in owner.get(a, []):
            for x in t[1:]: comp[find(x)] = find(t[0])
        for i, j in c2:
            if i in comp and j in comp: comp[find(i)] = find(j)
        assert len({find(i) for i in mem}) == 1, ("forced line not tied", forced[a])
    f = len(c2) + len(c3) + len(c4)
    print(f"C. cofacets: {len(c2)} of size 2 (doubled points {dbl}), {len(c3)} of size 3 (all on forced lines, tying each), "
          f"{len(c4)} of size 4;  facets f = {f}")
    t2, t3 = len(c2), len(c3)
    print(f"   NG - d(d+2) = 2N - 8 - t3 - 2 t2 = {2*N - 8 - t3 - 2*t2}")
    # ---------- D
    rows = []
    for i, j in c2:
        for c in range(3):
            r = [0]*(3*N)
            # (g_i x g_j)_c
            e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)][c]
            # d/dg_i of e.(g_i x g_j) = g_j x e ; d/dg_j = e x g_i
            gi = cross(G[j], e); gj = cross(e, G[i])
            for q in range(3): r[3*i+q] = gi[q]; r[3*j+q] = gj[q]
            rows.append(r)
    for i, j, k in c3:
        r = [0]*(3*N)
        for a, g in ((i, cross(G[j], G[k])), (j, cross(G[k], G[i])), (k, cross(G[i], G[j]))):
            for q in range(3): r[3*a+q] = g[q]
        rows.append(r)
    JG = matrix(QQ, rows); K = 3*N - JG.rank()
    gens = []
    for a in range(3):
        for b in range(3):
            t = [0]*(3*N)
            for i in range(N): t[3*i+a] = G[i][b]
            gens.append(t)
    for i in range(N):
        t = [0]*(3*N)
        for c in range(3): t[3*i+c] = G[i][c]
        gens.append(t)
    for hh in D["helpers"]:
        i = G.index(tuple(hh["vector"])); l = hh["line"]
        t = [0]*(3*N)
        for c in range(3): t[3*i+c] = pts[l[0]][c]          # move the helper inside the plane of its line
        gens.append(t)
    Mg = matrix(QQ, gens); k = Mg.rank()
    assert (JG * Mg.transpose()) == 0
    assert k == N + 8 + nh
    print(f"D. Gale side: {len(rows)} equations, rank {JG.rank()}, kernel K = {K};  family M: dimension k = N + 8 + helpers = {k};  K - k = {K - k}")
    assert K == k + 1
    if noslack: return
    # ---------- E
    cof = [tuple(c) for c in c2] + c3 + [tuple(c) for c in c4]
    S = matrix(QQ, N, f)
    for col, C in enumerate(cof):
        sub = matrix(QQ, [G[i] for i in C]).transpose()          # 3 x |C|
        ker = sub.right_kernel().basis_matrix()
        assert ker.nrows() == 1
        lam = ker.row(0)
        if lam[0] < 0: lam = -lam
        assert all(x > 0 for x in lam)
        for i, x in zip(C, lam): S[i, col] = x
    assert S.rank() == d + 1
    assert matrix(QQ, G).transpose() * S == 0
    # factor S = V W with V of size N x (d+1): V = a basis of the column space, W its coordinates
    piv = S.pivots()
    V = S.matrix_from_columns(piv)                     # N x (d+1)
    Wm = V.solve_right(S)                              # (d+1) x f
    assert V * Wm == S
    inc = [(i, j) for i in range(N) for j in range(f) if S[i, j] == 0]
    # incidence Jacobian: variables V (N(d+1)), W ((d+1) f); equation  v_i . w_j = 0
    from sage.all import matrix as mat
    nv = N*(d+1); nw = (d+1)*f
    Jm = mat(QQ, len(inc), nv + nw, sparse=True)
    for r, (i, j) in enumerate(inc):
        for c in range(d+1):
            if Wm[c, j] != 0: Jm[r, i*(d+1)+c] = Wm[c, j]
            if V[i, c] != 0: Jm[r, nv + j*(d+1)+c] = V[i, c]
    rk = Jm.rank()
    kerJ = nv + nw - rk
    zar = kerJ - (d+1)**2
    print(f"E. slack side: S is {N} x {f} of rank {S.rank()} = d + 1; incidences {len(inc)}, rank of the incidence Jacobian {rk};")
    print(f"   Zariski tangent space of the slack scheme: {zar} = (N + f - 1) + {zar - (N + f - 1)};  slack variety near S: manifold of dimension (N + f - 1) + {nh} = {N + f - 1 + nh}")
    assert zar == N + f - 1 + nh + 1
    print("ALL CHECKS PASSED")


main()
