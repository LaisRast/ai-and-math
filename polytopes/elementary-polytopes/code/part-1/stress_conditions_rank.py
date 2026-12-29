"""
stress_conditions_rank.py -- Remark 5.7 (a sharper form of Theorem 5.3 (2)).

Here d = 4.  For an incidence stress omega the map
chi = s(omega, .) : Lambda^2 R^5 -> S(P) satisfies, for every bar e = pk,

    (E)   the coefficient of chi(a) on e vanishes for all a in A_e,

where A_e = span(V_p ^ V_k) if e is an edge and A_e = Lambda^2 W_G (3-dimensional) if e is a
diagonal of the 2-face G with span W_G.  (Reason: the coefficient of s(omega, A) on pk is
sum_{j : p,k in F_j} L_j(omega_j, A H_j)_pk, and A H_j = 0 for all these j iff A in Lambda^2 W.)
Since omega -> s(omega, .) is injective (Theorem 5.3 (1)),

    c  <=  B := 10 g_2 - rank{ a (x) e^*|_S : e a bar, a in A_e }.

The proof of Theorem 5.3 (2) uses g_2 of these conditions and gets 9 g_2.  This script computes, exactly over QQ,
g_2, c, B and B1 (the same with A_e = span(V_p ^ V_k) for every bar), and checks (E) on the
actual maps s(omega, E_ab) for the ten basis skew maps E_ab.

Run:   python3 stress_conditions_rank.py small        the 126 obstructed types with <= 9 vertices
       python3 stress_conditions_rank.py hunt STEP    every STEP-th row of data/08-count-hunt.tsv.xz
                                                      and all rows with corank >= 2
Expected: "126 realizations" and "233 realizations" (STEP = 10); B lies between g_2 and 5.6 g_2, and
B = g_2 in 5 of the 126 cases.  Runtime: about 40 s and 20 s.
"""
import lzma
import ast
import itertools
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from incidence import data, stresses  # noqa: E402
from firsching import parse  # noqa: E402
from paths import data_file, firsching_file  # noqa: E402

PAIRS = list(itertools.combinations(range(5), 2))


def wedge(X, Y):
    return [X[a] * Y[b] - X[b] * Y[a] for a, b in PAIRS]


def bars_with_faces(D):
    """per facet: list of bars; and for every bar the vertex set of its smallest face"""
    F = D["facets"]
    two = {}
    for a, b in itertools.combinations(range(len(F)), 2):
        c = F[a] & F[b]
        if len(c) >= 3:
            two[c] = (a, b)

    def is_edge(u, v):
        common = [f for f in F if u in f and v in f]
        return len(common) >= 3 and frozenset.intersection(*common) == frozenset((u, v))
    fb = [set() for _ in F]
    face_of = {}
    for c, (a, b) in two.items():
        ed = [(u, v) for u, v in itertools.combinations(sorted(c), 2) if is_edge(u, v)]
        assert len(ed) == len(c)
        nb = {u: [] for u in c}
        for u, v in ed:
            nb[u].append(v)
            nb[v].append(u)
        o = [min(c)]
        prev = None
        while len(o) < len(c):
            nx = [x for x in nb[o[-1]] if x != prev][0]
            prev = o[-1]
            o.append(nx)
        dg = {tuple(sorted((o[0], o[t]))) for t in range(2, len(o) - 1)}
        for e in ed:
            face_of[tuple(sorted(e))] = frozenset(e)
        for e in dg:
            face_of[e] = c
        bs = {tuple(sorted(e)) for e in ed} | dg
        fb[a] |= bs
        fb[b] |= bs
    return [sorted(x) for x in fb], face_of


def analyse(pts, check=True):
    from sage.all import QQ, matrix, vector
    D = data(pts)
    V, H, F = D["V"], D["H"], D["facets"]
    nV = len(V)
    fb, face_of = bars_with_faces(D)
    bars = sorted(face_of)
    g2 = D["g2"]
    assert len(bars) - (4 * nV - 10) == g2, "bar count"
    C = stresses(D=D)
    # self-stresses: symmetric L on bars and diagonal with L V = 0
    unk = bars + [(v, v) for v in range(nV)]
    M = matrix(QQ, 5 * nV, len(unk), sparse=True)
    for col, (u, v) in enumerate(unk):
        for k in range(5):
            M[5 * u + k, col] += V[v][k]
            if u != v:
                M[5 * v + k, col] += V[u][k]
    K = M.right_kernel().basis()
    assert len(K) == g2, "dim S != g2"
    ell = {e: [K[i][t] for i in range(g2)] for t, e in enumerate(bars)}   # e^* restricted to S
    rows, rows1 = [], []
    A_e = {}
    for e in bars:
        p, k = e
        G = sorted(face_of[e])
        if len(G) == 2:
            basis = [wedge(V[p], V[k])]
        else:
            x, y, z = G[0], G[1], G[2]
            basis = [wedge(V[x], V[y]), wedge(V[x], V[z]), wedge(V[y], V[z])]
            assert matrix(QQ, basis).rank() == 3
        A_e[e] = basis
        for a in basis:
            rows.append([a[s] * ell[e][i] for s in range(10) for i in range(g2)])
        a = wedge(V[p], V[k])
        rows1.append([a[s] * ell[e][i] for s in range(10) for i in range(g2)])
    rk = matrix(QQ, rows).rank() if g2 else 0
    rk1 = matrix(QQ, rows1).rank() if g2 else 0
    out = dict(f=D["f"], g2=g2, c=len(C), B=10 * g2 - rk, B1=10 * g2 - rk1,
               ndiag=sum(1 for e in bars if len(face_of[e]) > 2))
    if check and C:
        # the maps s(omega, E_ab) and condition (E)
        solvers = []
        for j, f in enumerate(F):
            vs = sorted(f)
            pos = {v: t for t, v in enumerate(vs)}
            un = fb[j] + [(v, v) for v in vs]
            Mj = matrix(QQ, 5 * len(vs), len(un))
            for col, (u, v) in enumerate(un):
                for k in range(5):
                    Mj[5 * pos[u] + k, col] += V[v][k]
                    if u != v:
                        Mj[5 * pos[v] + k, col] += V[u][k]
            assert Mj.rank() == len(un)
            solvers.append((vs, pos, un, Mj))
        chis = []
        for om in C:
            per_pair = []
            for (a, b) in PAIRS:
                A = matrix(QQ, 5, 5)
                A[a, b], A[b, a] = 1, -1
                tot = {}
                for j, (vs, pos, un, Mj) in enumerate(solvers):
                    X = A * H[j]
                    rhs = vector(QQ, 5 * len(vs))
                    nz = False
                    for v in vs:
                        w = om.get((v, j), 0)
                        if w:
                            nz = True
                            for k in range(5):
                                rhs[5 * pos[v] + k] = w * X[k]
                    if not nz:
                        continue
                    sol = Mj.solve_right(rhs)
                    for col, bb in enumerate(un):
                        tot[bb] = tot.get(bb, 0) + sol[col]
                per_pair.append(tot)
            for e in bars:
                for a in A_e[e]:
                    val = sum(a[s] * per_pair[s].get(e, 0) for s in range(10))
                    assert val == 0, ("condition (E) fails", e)
            chis.append([per_pair[s].get(e, 0) for s in range(10) for e in bars])
        assert matrix(QQ, chis).rank() == len(C), "omega -> s(omega, .) not injective"
        out["checked"] = True
    return out


if __name__ == "__main__":
    mode = sys.argv[1]
    items = []
    if mode == "small":
        left = [l.rstrip("\n").split("\t") for l in open(data_file("02b-leftovers.tsv"))][1:]
        lines = {n: open(firsching_file(n)).read().split("\n") for n in (8, 9)}
        for c in left:
            if int(c[6]) > 0:
                items.append((f"firsching-{c[0]}-{c[1]}", parse(lines[int(c[0])][int(c[1]) - 1])[2]))
    elif mode == "hunt":
        step = int(sys.argv[2])
        for r, l in enumerate(lzma.open(data_file("08-count-hunt.tsv.xz"), "rt")):
            row = l.rstrip("\n").split("\t")
            if r % step == 0 or int(row[3].split("=")[1]) >= 2:
                items.append((f"hunt-row-{r + 1}", ast.literal_eval(row[-1])))
    tab = Counter()
    worst = None
    for name, pts in items:
        o = analyse(pts)
        tab[(o["g2"], o["c"], o["B"], o["B1"])] += 1
        if o["B"] > o["g2"]:
            print("B > g2:", name, o, flush=True)
    print(len(items), "realizations, exact over QQ; condition (E) and injectivity checked at each")
    print("  (g2, c, B, B1): count")
    for k in sorted(tab):
        print("  ", k, ":", tab[k])
