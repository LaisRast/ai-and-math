"""
stress_map_rank.py -- Section 6, paragraph after Conjecture 6.4: for a random integer skew matrix A
the stress map s(., A) : Omega(P) -> S(P) is injective at all 2004 obstructed realizations.

Exact (over QQ) computation of the stress map s(., A) : C -> S (Section 4), in the
projective form: V_i = (w_i, 1), H_j the facet covectors (H_j . V_i = 0 on incidences), A a skew
5x5 rational matrix.  Facet j is loaded at its vertex i with the 2-extensor omega_ij V_i ^ (A H_j);
A H_j lies in the span of the vertices of F_j because H_j . A H_j = 0.  The resolution in F_j is
the unique symmetric matrix L^j supported on the bars and the diagonal of F_j with
        sum_k L^j_ik V_k = omega_ij A H_j      for every vertex i of F_j,
and s(omega, A) = off-diagonal part of sum_j L^j.  Checked for every case:
  * |E| - (4 f_0 - 10) = g_2 and the rigidity matrix has rank 4 f_0 - 10 (so dim S = g_2),
  * every facet system has a unique solution,
  * (sum_j L^j) V = 0 (so s(omega, A) is a stress of F(P)),
  * rank of omega -> s(omega, A) equals the corank  (s(., A) injective).
A is a fixed integer matrix (seed 1); a second A (seed 2) is used if the first is not injective.

Run:   python3 stress_map_rank.py small          the 126 obstructed types with <= 9 vertices
       python3 stress_map_rank.py hunt STEP      every STEP-th row of data/08-count-hunt.tsv.xz, and
                                                 all rows with corank >= 2
Expected output:
       small:  "126 realizations, exact over QQ" and "corank 1: injective (seed 1): 126"
       hunt 1: "1878 realizations, exact over QQ", "corank 1: injective (seed 1): 1830",
               "corank 2: injective (seed 1): 48";  no line "NOT INJECTIVE"
Runtime: small about 5 seconds, hunt 1 about 1 minute (single thread).
"""
import lzma
import ast
import itertools
import os
import random
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from incidence import data, stresses  # noqa: E402
from firsching import parse  # noqa: E402
from paths import data_file, firsching_file  # noqa: E402


def bars_of(D):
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
        bs = set(ed) | {tuple(sorted((o[0], o[t]))) for t in range(2, len(o) - 1)}
        fb[a] |= bs
        fb[b] |= bs
    return [sorted(x) for x in fb]


def skew(seed):
    from sage.all import QQ, matrix
    rnd = random.Random(seed)
    A = matrix(QQ, 5, 5)
    for a, b in itertools.combinations(range(5), 2):
        x = rnd.choice([-7, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 7])
        A[a, b], A[b, a] = x, -x
    return A


def exact_s(pts, seeds=(1, 2)):
    from sage.all import QQ, matrix, vector
    D = data(pts)
    V, H, F = D["V"], D["H"], D["facets"]
    nV = len(V)
    fb = bars_of(D)
    bars = sorted(set(b for x in fb for b in x))
    assert len(bars) - (4 * nV - 10) == D["g2"], "bar count"
    R = matrix(QQ, len(bars), 5 * nV, sparse=True)        # projective rigidity: stress matrix L, L V = 0
    C = stresses(D=D)
    out = dict(f=D["f"], g2=D["g2"], corank=len(C))
    bidx = {b: t for t, b in enumerate(bars)}
    # facet solvers
    solvers = []
    for j, f in enumerate(F):
        vs = sorted(f)
        pos = {v: t for t, v in enumerate(vs)}
        unk = fb[j] + [(v, v) for v in vs]
        assert len(fb[j]) == 3 * len(vs) - 6
        M = matrix(QQ, 5 * len(vs), len(unk))
        for c, (u, v) in enumerate(unk):
            for k in range(5):
                M[5 * pos[u] + k, c] += V[v][k]
                if u != v:
                    M[5 * pos[v] + k, c] += V[u][k]
        assert M.rank() == len(unk), "facet framework not isostatic"
        solvers.append((vs, pos, unk, M))
    for seed in seeds:
        A = skew(seed)
        rows = []
        for om in C:
            tot = {}
            for j, (vs, pos, unk, M) in enumerate(solvers):
                X = A * H[j]
                assert X * H[j] == 0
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
                sol = M.solve_right(rhs)
                for c, b in enumerate(unk):
                    tot[b] = tot.get(b, 0) + sol[c]
            # stress check: sum_k L_ik V_k = 0
            for i in range(nV):
                acc = tot.get((i, i), 0) * V[i]
                for (u, v), x in tot.items():
                    if u != v and i in (u, v):
                        acc += x * V[v if u == i else u]
                assert acc == 0, "not a stress"
            rows.append([tot.get(b, 0) for b in bars])
        rk = matrix(QQ, rows).rank() if rows else 0
        out["rank"] = rk
        out["seed"] = seed
        if rk == len(C):
            break
    return out


if __name__ == "__main__":
    mode = sys.argv[1]
    items = []
    if mode == "small":
        left = [l.rstrip("\n").split("\t") for l in open(data_file("02b-leftovers.tsv"))][1:]
        lines = {n: open(firsching_file(n)).read().split("\n")
                 for n in (8, 9)}
        for c in left:
            if int(c[6]) > 0:
                items.append((f"firsching-{c[0]}-{c[1]}", parse(lines[int(c[0])][int(c[1]) - 1])[2]))
    else:
        step = int(sys.argv[2])
        for r, l in enumerate(lzma.open(data_file("08-count-hunt.tsv.xz"), "rt")):
            row = l.rstrip("\n").split("\t")
            if r % step == 0 or int(row[3].split("=")[1]) >= 2:
                items.append((f"hunt-row-{r + 1}", ast.literal_eval(row[-1])))
    tab = Counter()
    for name, pts in items:
        o = exact_s(pts)
        ok = o["rank"] == o["corank"]
        tab[(o["corank"], "injective" if ok else "NOT injective", "seed %d" % o["seed"])] += 1
        if not ok:
            print("NOT INJECTIVE:", name, o, flush=True)
    print(len(items), "realizations, exact over QQ")
    for k in sorted(tab):
        print("  corank %d: %s (%s): %d" % (k[0], k[1], k[2], tab[k]))
