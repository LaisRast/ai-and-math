"""
Point count on the tower of the 24-cell over GF(p) (end of Section 4.4: evidence,
not part of any proof).

The 24-cell minus four incidences E is flag-peelable; Z = its tower (homogeneous
coordinates, dimension 100 = 52 + 48 scalings), and the incidence variety is
V = {f_e = 0, e in E} in Z.  If every component of V has codimension 4 in Z, the fraction
of points of Z(GF(p)) on V is about c/p^4 and almost all of them are smooth points of V
(Jacobian of full rank 144).  A component of codimension <= 3 would give a fraction
>= 1/p^3 of points with rank < 144.  Points are classified as degenerate if two vertices
or two facets are proportional or the vertices of a facet (the facets through a vertex)
do not span exactly a hyperplane.

Sampling: node by node, a uniformly random line in the orthogonal complement of the
earlier neighbours (generalized cross product with random vectors); samples where the
neighbours are dependent are discarded.

Usage: python3 cell24_pointcount.py [TOWER.json] p n_batches [batch] [seed] [duty]
(TOWER.json from cell24_tower.py, default data/cell24-tower.json; duty < 1 sleeps
between batches, to keep the CPU cool)
"""
import itertools
import json
import sys
import time

import numpy as np

PAIRS = list(itertools.combinations(range(4), 2))


def det4(M, p):
    """M: (B, 4, 4) int64 mod p."""
    d = np.zeros(M.shape[0], dtype=np.int64)
    for a, b in PAIRS:
        c, e = [x for x in range(4) if x not in (a, b)]
        m1 = (M[:, 0, a] * M[:, 1, b] - M[:, 0, b] * M[:, 1, a]) % p
        m2 = (M[:, 2, c] * M[:, 3, e] - M[:, 2, e] * M[:, 3, c]) % p
        s = 1 if (a + b + 1) % 2 == 0 else -1
        d = (d + s * m1 * m2) % p
    return d


def cross(M, p):
    """M: (B, 4, 5); returns (B, 5) orthogonal to the four rows."""
    out = np.zeros((M.shape[0], 5), dtype=np.int64)
    for k in range(5):
        cols = [c for c in range(5) if c != k]
        out[:, k] = ((1 if k % 2 == 0 else -1) * det4(M[:, :, cols], p)) % p
    return out


def rank_mod(A, p):
    A = A.copy() % p
    r = 0
    rows, cols = A.shape
    for c in range(cols):
        piv = np.nonzero(A[r:, c])[0]
        if len(piv) == 0:
            continue
        k = r + piv[0]
        if k != r:
            A[[r, k]] = A[[k, r]]
        A[r] = (A[r] * pow(int(A[r, c]), -1, p)) % p
        nz = np.nonzero(A[:, c])[0]
        nz = nz[nz != r]
        A[nz] = (A[nz] - np.outer(A[nz, c], A[r])) % p
        r += 1
        if r == rows:
            break
    return r


def main():
    import os
    argv = sys.argv[1:]
    tower = argv.pop(0) if argv[0].endswith(".json") else \
        os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "cell24-tower.json")
    d = json.load(open(tower))
    p = int(argv[0])
    nb_batches = int(argv[1])
    B = int(argv[2]) if len(argv) > 2 else 20000
    seed = int(argv[3]) if len(argv) > 3 else 0
    duty = float(argv[4]) if len(argv) > 4 else 1.0
    rng = np.random.default_rng(seed)
    nV, nH = d["nV"], d["nH"]
    inc = [tuple(e) for e in d["inc"]]
    E = [tuple(e) for e in d["E"]]
    Eset, incset = set(E), set(inc)
    order = [(k, x) for k, x in d["order"]]
    nbrs, seen = [], set()
    for kind, k in order:
        if kind == "v":
            nb = [("h", j) for (i, j) in inc if i == k and (i, j) not in Eset and ("h", j) in seen]
        else:
            nb = [("v", i) for (i, j) in inc if j == k and (i, j) not in Eset and ("v", i) in seen]
        nbrs.append(nb)
        seen.add((kind, k))
    assert sum(5 - len(nb) for nb in nbrs) == 100
    fv = [[i for i in range(nV) if (i, j) in incset] for j in range(nH)]
    vf = [[j for j in range(nH) if (i, j) in incset] for i in range(nV)]

    tot = hits = 0
    stats = {}
    t0 = time.time()
    for _ in range(nb_batches):
        t1 = time.time()
        vec = {}
        ok = np.ones(B, dtype=bool)
        for (kind, k), nb in zip(order, nbrs):
            rows = [vec[x] for x in nb] + [rng.integers(0, p, size=(B, 5)) for _ in range(4 - len(nb))]
            c = cross(np.stack(rows, axis=1), p)
            if len(nb) < 4:      # a zero may come from the random rows: redraw them
                for _ in range(40):
                    bad = np.nonzero(ok & ~c.any(axis=1))[0]
                    if len(bad) == 0:
                        break
                    rr = [vec[x][bad] for x in nb] + [rng.integers(0, p, size=(len(bad), 5)) for _ in range(4 - len(nb))]
                    c[bad] = cross(np.stack(rr, axis=1), p)
            ok &= c.any(axis=1)
            vec[(kind, k)] = c
        z = ok.copy()
        for (i, j) in E:
            z &= ((vec[("v", i)] * vec[("h", j)]).sum(axis=1) % p) == 0
        tot += int(ok.sum())
        for b in np.nonzero(z)[0]:
            hits += 1
            Vv = np.array([vec[("v", i)][b] for i in range(nV)])
            Hh = np.array([vec[("h", j)][b] for j in range(nH)])
            S = (Vv @ Hh.T) % p
            assert all(S[i, j] == 0 for (i, j) in inc)
            J = np.zeros((len(inc), 5 * (nV + nH)), dtype=np.int64)
            for r, (i, j) in enumerate(inc):
                J[r, 5 * i:5 * i + 5] = Hh[j]
                J[r, 5 * (nV + j):5 * (nV + j) + 5] = Vv[i]
            cor = len(inc) - rank_mod(J, p)
            deg = []
            if min(rank_mod(Vv[f], p) for f in fv) < 4 or min(rank_mod(Hh[v], p) for v in vf) < 4:
                deg.append("flat")
            if any(rank_mod(Vv[[a, c]], p) < 2 for a, c in itertools.combinations(range(nV), 2)) or \
               any(rank_mod(Hh[[a, c]], p) < 2 for a, c in itertools.combinations(range(nH), 2)):
                deg.append("coincident")
            extra = int((S == 0).sum()) - len(inc)
            key = (cor, "+".join(deg) or "nondegenerate")
            st = stats.setdefault(key, [0, 0])
            st[0] += 1
            st[1] += extra
        if duty < 1:
            time.sleep((time.time() - t1) * (1 - duty) / duty)
    print(f"p = {p}: tower points {tot}, on V: {hits}, fraction {hits / tot:.3e}, "
          f"p^-4 = {p ** -4:.3e}, p^-3 = {p ** -3:.3e}, time {time.time() - t0:.0f} s")
    for key in sorted(stats):
        n, ex = stats[key]
        print(f"   corank {key[0]}  {key[1]:28s} {n:7d}   fraction {n / tot:.3e}   "
              f"mean extra zeros {ex / n:.1f}")


main()
