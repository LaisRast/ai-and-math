"""A second program for the potentials of the cone A_5. It shares no code with dimension_5_potentials.cpp.
Usage: dimension_5_potentials.py data/potential_321.txt [parts]

parts: letters from s (simplices), h (hs(6)), p (pyr(hs(5))), K (pyr^2(K) with f_1(K) >= 15), O (octahedron), c (last gluing);
default all. The format of the data file is described in dimension_5_potentials.cpp.
States are bit masks over the subsets D of T = {0, ..., 4}. In "simplex" the elements of K have the positions 0, ..., k - 1.
"""

import sys, time
from itertools import permutations, combinations as C, product
import numpy as np
from fractions import Fraction as Fr

t0 = time.time()
f = open(sys.argv[1]).read().split("\n")
l = tuple(map(int, f[0].split()[:4]))
TH = Fr(int(f[0].split()[4]), 100)
PARTS = sys.argv[2] if len(sys.argv) > 2 else "shpKOc"
l0, l1, l2, l3 = l
w = [10 * l0, -4 * l0 + 6 * l1, l0 - 6 * l1 + 3 * l2, 3 * l1 - 6 * l2 + l3]
pc = lambda x: bin(x).count("1")
INF = 10**15
st = [tuple(map(int, x.split())) for x in f[1:] if x.strip()]
V = {}
for S, v in st:
    if v > 10**14:
        continue
    Ds = [D for D in range(32) if S >> D & 1]
    for p in permutations(range(5)):
        t = 0
        for D in Ds:
            t |= 1 << sum(1 << p[i] for i in range(5) if D >> i & 1)
        assert V.get(t, v) == v
        V[t] = v
leaf = sum(1 << D for D in range(1, 31))
assert V[leaf] <= 0
assert all(v <= INF for v in V.values())
for S in V:  # complexes
    for D in range(1, 32):
        if S >> D & 1:
            assert all(S >> (D & ~(1 << i)) & 1 for i in range(5) if D >> i & 1 and pc(D) > 1)
print(l, "w", w, "labelled states", len(V), "min V", min(V.values()), round(time.time() - t0, 1), flush=True)
has = lambda S, D: S >> D & 1


def sub(a):
    x = a
    while x:
        yield x
        x = (x - 1) & a


bad = [0]
slack = [INF]


def need(S, val, what):
    if S not in V:
        print("NO VALUE", what, bin(S))
        sys.exit(1)
    d = val - V[S]
    slack[0] = min(slack[0], d)
    if d < 0:
        print("FAILS", what, V[S], val)
        sys.exit(1)


# ---- simplex: child i on positions K=0..k-1, other J, v=4
if "s" in PARTS:
    for s in range(1, 6):
        k = 5 - s
        F = {}
        for S, v in V.items():
            for a in range(1 << k):
                c = v + w[0] + w[1] * pc(a)
                ok = True
                for X in sub(a):
                    if has(S, X) and pc(X) > 1:
                        if pc(X) == 4:
                            ok = False
                        else:
                            c += w[pc(X)]
                if not ok:
                    continue
                L = frozenset(X for X in sub(a) if has(S, X | 16))
                M = tuple(frozenset(X for X in sub(a) if has(S, X | 1 << (k + t))) for t in range(s - 1))
                if c < F.get((L, M), INF):
                    F[L, M] = c
        Ls = sorted({x[0] for x in F}, key=sorted)
        Ms = sorted({m for x in F for m in x[1]}, key=sorted)
        li = {x: i for i, x in enumerate(Ls)}
        mi = {x: i for i, x in enumerate(Ms)}
        A = np.full((len(Ls),) + (len(Ms),) * (s - 1), INF, dtype=np.int64)
        for (L, M), c in F.items():
            A[(li[L],) + tuple(mi[m] for m in M)] = c
        G = np.zeros((len(Ms), len(Ms)), dtype=np.int64)
        for i, x in enumerate(Ms):
            for j, y in enumerate(Ms):
                q = w[1]
                for X in x & y:
                    q += w[pc(X) + 1] if pc(X) < 3 else INF
                G[i, j] = min(0, q)

        def mp(P, Q):
            return np.array(
                [[int((P[i] + Q[:, j]).min()) for j in range(Q.shape[1])] for i in range(P.shape[0])], dtype=np.int64
            )

        base = sum(1 << X for X in range(1, 1 << k) if X < 31) + sum(1 << (1 << (k + j)) for j in range(s))

        def out(Lt):
            return base + sum(1 << (X | 1 << (k + j)) for j, L in enumerate(Lt) for X in L)

        if s == 1:
            for i, L in enumerate(Ls):
                need(out([L]), int(A[i]), "s1")
        elif s == 2:
            R = mp(mp(A, G), A.T)
            for i, j in product(range(len(Ls)), repeat=2):
                need(out([Ls[i], Ls[j]]), int(R[i, j]), "s2")
        elif s == 3:
            n, m = len(Ls), len(Ms)  # child 0: slots(1,2); child 1: slots(0,2); child 2: slots(0,1)
            A0 = np.stack([mp(A[i].T, G) for i in range(n)])  # [L0][M02][M10]
            for i in range(n):
                for j in range(n):
                    P = mp(A0[i], A[j])  # [M02][M12]
                    P = mp(mp(G.T, P), G)  # [M20][M21]
                    for h in range(n):
                        need(out([Ls[i], Ls[j], Ls[h]]), int((P + A[h]).min()), "s3")
        elif s == 4:
            m = len(Ms)
            n = len(Ls)
            idx = [np.arange(m**12)] if m**12 < 10 else None
            # children 0..3, slots of i = others in increasing order; eliminate child by child
            T3 = np.array(A).reshape(n, m**3)
            cfg = list(product(range(m), repeat=3))
            for Lt in product(range(n), repeat=4):
                if list(Lt) != sorted(Lt):
                    continue
                best = INF
                tab = [np.array([int(A[(Lt[i],) + c]) for c in cfg]) for i in range(4)]
                g01 = np.array([[G[a[0], b[0]] for b in cfg] for a in cfg])
                X = tab[0][:, None] + tab[1][None, :] + g01  # 0-1
                g23 = np.array([[G[a[2], b[2]] for b in cfg] for a in cfg])
                Y = tab[2][:, None] + tab[3][None, :] + g23
                for ia, a in enumerate(cfg):
                    for ib, b in enumerate(cfg):
                        q = X[ia, ib]
                        if q >= INF:
                            continue
                        ga = np.array([G[a[1], c_[0]] + G[b[1], c_[1]] for c_ in cfg])
                        gb = np.array([G[a[2], d[0]] + G[b[2], d[1]] for d in cfg])
                        best = min(best, int((Y + ga[:, None] + gb[None, :]).min() + q))
                need(out([Ls[i] for i in Lt]), best, "s4")
        else:
            need(out([frozenset()] * 5), 5 * int(A.min()) + 10 * min(0, w[1]), "s5")
        print("simplex with", s, "seams ok", len(Ls), len(Ms), "slack", slack[0], round(time.time() - t0, 1), flush=True)


def loc(S, A, skip=()):
    return w[0] + w[1] * pc(A) + sum(w[pc(D)] for D in sub(A) if 2 <= pc(D) <= 3 and has(S, D) and D not in skip)


if (
    "h" in PARTS
):  # hs(6), exact: child i has t flags towards other children and r in {0,1} towards the root; no two opposite flags
    b = [[INF] * 2 for _ in range(5)]
    for S, v in V.items():
        for A in range(32):
            fl = [0 if D & ~A or not has(S, D) else 1 for D in (31 & ~(1 << p) for p in range(5))]
            b[sum(fl[:4])][fl[4]] = min(b[sum(fl[:4])][fl[4]], v + loc(S, A))
    pr = list(C(range(5), 2))
    degs = set()
    for o in product(range(3), repeat=10):
        t = [0] * 5
        for (i, j_), x in zip(pr, o):
            if x:
                t[i if x == 1 else j_] += 1
        degs.add(tuple(t))
    for r in range(6):
        out = sum(1 << D for D in range(1, 32) if pc(D) <= 3 or pc(D) == 4 and [i for i in range(5) if not D >> i & 1][0] < r)
        val = min(sum(b[t[i]][1] if i < r else min(b[t[i]][0], 0 if t[i] == 0 else INF) for i in range(5)) for t in degs)
        need(out, 90 * l2 + val, "hs6")
    print("hs(6) ok", len(degs), "slack", slack[0], round(time.time() - t0, 1), flush=True)
if "p" in PARTS:  # pyr(hs(5)), exact: flags 0,1,2 of each child towards the 3 others and the root
    B = np.full((3, 27), INF, dtype=np.int64)
    for S, v in V.items():
        T3 = [30 & ~(1 << p) for p in range(1, 5)]
        for A in range(32):
            fl = [0 if D & ~A or not has(S, D) else 2 if A & 1 and has(S, D | 1) else 1 for D in T3]
            q = fl[0] * 9 + fl[1] * 3 + fl[2]
            B[fl[3], q] = min(B[fl[3], q], v + loc(S, A, T3))
    B[0, 0] = min(B[0, 0], 0)  # no seam
    g = lambda x, y: INF if x == y == 2 else w[3] if x and y else 0
    cf = list(product(range(3), repeat=3))
    n3 = range(27)  # slots: others in increasing order
    G01 = np.array([[g(a_[0], b_[0]) for b_ in cf] for a_ in cf])
    G23 = np.array([[g(a_[2], b_[2]) for b_ in cf] for a_ in cf])
    G02 = np.array([[g(a_[1], c_[0]) for c_ in cf] for a_ in cf])
    G03 = np.array([[g(a_[2], c_[0]) for c_ in cf] for a_ in cf])
    G12 = np.array([[g(a_[1], c_[1]) for c_ in cf] for a_ in cf])
    G13 = np.array([[g(a_[2], c_[1]) for c_ in cf] for a_ in cf])
    for R in product(range(3), repeat=4):
        if list(R) != sorted(R):
            continue
        val = INF
        Y = B[R[2]][:, None] + B[R[3]][None, :] + G23
        for x in n3:
            for y in n3:
                q = int(B[R[0], x] + B[R[1], y] + G01[x, y])
                if q < INF:
                    val = min(val, q + int((Y + (G02[x] + G12[y])[:, None] + (G03[x] + G13[y])[None, :]).min()))
        out = sum(1 << D for D in range(1, 32) if pc(D) <= 2 or pc(D) == 3 and D & 1)
        for i, r in enumerate(R):
            if r:
                out |= 1 << (30 & ~(2 << i))
            if r == 2:
                out |= 1 << (31 & ~(2 << i))
        need(out, 30 * (l1 + l2) + val, "pyr hs5")
    print("pyr(hs(5)) ok", "slack", slack[0], round(time.time() - t0, 1), flush=True)
# ---- blocks E*K.  positions 0,1 = E, 2,3,4 = triangle.  roles of the edge opposite to corner i: 0 white, 1 black in one seam, 2 black in two seams
a = l0 + 2 * l1 + l2
b = l1 + 2 * l2 + l3
assert a >= b > 0
j = [
    w[1],
    w[1] + w[2],
    w[1] + 2 * w[2],
    w[1] + 2 * w[2] + w[3],
]  # value of a shared black edge by the common profile: none, one, both, both+pair
hf = Fr(j[3], 2)
h0 = w[1] - hf
h1 = Fr(w[1], 2)
hh = [h0, h1, hf, hf]
prf = [frozenset(x) for x in [(0,), (0, 1), (0, 2), (0, 1, 2), (0, 1, 2, 3)]]
kind = lambda P: 3 if 3 in P else sum(d in P for d in (1, 2))
for P in prf:
    for Q in prf:
        assert hh[kind(P)] + hh[kind(Q)] <= j[kind(P & Q)]
cp = [frozenset()] + prf


def sp(P):
    return 0 if 0 not in P else w[2] + w[3] * sum(d in P for d in (1, 2))


def ch(P):
    return 0 if 0 not in P else min(0, w[2], sp(P)) * ((1 - TH) if 3 in P else TH)


for P in cp:
    for Q in cp:
        if 3 in P & Q:
            continue
        assert ch(P) + ch(Q) <= sp(P & Q)
if set("KO") & set(PARTS):
    best = {}  # (roles, special corners) -> min;  with one profile kept
    bE = {}
    bV = {}
    red = {}
    for S, v in V.items():
        for AE in range(4):
            P = lambda D: frozenset(d for d in range(4) if d & ~AE == 0 and has(S, D | d))
            key = (tuple(P(4 << i) for i in range(3)), tuple(P(28 & ~(4 << i)) for i in range(3)))
            c = v + w[0] + w[1] * pc(AE) + (w[2] if AE == 3 and has(S, 3) else 0)
            if c < red.get(key, INF):
                red[key] = c
    for (pe, pv), c in red.items():
        for ro in product(range(3), repeat=3):
            x = c + sum(
                (0, w[1] + w[2] * ((1 in pe[i]) + (2 in pe[i])) + w[3] * (3 in pe[i]), hh[kind(pe[i])])[ro[i]] for i in range(3)
            )
            fr = [i for i in range(3) if ro[(i + 1) % 3] == 1 and ro[(i + 2) % 3] == 1]
            for q in range(1 << len(fr)):
                sc = tuple(i for t, i in enumerate(fr) if q >> t & 1)
                y = x + sum(ch(pv[i]) for i in sc)
                k = (ro, sc)
                if y < best.get(k, INF):
                    best[k] = y
                for i in range(3):
                    if y < bE.get((i, pe[i]) + k, INF):
                        bE[(i, pe[i]) + k] = y
                    if y < bV.get((i, pv[i]) + k, INF):
                        bV[(i, pv[i]) + k] = y
    cr = lambda ro: sum((Fr(1, 2), 1, Fr(1, 2))[r] for r in ro)  # share of the edges of the seam
    gam = max(-y / cr(k[0]) for k, y in best.items())
    per = Fr(a + b, 2)
    assert 0 < gam < per
    print("types", len(red), "gamma", float(gam), "per edge", float(per), round(time.time() - t0, 1), flush=True)

    def outmask(e, u):  # e: profile or None (no seam there); u: profile of the opposite seam or None (not saturated)
        o = sum(1 << (1 << i) for i in range(5)) | 1 << 3
        for i in range(3):
            for d in (e[i] if e[i] is not None else range(4)):
                o |= 1 << (d | 4 << i)
            for d in u[i] or ():
                o |= 1 << (d | 28 & ~(4 << i))
        return o


if "K" in PARTS:  # all K with f_1>=15
    adj = {}
    opp = {}
    for (i, P, ro, sc), y in bE.items():
        if i == 0 and ro[0] == 0:
            adj[P] = min(adj.get(P, INF), y + gam * cr(ro))
    for (i, P, ro, sc), y in bV.items():
        if i == 0 and ro[1] == ro[2] == 1 and 0 not in sc:
            opp[P] = min(opp.get(P, INF), y + gam * cr(ro))
    m1 = min(y + gam * cr(k[0]) for k, y in best.items() if k[0] != (1, 1, 1))
    mC = min(y + gam * cr(k[0]) for k, y in best.items() if 0 in k[0]) + gam / 2
    gain = min(2 * gam, opp.get(frozenset(), INF), mC, Fr(a - b, 2) + min(gam, 2 * m1), (a - b) + (per - gam))
    print("gain at an unsaturated root vertex", float(gain))
    root = (per - gam) * 15 - 6 * b + 3 * gam
    E = [None] + list(adj)
    U = [None] + [P for P in opp if 0 in P]
    for e in product(E, repeat=3):
        for u in product(U, repeat=3):
            x = root
            ok = True
            for i in range(3):
                near = e[(i + 1) % 3] is None and e[(i + 2) % 3] is None
                if e[i] is not None:
                    x += adj[e[i]] - gam / 2
                if u[i] is not None:
                    ok &= near
                    x += opp[u[i]]
                elif near:
                    x += gain
            if ok:
                need(outmask(e, u), x, "K")
    print(
        "all K with f_1>=15 ok; closed value >=",
        float((per - gam) * 15 - 6 * b),
        "slack",
        float(slack[0]),
        round(time.time() - t0, 1),
        flush=True,
    )
if "O" in PARTS:  # octahedron: vertices (i,s); faces = sign vectors, root = (0,0,0)
    faces = [x for x in product((0, 1), repeat=3) if any(x)]
    edges = [((i, s), (j_, t)) for i, j_ in C(range(3), 2) for s in (0, 1) for t in (0, 1) if s or t]
    assert len(edges) == 9
    eo = lambda F, i: tuple((k, F[k]) for k in range(3) if k != i)
    tE = {}
    tV = {}
    for (i, P, ro, sc), y in bE.items():
        tE.setdefault((i, ro, sc), []).append((P, y))
    for (i, P, ro, sc), y in bV.items():
        tV.setdefault((i, ro, sc), []).append((P, y))
    worst = {}
    lo = INF
    cnt = 0
    for z in range(128):
        R = [F for t, F in enumerate(faces) if z >> t & 1]
        sd = {e: sum(e == eo(F, i) for F in R for i in range(3)) for e in edges}
        cand = [e for e in edges if sd[e]]
        for q in range(1 << len(cand)):
            B = {e for t, e in enumerate(cand) if q >> t & 1}
            cnt += 1
            x = Fr(6 * a)
            slots = []
            rv = lambda v: sum(F[v[0]] == v[1] for F in R)
            bv = lambda v: sum(v in e for e in B)
            for F in R:
                ro = tuple(0 if eo(F, i) not in B else sd[eo(F, i)] for i in range(3))
                sc = tuple(i for i in range(3) if F[i] == 1 and rv((i, 1)) == 2 and bv((i, 1)) == 4)
                if sum(F) == 1:
                    i = F.index(1)
                    slots.append(("e", i, tE[i, ro, sc]))
                elif sum(F) == 2 and rv((F.index(0), 0)) == 1 and bv((F.index(0), 0)) == 2:
                    i = F.index(0)
                    slots.append(("u", i, tV[i, ro, sc]))
                else:
                    x += best[ro, sc]
            near = [None if tuple(1 if t == i else 0 for t in range(3)) not in R else 0 for i in range(3)]
            key = [(s_[0], s_[1]) for s_ in slots]
            for ch_ in product(*[s_[2] for s_ in slots]):
                e = [None] * 3
                u = [None] * 3
                y = x
                for (t, i), (P, c) in zip(key, ch_):
                    y += c
                    if t == "e":
                        e[i] = P
                    else:
                        u[i] = P
                k = (tuple(e), tuple(u))
                if y < worst.get(k, INF):
                    worst[k] = y
    for (e, u), y in worst.items():
        need(outmask(e, u), y, "octahedron")
    print(
        "octahedron ok, configurations",
        cnt,
        "outputs",
        len(worst),
        "min",
        float(min(worst.values())),
        "slack",
        float(slack[0]),
        round(time.time() - t0, 1),
        flush=True,
    )
if "c" in PARTS:  # closing: gluing of two parts, minimum of l over all polytopes that have a seam
    lab = np.array(list(V.keys()), dtype=np.int64)
    val = np.array(list(V.values()), dtype=np.int64)
    mu = INF
    first = []  # one labelled state for each orbit
    seen = set()
    for S in V:
        if S in seen:
            continue
        first.append(S)
        Ds = [D for D in range(32) if S >> D & 1]
        for p in permutations(range(5)):
            seen.add(sum(1 << sum(1 << p[i] for i in range(5) if D >> i & 1) for D in Ds))
    for S in first:
        I = lab & S
        for A in range(32):
            c = val + V[S] + w[0] + w[1] * pc(A)
            no = np.zeros(len(lab), dtype=bool)
            for D in sub(A):
                h = I >> D & 1
                if pc(D) in (2, 3):
                    c = c + w[pc(D)] * h
                if pc(D) == 4:
                    no |= h == 1
            c = c[~no]
            if len(c):
                mu = min(mu, int(c.min()))
    print("orbits", len(first), "minimum over polytopes with a seam >=", mu, round(time.time() - t0, 1))
print("all correct", round(time.time() - t0, 1))
