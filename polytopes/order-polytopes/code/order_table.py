"""
Table 1 (Section 6) and Proposition 6.1 on its four rows: order polytopes of the cycle posets
Z(1,1,1,1) (d = 4), Pi_0 = Z(2,1,1,2) (d = 6), the crown Z(1^6) (d = 6) and the crown Z(1^8) (d = 8).

For each: the polytope O(Z) is built by Sage from its defining inequalities (t_x >= 0 for the minimal, t_x <= 1
for the maximal elements, t_x <= t_y for the cover relations; it is checked that these are its d + 2k facets),
and the script prints
  * the f-vector, n = f_0 vertices, m facets, mu = number of incidences;
  * NG = d(n + m) - mu, and the formula of Proposition 6.1:  NG - d(d+2) = 2d(k-1) - sigma(Z),
    sigma(Z) = sum over sets S of pairwise non-adjacent z_i of |S| * prod_{runs e without element of S} l_e;
  * the corank c = mu - rk J of the Jacobian of the incidence equations w_i . b_j = 1 (i in F_j) at the
    0/1 realization, translated so that the barycentre of the vertices is the origin (a point of R0);
    rk J over GF(1000003) (a lower bound for the rank over QQ, so mu - rk_p J is an upper bound for c),
    and over QQ (exact) where the table says "corank exact" (Pi_0, crown with 6 elements), or for all rows
    with the option "exact";
  * the lower bound d(d+2) - NG of Proposition 6.1 (eq-maxwell) and the local dimension NG + c = d(d+2).

Usage: python3 order_table.py [exact]
"""
import sys, time, itertools
from sage.all import QQ, GF, Polyhedron, matrix, vector, prod

P = 1000003
ROWS = [("Z(1,1,1,1)", (1, 1, 1, 1), False), ("Pi_0 = Z(2,1,1,2)", (2, 1, 1, 2), True),
        ("crown Z(1^6)", (1,) * 6, True), ("crown Z(1^8)", (1,) * 8, False)]


def cycle_poset(runs):
    """extremal elements z_i = i (even: minimal, odd: maximal); run e has runs[e] cover relations between
    z_e and z_{e+1}, ascending from the end with even index.  Returns (d, covers, run of each cover)."""
    m2 = len(runs); n = m2; covers, run_of = [], []
    for e in range(m2):
        lo, hi = (e, (e + 1) % m2) if e % 2 == 0 else ((e + 1) % m2, e)
        chain = [lo] + list(range(n, n + runs[e] - 1)) + [hi]; n += runs[e] - 1
        for a, b in zip(chain, chain[1:]): covers.append((a, b)); run_of.append(e)
    return n, covers, run_of


def sigma(runs):
    m2 = len(runs); tot = 0
    for r in range(1, m2 // 2 + 1):
        for S in itertools.combinations(range(m2), r):
            if any((b - a) % m2 in (1, m2 - 1) for a, b in itertools.combinations(S, 2)): continue
            # z_i lies on the runs i-1 and i
            tot += len(S) * prod(runs[e] for e in range(m2) if e not in S and (e + 1) % m2 not in S)
    return tot


def row(name, runs, exact):
    t0 = time.time()
    d, covers, run_of = cycle_poset(runs); k = len(runs) // 2
    H = []
    for a, b in covers:
        r = [0] * (d + 1); r[1 + b] = 1; r[1 + a] = -1; H.append(r)
    for i in range(2 * k):
        r = [0] * (d + 1)
        if i % 2 == 0: r[1 + i] = 1
        else: r[0] = 1; r[1 + i] = -1
        H.append(r)
    Pol = Polyhedron(ieqs=H, base_ring=QQ)
    m = len(H)
    assert Pol.is_compact() and Pol.dim() == d and Pol.n_inequalities() == m == d + 2 * k
    fv = tuple(Pol.f_vector()[1:-1])
    verts = [vector(QQ, v) for v in Pol.vertices_list()]; n = len(verts)
    c = sum(verts) / n
    W = [v - c for v in verts]; B = []
    for h in H:
        s = h[0] + vector(QQ, h[1:]) * c; assert s > 0
        B.append(-vector(QQ, h[1:]) / s)                  # w . b = 1  <=>  h0 + h . (w + c) = 0
    inc = [(i, j) for i in range(n) for j in range(m) if W[i] * B[j] == 1]
    assert all(W[i] * B[j] < 1 for i in range(n) for j in range(m) if (i, j) not in inc)
    mu = len(inc); NG = d * (n + m) - mu
    def jac(F):
        ent = {}
        for r_, (i, j) in enumerate(inc):
            for a in range(d):
                if B[j][a] != 0: ent[(r_, d * i + a)] = F(B[j][a])
                if W[i][a] != 0: ent[(r_, d * n + d * j + a)] = F(W[i][a])
        return matrix(F, mu, d * (n + m), ent, sparse=True)
    rkp = jac(GF(P)).rank()
    rkq = jac(QQ).rank() if exact else None
    sg = sigma(runs)
    print("%s: d = %d, k = %d, f-vector %s, n = %d vertices, m = %d facets, mu = %d incidences"
          % (name, d, k, fv, n, m, mu))
    print("   NG = d(n+m) - mu = %d;  sigma = %d;  NG - d(d+2) = %d,  2d(k-1) - sigma = %d:  formula %s"
          % (NG, sg, NG - d * (d + 2), 2 * d * (k - 1) - sg, NG - d * (d + 2) == 2 * d * (k - 1) - sg))
    print("   corank mod %d: mu - rk_p J = %d (upper bound for c);  lower bound d(d+2) - NG = %d" % (P, mu - rkp, d * (d + 2) - NG))
    if exact: print("   corank over QQ (exact): c = %d" % (mu - rkq))
    cc = mu - (rkq if exact else rkp)
    print("   => c = %d (%s); local dimension NG + c = %d, d(d+2) = %d   (%.1f s)"
          % (cc, "exact" if exact else "upper bound = lower bound" if mu - rkp == d * (d + 2) - NG else "UPPER BOUND ONLY",
             NG + cc, d * (d + 2), time.time() - t0), flush=True)


if __name__ == '__main__':
    allexact = 'exact' in sys.argv[1:]
    for name, runs, exact in ROWS:
        row(name, runs, exact or allexact)
    # the crown with ten elements: only the formula of Proposition 6.1
    d, sg = 10, sigma((1,) * 10)
    print("crown Z(1^10): sigma = %d, NG = d(d+2) + 2d(k-1) - sigma = %d, d(d+2) = %d" % (sg, d * (d + 2) + 2 * d * 4 - sg, d * (d + 2)))
