"""
stresses_check.py -- independent re-implementation (shares no code with stresses_db.py and
stress_map_rank.py; hull and combinatorics in pure Python from recheck_lib.py, Sage matrices only
for linear algebra) of the claims of Section 6, paragraph after Conjecture 6.4:
  * the 2004 realizations with c >= 1: 1956 with c = 1, 48 with c = 2, 2c <= g_2 always;
  * s(., A) : Omega(P) -> S(P) is injective for a random integer skew matrix A at all 2004.
It implements the stress map
    s(omega, A) = sum_j L_j(omega_.j, A H_j),   t_omega = s(omega, .) : Lambda^2 R^5 -> S,
exact over QQ.

  python3 stresses_check.py small [STEP OFF]         the 126 obstructed types with <= 9 vertices
                                                     (data/02b-leftovers.tsv, corank > 0; coordinates
                                                     from Firsching's files)
  python3 stresses_check.py hunt STEP OFF [MAXSEC]   rows OFF, OFF+STEP, ... of data/08-count-hunt.tsv.xz,
                                                     stops after MAXSEC seconds (default 100)
  python3 stresses_check.py pencil                   the corank-2 rows of the hunt file: minimal rank of
                                                     t_omega over the whole pencil of stresses

For every realization: c, g_2; the 10 x #bars matrix T_omega of t_omega for a basis of C (the script
asserts that every s(omega, e_a ^ e_b) is a stress of the framework, that L_j is unique, and
that the coefficient of s(omega, V_p ^ V_k) on the bar pk is 0); then
  rank T_omega;  injectivity of omega -> s(omega, A) for one random A (line "inj_one_A: True");
  of omega -> t_omega | R^5 ^ X (X random);  | Lambda^2(random 3-space);  | R^5 ^ V_q for every vertex q.
Random integers in [-60, 60], seed = row number.  A line "!!! g2 < 2" would report c >= 1 with
g_2 < 2 (Question 6.5); there is none.

Expected output (tab separated counts):
  small:          realizations 126, corank 1 126, inj_one_A: True 126, g2 = 2..7 as in stresses_db.py (a)
  hunt 1 0 10000: realizations 1878, corank 1 1830, corank 2 48, inj_one_A: True 1878
  (together 2004 = 1956 + 48; the (g2, c) table equals that of stresses_db.py)
Runtime: small about 5 seconds; hunt 1 0 10000 about 1 minute (single thread).
"""
import lzma
import sys, os, time, random
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from recheck_lib import *
from paths import data_file, firsching_file
from sage.all import QQ, matrix, vector
PAIRS = [(a, b) for a in range(5) for b in range(a + 1, 5)]
PENCIL = False


def wedge_coeffs(X, Y):
    return [X[a] * Y[b] - X[b] * Y[a] for a, b in PAIRS]


def analyse(points, seed):
    rng = random.Random(seed)
    P = homog(points)
    fac, nor = hull(P)
    n, m = len(P), len(fac)
    C = Comb(n, fac)
    assert C.sane()
    # bars: edges and the diagonals of the fan triangulation from the smallest vertex of each 2-face
    bars = set(C.edges)
    for G in C.twofaces:
        if len(G) > 3:
            cyc = C.cycle(G)
            a = min(cyc)
            k = cyc.index(a)
            cyc = cyc[k:] + cyc[:k]
            for b in cyc[2:-1]:
                bars.add((min(a, b), max(a, b)))
    bars = sorted(bars)
    bidx = {e: t for t, e in enumerate(bars)}
    nb = len(bars)
    assert nb - 4 * n + 10 == C.g2
    V = [vector(QQ, p) for p in P]
    H = [vector(QQ, h) for h in nor]
    # incidence stresses
    inc = [(i, j) for j in range(m) for i in fac[j]]
    rows = []
    for (i, j) in inc:
        r = [0] * (5 * (n + m))
        r[5 * i:5 * i + 5] = nor[j]
        r[5 * (n + j):5 * (n + j) + 5] = P[i]
        rows.append(r)
    J = matrix(QQ, rows)
    CB = J.left_kernel().basis_matrix()
    c = CB.nrows()
    # framework stresses (symmetric matrices on bars and diagonal with L V = 0)
    eq = matrix(QQ, 5 * n, nb + n)
    for t, (a, b) in enumerate(bars):
        for x in range(5):
            eq[5 * a + x, t] = P[b][x]
            eq[5 * b + x, t] = P[a][x]
    for i in range(n):
        for x in range(5):
            eq[5 * i + x, nb + i] = P[i][x]
    SB = eq.right_kernel().basis_matrix()
    g2 = SB.nrows()
    assert g2 == C.g2, (g2, C.g2)
    res = {'f': C.f, 'c': c, 'g2': g2}
    if c == 0:
        return res
    # facet systems
    fsys = []
    for j in range(m):
        F = list(fac[j])
        loc = {v: t for t, v in enumerate(F)}
        fb = [e for e in bars if e[0] in loc and e[1] in loc]
        K = matrix(QQ, 5 * len(F), len(fb) + len(F))
        for t, (a, b) in enumerate(fb):
            for x in range(5):
                K[5 * loc[a] + x, t] = P[b][x]
                K[5 * loc[b] + x, t] = P[a][x]
        for v in F:
            for x in range(5):
                K[5 * loc[v] + x, len(fb) + loc[v]] = P[v][x]
        assert K.rank() == K.ncols()          # uniqueness of L_j
        fsys.append((F, loc, fb, K))
    Ts = []
    for w in range(c):
        om = {inc[t]: CB[w, t] for t in range(len(inc))}
        T = matrix(QQ, 10, nb + n)
        for j in range(m):
            F, loc, fb, K = fsys[j]
            if all(om[(i, j)] == 0 for i in F):
                continue
            rhs = matrix(QQ, 5 * len(F), 10)
            for q, (a, b) in enumerate(PAIRS):
                # A = e_a ^ e_b : H -> H_b e_a - H_a e_b
                Z = [0] * 5
                Z[a] = H[j][b]
                Z[b] = -H[j][a]
                for v in F:
                    for x in range(5):
                        rhs[5 * loc[v] + x, q] = om[(v, j)] * Z[x]
            X = K.solve_right(rhs)
            for t, e in enumerate(fb):
                for q in range(10):
                    T[q, bidx[e]] += X[t, q]
            for v in F:
                for q in range(10):
                    T[q, nb + v] += X[len(fb) + loc[v], q]
        # every row of T is a stress of the framework
        assert (eq * T.transpose()).is_zero()
        Ts.append(T)
        # coefficient of s(omega, V_p ^ V_k) on the bar pk vanishes
        for (p, k) in bars:
            co = vector(QQ, wedge_coeffs(P[p], P[k]))
            assert (co * T)[bidx[(p, k)]] == 0
    res['ranks'] = [T.rank() for T in Ts]
    if c == 2 and PENCIL:
        # minimal rank of t_omega over the pencil omega = om_1 + l om_2 (and om_2), exactly:
        # coordinates of the rows of T in a basis of S, then gcds of the k x k minors in QQ[l]
        from sage.all import PolynomialRing, gcd as sgcd
        Rl = PolynomialRing(QQ, 'l')
        l = Rl.gen()
        Y = [SB.solve_left(T) for T in Ts]
        M = Y[0].change_ring(Rl) + l * Y[1].change_ring(Rl)
        gen = M.rank()
        special = []
        for k in range(1, gen + 1):
            g = sgcd(M.minors(k))
            nreal = len(g.roots(ring=__import__('sage.all').all.AA, multiplicities=False)) if g != 0 and g.degree() > 0 else 0
            special.append((k, g.degree() if g != 0 else -1, nreal))
        res['pencil'] = (gen, Y[1].rank(), special)
    res['rank_all'] = matrix(QQ, [sum((list(T[q]) for q in range(10)), []) for T in Ts]).rank()

    def inj(As):
        """rank of omega -> (s(omega, A))_{A in As}"""
        M = []
        for T in Ts:
            row = []
            for A in As:
                row += list(vector(QQ, A) * T)
            M.append(row)
        return matrix(QQ, M).rank() == c

    R = lambda: [rng.randint(-60, 60) for _ in range(5)]
    A1 = [rng.randint(-60, 60) for _ in range(10)]
    res['inj_one_A'] = inj([A1])
    X = R()
    E = [[1 if x == a else 0 for x in range(5)] for a in range(5)]
    res['inj_R5^X'] = inj([wedge_coeffs(E[a], X) for a in range(5)])
    X1, X2, X3 = R(), R(), R()
    res['inj_3space'] = inj([wedge_coeffs(X1, X2), wedge_coeffs(X1, X3), wedge_coeffs(X2, X3)])
    res['inj_every_Vq'] = all(inj([wedge_coeffs(E[a], P[q]) for a in range(5)]) for q in range(n))
    # for the record: is t_omega restricted to R^5 ^ V_q ever of rank 1 / what are the ranks
    return res


def rows_small():
    lines = {}
    with open(data_file('02b-leftovers.tsv')) as fh:
        head = fh.readline().rstrip('\n').split('\t')
        for line in fh:
            r = dict(zip(head, line.rstrip('\n').split('\t')))
            if r['corank'] != '0':
                lines.setdefault(int(r['n']), set()).add(int(r['line']))
    for n in sorted(lines):
        for ln, f, f03, pts in read_firsching(firsching_file(n)):
            if ln in lines[n]:
                yield '%d-%d' % (n, ln), parse_points(pts)


def rows_hunt(only2=False):
    with lzma.open(data_file("08-count-hunt.tsv.xz"), "rt") as fh:
        for idx, line in enumerate(fh):
            if only2 and 'corank=2' not in line:
                continue
            yield 'hunt-%d' % idx, line.rstrip('\n').split('\t')[-1]


if __name__ == '__main__':
    mode = sys.argv[1]
    step = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    off = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    maxsec = float(sys.argv[4]) if len(sys.argv) > 4 else 100
    t0 = time.time()
    cnt = Counter()
    last = None
    if mode == 'pencil':
        PENCIL = True
    for idx, (name, pts) in enumerate(rows_small() if mode == 'small' else rows_hunt(mode == 'pencil')):
        if idx < off or (idx - off) % step:
            continue
        if time.time() - t0 > maxsec:
            break
        if isinstance(pts, str):
            pts = parse_points(pts)
        r = analyse(pts, idx)
        last = idx
        cnt['realizations'] += 1
        cnt['corank %d' % r['c']] += 1
        cnt['g2 = %d, c = %d' % (r['g2'], r['c'])] += 1
        if r['c'] == 0:
            continue
        if r['c'] == 1:
            cnt['corank 1: rank t_omega = %d' % r['ranks'][0]] += 1
        else:
            cnt['corank %d: ranks of the basis stresses %s, rank of omega -> t_omega %d' % (r['c'], sorted(r['ranks']), r['rank_all'])] += 1
        if 'pencil' in r:
            gen, r2, special = r['pencil']
            # rank drops below k at a real l iff the gcd of the k x k minors has a real root
            drops = [k for (k, dg, nreal) in special if nreal > 0]
            minrank = min([gen, r2] + [k - 1 for k in drops])
            cnt['pencil: generic rank %d, minimal rank over all real omega != 0: %d' % (gen, minrank)] += 1
        for k in ('inj_one_A', 'inj_R5^X', 'inj_3space', 'inj_every_Vq'):
            cnt['%s: %s' % (k, r[k])] += 1
        if r['g2'] < 2:
            print('!!! g2 < 2 with c >= 1:', name, r)
    for k in sorted(cnt):
        print(k, cnt[k], sep='\t')
    print('last row', last, 'time %.0f' % (time.time() - t0))
