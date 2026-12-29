"""
Census proposition (Proposition 8.1), the "projectively unique" half, and the description of the 25 posets.

prove_unique(n, covers): exact proof of projective uniqueness of O(P) by solving the slack equations.
A realization has a slack matrix S' > 0 on the support of S (the 0/1 slack matrix) with S' K' = 0, K' an
m x k matrix of rank k (k = m - d - 1; K' is the Gale transform of the facet vectors).  Normalization: a
vertex with k+1 non-incidences (frame cofacet C0) gives K'[C0] = e_1, .., e_k, -(1,..,1).  Then the facets
outside C0 are treated one at a time: for facet j choose a vertex v(j) whose non-incident facets are j and
facets treated before; the row of S' at v(j), scaled to have entry 1 at j, gives
K'_j = - sum_{i in cof(v(j)) - j} s_i K'_i with new unknowns s_i > 0.  So K' is a polynomial matrix in
parameters (all positive on realizations).  Every other vertex with at most k non-incidences gives the
equations "all maximal minors of K'[cof(v)] vanish" (weaker than the existence of a positive row of S', so
the claim proved is stronger).  If the ideal of these minors, saturated by the parameters, is the maximal
ideal of one rational point with positive coordinates (a Groebner basis computation: dimension 0, vector
space dimension 1), every realization has K' = D G T with D > 0, hence slack matrix D1 S D2: O(P) is
projectively unique.  The method needs a vertex with k+1 non-incident facets, so it does not apply to
pyramids (for these the base is proved instead).

Usage:
  python3 unique_slack.py census N    N = 6 or 7: every poset of width >= 3 without certificate (census.py
        N, certificate_2_3_2.py) is proved projectively unique (non-pyramids directly, pyramids through their base);
        and the description in Section 8: how many are pyramids, how many are covered by Theorem 1.1 and
        Corollary 7.1 (cycle posets with chains attached at the extremal elements; computed in two ways),
        the classes up to duality, X_1, X_2, and the posets that do not arise from a smaller poset by
        subdividing an edge of the extended Hasse diagram or adding a minimum or maximum (Question 8.2).
  python3 unique_slack.py pi0 | crown | C p q r s | runs l1,l2,... | covers "0<1,0<2,..."   one poset
  python3 unique_slack.py family PMAX     the cycle posets C(p,q,r,s) = Z(p+1,r+1,s+1,q+1), p,q,r,s <= PMAX
"""
import sys, time, itertools
from lib import *
from sage.all import PolynomialRing, ideal


MINSIZE = 0   # use only cofacets of at least this size for the minor equations (0: all)

def prove_unique(n, covers, frame_index=0):
    t0 = time.time()
    facets, H, V, filters = order_polytope(n, covers)
    cof = cofacets(H, V); m = H.nrows(); k = m - n - 1
    G = gale(H); assert G.ncols() == k and G.rank() == k
    assert (V * H.transpose()).rank() == n + 1
    frames = sorted(sorted(c) for c in cof if len(c) == k + 1)
    if not frames: return None, "no cofacet of size k+1"
    C0 = frames[frame_index % len(frames)]
    # order of treatment
    done = set(C0); plan = []
    while len(done) < m:
        cands = [c for c in cof if len(c - done) == 1]
        if not cands: return None, "no elimination order"
        c = min(cands, key=lambda c: (len(c), sorted(c)))
        j = list(c - done)[0]; plan.append((j, c)); done.add(j)
    npar = sum(len(c) - 2 for j, c in plan)
    R = PolynomialRing(QQ, ['s%d' % i for i in range(max(npar, 2))], order='degrevlex'); sv = list(R.gens()); pos = 0
    K = {}
    for t, j in enumerate(C0):
        K[j] = vector(R, [1 if u == t else 0 for u in range(k)]) if t < k else vector(R, [-1] * k)
    for j, c in plan:
        others = sorted(c - {j})
        coef = [R(1)] + sv[pos:pos + len(others) - 1]; pos += len(others) - 1
        K[j] = -sum(a * K[i] for a, i in zip(coef, others))
    assert pos == npar
    planned = set(c for j, c in plan) | {frozenset(C0)}
    eqs = []; nused = 0
    for c in cof:
        if c in planned or len(c) > k or len(c) < MINSIZE: continue
        nused += 1
        M = matrix(R, [K[j] for j in sorted(c)])
        eqs += [d for d in M.minors(len(c)) if d != 0]
    info = dict(n=n, m=m, k=k, vertices=len(cof), params=npar, minor_cofacets=nused, eqs=len(eqs))
    if npar == 0:
        ok = all(e == 0 for e in eqs); pt = {}
        info['vdim'] = 1 if ok else 0
        if not ok: return False, info
    else:
        # J = ideal of the minors; we need sat(J) = J : (product of parameters)^infinity.
        # Step 1: J1 = ideal of the minors with their monomial factors removed, J <= J1 <= sat(J).  If J1 is the
        # maximal ideal of a point with nonzero coordinates, then sat(J) = J1 (the point is a zero of J in the torus,
        # so sat(J) is a proper ideal containing a maximal ideal).  Step 2 (only if needed): saturate J1.
        def strip(f):
            g = R(f.monomials()[0])
            for mon in f.monomials(): g = g.gcd(mon)
            return f // g
        J = ideal(R, [strip(e) for e in eqs]) if eqs else ideal(R, [R(0)])
        info['dim'] = J.dimension(); info['saturation_needed'] = False
        if info['dim'] != 0 or J.vector_space_dimension() != 1 or not all(J.variety()[0][v] != 0 for v in sv[:npar]):
            info['saturation_needed'] = True
            for v in sv[:npar]:
                J = J.saturation(v)[0]
            info['dim'] = J.dimension()
        if info['dim'] != 0: return False, info
        info['vdim'] = J.vector_space_dimension()
        if info['vdim'] != 1: return False, info
        pt = J.variety()[0]
        if not all(pt[v] > 0 for v in sv[:npar]): info['positive'] = False; return False, info
    Kpt = matrix(QQ, [[x.subs(pt) if pt else x for x in K[j]] for j in range(m)])
    Gn = G.matrix_from_rows(C0[:k]); lam = Gn.solve_left(G.row(C0[k])); assert all(l < 0 for l in lam)
    GA = G * Gn.inverse() * matrix.diagonal(QQ, [-1 / l for l in lam])
    same = all(matrix(QQ, [GA.row(j), Kpt.row(j)]).rank() == 1 and GA.row(j) * Kpt.row(j) > 0 for j in range(m))
    info.update(equals_standard=same, time=round(time.time() - t0, 2))
    return same, info



X1 = (7, [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5), (3, 6), (4, 6)])
X2 = (7, [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 5), (3, 6), (4, 5), (4, 6)])
P0 = (6, [(0, 1), (0, 2), (1, 4), (2, 5), (3, 4), (3, 5)])
CROWN6 = (6, [(0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5)])
NAMES = [('Pi_0', P0), ('Pi_0 dual', dual(*P0)), ('crown', CROWN6), ('X_1', X1), ('X_1 dual', dual(*X1)),
         ('X_2', X2), ('X_2 dual', dual(*X2))]


def name_of(P):
    return ' '.join(nm for nm, Q in NAMES if Q[0] == P[0] and same_poset(P, Q))


def cycles_with_chains(N):
    """canonical forms of all cycle posets Z(l) (k >= 2) with chains attached below minimal and above
    maximal extremal elements, with N elements in all (direct construction, independent of
    lib.crown_subdivision)"""
    keys = set()
    for k in range(2, N // 2 + 1):
        for r in range(2 * k, N + 1):
            for runs in itertools.product(range(1, r + 1), repeat=2 * k):
                if sum(runs) != r: continue
                n0, cov0 = cycle_poset(runs)
                for att in itertools.product(range(N - r + 1), repeat=2 * k):
                    if sum(att) != N - r: continue
                    cov = list(cov0); nxt = n0
                    for i, a in enumerate(att):
                        prev = i
                        for _ in range(a):
                            cov.append((nxt, prev) if i % 2 == 0 else (prev, nxt)); prev = nxt; nxt += 1
                    keys.add(canon(N, closure(N, cov)))
    return keys


def by_operation(n, covers):
    """does P arise from two smaller posets A, B by one of the operations of [BGT22, Def. 4.1, 4.7]:
    'join' (an element * with A < * < B), 'ordinal sum' (A < B), 'partial ordinal sum' (a maximal in A lies below
    all of B, b minimal in B lies above all of A, and no other relations between A and B except those that follow)?
    Brute force over all divisions of the elements; returns a description or None."""
    lt = closure(n, covers)
    if any(all(y == x or lt[x][y] or lt[y][x] for y in range(n)) for x in range(n)): return 'join'
    for mask in range(1, (1 << n) - 1):
        A = [x for x in range(n) if mask >> x & 1]; B = [x for x in range(n) if not mask >> x & 1]
        if any(lt[y][x] for x in A for y in B): continue
        if all(lt[x][y] for x in A for y in B): return 'ordinal sum'
        for a in A:
            if any(lt[a][x] for x in A): continue
            for b in B:
                if any(lt[y][b] for y in B): continue
                if all(lt[x][y] == (x == a or lt[x][a] or y == b or lt[b][y]) for x in A for y in B):
                    return 'partial ordinal sum'
    return None


def census(N):
    A = load_posets()[N]
    res = load_census(N)
    assert len(res) == sum(1 for P in A if width(*P) >= 3), "run census.py %d first" % N
    none = sorted(i for i, r in res.items() if r is None)
    special = [i for i in none if same_poset(A[i], (7, [(a, b) for a in (0, 1) for b in (2, 3, 4)] + [(a, b) for a in (2, 3, 4) for b in (5, 6)]))]
    remaining = [i for i in none if i not in special]
    print("n = %d: %d posets of width >= 3; certificate by census.py: %d; without: %d (of these %d is 2+3+2, see certificate_2_3_2.py)"
          % (N, len(res), len(res) - len(none), len(none), len(special)), flush=True)
    cwc = cycles_with_chains(N)
    pu = []; t0 = time.time()
    for i in remaining:
        P = A[i]; w = width(*P); pyr = is_pyramid(*P)
        if not pyr:
            ok, info = prove_unique(*P)
            how = "direct: %s (k = %s, parameters %s, vdim %s)" % (ok, info.get('k'), info.get('params'), info.get('vdim'))
        else:
            ncut, pcs = pieces(*P)
            oks = [prove_unique(*Q)[0] for Q in pcs if Q[0] > 1]
            ok = all(o is True for o in oks)
            base = [name_of(Q) or str(Q) for Q in pcs if Q[0] > 1]
            how = "pyramid over %s: base proved %s" % (', '.join(base), ok)
        k = crown_subdivision(*P); cyc = is_cycle_poset(*P)
        inC = canon(N, closure(*P)) in cwc
        assert (k is not None) == inC and not (pyr and inC)
        arise = arises_from_smaller(*P)
        pu.append(dict(idx=i, P=P, ok=ok, width=w, pyramid=pyr, cyclechains=inC, k=k, cycle=cyc, arise=arise))
        print("#%d %s  width %d  %s%s%s%s  %s" % (i, P[1], w, how,
              "; cycle poset" if cyc else "", "; cycle poset with chains, crown k = %d" % k if (k and not cyc) else "",
              "; " + name_of(P) if name_of(P) else "", "; arises from smaller: %s" % (arise,) if arise else "; IRREDUCIBLE"), flush=True)
    print("proved projectively unique: %d of %d   (%.1f s)" % (sum(1 for r in pu if r['ok'] is True), len(pu), time.time() - t0))
    print("widths:", sorted(set(r['width'] for r in pu)))
    print("pyramids: %d; not pyramids: %d (proved directly: %d)" % (sum(r['pyramid'] for r in pu), sum(not r['pyramid'] for r in pu),
          sum(1 for r in pu if not r['pyramid'] and r['ok'] is True)))
    print("cycle posets with chains attached (Theorem 1.1, Corollary 7.1): %d, of them cycle posets: %d; "
          "all such posets with %d elements of width >= 3: %d"
          % (sum(r['cyclechains'] for r in pu), sum(r['cycle'] for r in pu), N,
             sum(1 for key in cwc if width(N, covers_of(N, [[(a, b) in key for b in range(N)] for a in range(N)])) >= 3)))
    print("not pyramid and not covered by Theorem 1.1 / Corollary 7.1 (rest on the computation alone): %d"
          % sum(1 for r in pu if not r['pyramid'] and not r['cyclechains']))
    # classes up to duality
    classes = []
    for r in pu:
        for c in classes:
            if same_poset(r['P'], c[0]['P']) or same_poset(dual(*r['P']), c[0]['P']): c.append(r); break
        else: classes.append([r])
    def kind(r):
        if r['pyramid']: return 'pyramid'
        if r['cyclechains']: return 'cycle poset with chains' + (' (cycle poset)' if r['cycle'] else '')
        if r['arise'] and r['arise'][0] == 'subdivision':
            Q = delete(N, r['P'][1], r['arise'][1])
            return 'subdivision of a poset with %d elements and width %d' % (Q[0], width(*Q))
        return 'irreducible'
    print("classes up to duality: %d" % len(classes))
    from collections import Counter
    print("   ", dict(Counter(kind(c[0]) for c in classes)))
    for c in classes:
        r = c[0]; nm = name_of(r['P'])
        print("    %s  [%d poset(s)]  %s%s" % (r['P'][1], len(c), kind(r), ("  = " + nm) if nm else ""))
    irr = [r for r in pu if not r['arise']]
    print("projectively unique, width >= 3, not from a smaller poset by subdividing an edge or adding a min/max: %d: %s"
          % (len(irr), ', '.join(name_of(r['P']) or str(r['P'][1]) for r in irr)))
    print("   of these, obtained by a join, an ordinal sum or a partial ordinal sum [BGT22, Def. 4.1, 4.7]:",
          [(name_of(r['P']), by_operation(*r['P'])) for r in irr if by_operation(*r['P'])] or "none")
    # controls: 2+2 (the crown with 4 elements) is an ordinal sum, the zigzag 0<2, 0<3, 1<2 is a partial ordinal sum
    assert by_operation(4, [(0, 2), (0, 3), (1, 2), (1, 3)]) == 'ordinal sum'
    assert by_operation(4, [(0, 2), (0, 3), (1, 2)]) == 'partial ordinal sum'
    for nm, Q in NAMES:
        if Q[0] == N:
            ncyc = len(Q[1]) - Q[0] + 1    # Hasse diagram connected: cycle rank = edges - vertices + 1
            print("   %s: Hasse diagram has %d edges, cycle rank %d; arises from smaller: %s" % (nm, len(Q[1]), ncyc, arises_from_smaller(*Q)))
    if N == 7:
        X1c = (7, CROWN6[1] + [(3, 6), (4, 6)])
        print("X_1 = crown with one element above the maximal elements 3, 4:", same_poset(X1, X1c))


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'census':
        census(int(a[1])); sys.exit()
    if a[0] == 'family':
        M = int(a[1]); lo, hi = (int(a[2]), int(a[3])) if len(a) > 3 else (0, 10 ** 9)
        t0 = time.time(); cnt = 0; good = 0
        for idx, (p, q, r, s) in enumerate(itertools.product(range(M + 1), repeat=4)):
            if not (lo <= idx < hi): continue
            ok, info = prove_unique(*C(p, q, r, s)); cnt += 1; good += bool(ok)
            if not ok or (p, q, r, s) in ((0,0,0,0), (1,1,0,0), (1,1,1,1), (2,2,2,2), (2,1,0,2)): print((p, q, r, s), ok, info, flush=True)
        print("cases %d, unique point in %d   (%.1f s)" % (cnt, good, time.time() - t0))
        sys.exit()
    if a[0] == "pi0": P = P0
    elif a[0] == 'crown': P = CROWN6
    elif a[0] == 'C': P = C(*map(int, a[1:5]))
    elif a[0] == 'runs': P = cycle_poset(tuple(map(int, a[1].split(','))))
    elif a[0] == 'covers':
        cov = [tuple(map(int, c.split('<'))) for c in a[1].split(',')]; P = (1 + max(max(c) for c in cov), cov)
    print(P); print(prove_unique(P[0], P[1]))
