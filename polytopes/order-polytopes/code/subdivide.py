"""
Section "Attaching chains" (Section 7): projective uniqueness versus subdividing an edge of the
Hasse diagram of P-hat.

  python3 subdivide.py example
      The poset 0<2, 0<3, 1<2 (ranked, width 2; projectively unique by [BGT22, Thm 5.4]; here also proved by
      unique_slack.prove_unique) with the cover 0<2 subdivided by a new element z = 4: the result has the
      antichain {z, 1, 3}, and a certificate (census.try_moves, verified from scratch as in census.py)
      shows that its order polytope is not projectively unique.
  python3 subdivide.py status N      (N = 1..7)  status of every poset with N elements, written to
      data/status_N.pkl:  'not PU' if census.py found a certificate (or for 2+3+2, certificate_2_3_2.py);
      'PU' if unique_slack.prove_unique proves every ordinal piece (pieces between elements comparable to
      all others; a pyramid or ordinal sum over projectively unique pieces is projectively unique);
      'PU (graphic)' if not, but the order polytope is graphic (graphic.graphic_test), hence projectively
      unique [GMTW20, Thm 4.4];  '?' otherwise.  Needs census.py N for N >= 3.
  python3 subdivide.py compare
      For all posets P with <= 6 elements and all edges e of P-hat: status of P against status of the
      subdivision P_e.  The text: a poset whose order polytope is not projectively unique never gave a
      projectively unique one, i.e. no pair (not PU, PU); this agrees with Proposition 7.2 (no pair contradicts it; a
      contradiction would be P_e projectively unique, P not).
"""
import sys, os, pickle, random
from lib import *
from unique_slack import prove_unique
from census import try_moves
import graphic


def pu_exact(n, covers):
    """True if every ordinal piece is proved projectively unique by prove_unique; None if undecided"""
    ncut, pcs = pieces(n, covers)
    for (m, cov) in pcs:
        if m <= 1: continue
        ok, info = prove_unique(m, cov)
        if ok is not True: return None
    return True


def is_graphic(n, covers):
    filt, facets, S = graphic.order_slack(n, covers)
    res, info = graphic.graphic_test(S)
    if res is None: res, info = graphic.graphic_test(S, full=True)
    return res is True


P232 = (7, [(a, b) for a in (0, 1) for b in (2, 3, 4)] + [(a, b) for a in (2, 3, 4) for b in (5, 6)])

if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'example':
        P = (4, [(0, 2), (0, 3), (1, 2)])
        from sage.all import Poset
        SP = Poset((list(range(4)), P[1]), cover_relations=True)
        print("P = 0<2, 0<3, 1<2: width %d, ranked %s; prove_unique: %s; graphic: %s"
              % (width(*P), SP.is_ranked(), prove_unique(*P)[0], is_graphic(*P)))
        Q = (5, [(0, 4), (4, 2), (0, 3), (1, 2)])
        assert any(same_poset(Q, R) for e, R in subdivisions(*P) if e == ('cov', 0, 2))
        lt = closure(*Q)
        anti = all(not lt[x][y] for x in (4, 1, 3) for y in (4, 1, 3))
        print("P_e (0<2 subdivided by z = 4): covers %s, width %d, {z, 1, 3} antichain: %s" % (Q[1], width(*Q), anti))
        r = try_moves(Q[0], Q[1], random.Random(2026))
        assert r is not None
        kind, which, H2, V2, mn = r
        facets, H, V, filters = order_polytope(*Q)
        ok = verify_realization(H2, V2, cofacets(H, V))
        S2 = V2 * H2.transpose(); i1, i2, j1, j2 = mn
        ok = ok and all(S2[x, y] > 0 for x in (i1, i2) for y in (j1, j2)) and S2[i1, j1] * S2[i2, j2] != S2[i1, j2] * S2[i2, j1]
        print("certificate (move %s %s): realization verified, slack minor [[%s, %s], [%s, %s]]: %s -> O(P_e) not projectively unique"
              % (kind, which, S2[i1, j1], S2[i1, j2], S2[i2, j1], S2[i2, j2], ok))
    elif a[0] == 'status':
        n = int(a[1]); A = load_posets()
        res = load_census(n) if n >= 3 else {}
        assert len(res) == sum(1 for P in A[n] if width(*P) >= 3), "run census.py %d first" % n
        st = {}; cnt = {}
        for idx, P in enumerate(A[n]):
            key = canon(n, closure(*P))
            if res.get(idx) is not None: s = 'not PU'
            elif same_poset(P, P232): s = 'not PU'
            elif pu_exact(*P): s = 'PU'
            elif is_graphic(*P): s = 'PU (graphic)'
            else: s = '?'
            st[key] = (s, width(*P), P); c = (s, 'width <= 2' if width(*P) <= 2 else 'width >= 3'); cnt[c] = cnt.get(c, 0) + 1
            if s == '?': print("undecided:", idx, P[1], flush=True)
        print("n = %d: (status, width) -> number of posets:" % n, sorted(cnt.items()))
        pickle.dump(st, open(os.path.join(DATA, 'status_%d.pkl' % n), 'wb'))
    elif a[0] == 'compare':
        A = load_posets()
        ST = {n: pickle.load(open(os.path.join(DATA, 'status_%d.pkl' % n), 'rb')) for n in range(1, 8)}
        tab = {}; shown = {}
        simple = lambda s: 'PU' if s.startswith('PU') else s
        for n in range(1, 7):
            for P in A[n]:
                s = simple(ST[n][canon(n, closure(*P))][0])
                for e, Q in subdivisions(*P):
                    s2 = simple(ST[n + 1][canon(n + 1, closure(*Q))][0])
                    tab[(s, s2)] = tab.get((s, s2), 0) + 1
                    if s != s2 and shown.get((s, s2), 0) < 3:
                        shown[(s, s2)] = shown.get((s, s2), 0) + 1; print("  example", (s, s2), P[1], "subdivide", e)
        print("(status of P, status of P_e) -> number of pairs (P, edge e of P-hat), P with <= 6 elements:")
        for k in sorted(tab): print("   ", k, tab[k])
        print("pairs (not PU, PU): %d;  undecided statuses: %d" % (tab.get(('not PU', 'PU'), 0), sum(v for k, v in tab.items() if '?' in k)))
