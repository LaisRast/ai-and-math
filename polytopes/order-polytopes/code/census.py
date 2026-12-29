"""
Census proposition (Proposition 8.1), the "not projectively unique" half: certificates.

For every poset with N elements and width >= 3 (numbered as in data/posets.pkl): search for an exact
rational realization of O(P) (same labelled vertex-facet incidences) whose slack matrix has a 2x2 submatrix
with four non-zero entries and non-zero determinant.  Since O(P) is 2-level (0/1 slack matrix), such a
realization is not projectively equivalent to O(P) under any relabelling: a proof that O(P) is not
projectively unique, also in the unlabelled sense of [BGT22].

Moves (only a heuristic to FIND the certificate; the certificate is then verified from scratch, from H2
alone, by lib.verify_realization: the cone {x : H2 x >= 0} is computed exactly and must have the labelled
face lattice of O(P)):
  F: replace one facet vector h_j by h_j + eps*w, w in L_j = {h : h.v = 0 for the vertices v of F_j that are
     determined by the other facets through v}   ("tilting a single facet")
  V: replace one vertex v_i by v_i + eps*w (never needed in the runs in this folder: all certificates are F).
Text: certificates for all posets of width >= 3 with <= 7 elements except Pi_0, its dual, the crown (n = 6),
25 posets with n = 7, and the poset 2+3+2 = {0,1} < {2,3,4} < {5,6} (n = 7, number 351; see certificate_2_3_2.py).

Usage: python3 census.py N [first last]     (posets first..last-1 of the list; writes
       data/census_N.pkl or data/census_N_first_last.pkl: index -> certificate, None if none was found)
The random choices use random.Random(2026) from the start of each run, so a run over a range gives
the same certificates whenever it is started with the same range (run_all.sh uses seven ranges for n = 7).
"""
import sys, os, time, pickle, random
from lib import *

EPS = [QQ(1) / 5, QQ(1) / 17, QQ(1) / 101, QQ(-1) / 7, QQ(-1) / 53]


def try_moves(n, covers, rng, ntr=6, EPS=EPS):
    facets, H, V, filters = order_polytope(n, covers)
    cof = cofacets(H, V)
    m, N = H.nrows(), V.nrows()
    onF = [[i for i in range(N) if j not in cof[i]] for j in range(m)]
    thru = [[j for j in range(m) if j not in cof[i]] for i in range(N)]
    # facet moves
    for j in range(m):
        det = [i for i in onF[j] if H.matrix_from_rows([f for f in thru[i] if f != j]).rank() == n]
        L = (V.matrix_from_rows(det).right_kernel() if det else (QQ ** (n + 1)))
        if L.dimension() < 2: continue
        for trial in range(ntr):
            w = sum(rng.randint(-3, 3) * b for b in L.basis())
            if w == 0: continue
            for eps in EPS:
                H2 = matrix(QQ, H); H2.set_row(j, H.row(j) + eps * w)
                V2 = realization_from_H(H2, cof)
                if V2 is None: continue
                mn = nonunit_minor(V2 * H2.transpose())
                if mn is not None: return ('F', j, H2, V2, mn)
    # vertex moves
    for i in range(N):
        sp = [j for j in thru[i] if V.matrix_from_rows([v for v in onF[j] if v != i]).rank() == n]
        L = (H.matrix_from_rows(sp).right_kernel() if sp else (QQ ** (n + 1)))
        if L.dimension() < 2: continue
        for trial in range(ntr):
            w = sum(rng.randint(-3, 3) * b for b in L.basis())
            if w == 0: continue
            for eps in EPS:
                V2 = matrix(QQ, V); V2.set_row(i, V.row(i) + eps * w)
                H2 = realization_from_V(V2, cof, m)
                if H2 is None: continue
                mn = nonunit_minor(V2 * H2.transpose())
                if mn is not None: return ('V', i, H2, V2, mn)
    return None


if __name__ == '__main__':
    n = int(sys.argv[1])
    A = load_posets()[n]
    lo, hi = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, len(A))
    rng = random.Random(2026)
    out = {}; t0 = time.time(); cnt = {'F': 0, 'V': 0, 'none': 0, 'w2': 0}
    for idx in range(lo, min(hi, len(A))):
        P = A[idx]
        if width(*P) <= 2: cnt['w2'] += 1; continue
        r = try_moves(P[0], P[1], rng)
        if r is None:
            cnt['none'] += 1; out[idx] = None
            print("NO CERTIFICATE:", idx, P[1], flush=True)
        else:
            kind, which, H2, V2, mn = r
            facets, H, V, filters = order_polytope(*P)
            assert verify_realization(H2, V2, cofacets(H, V))        # independent re-verification
            S2 = V2 * H2.transpose(); i1, i2, j1, j2 = mn
            assert all(S2[a, b] > 0 for a in (i1, i2) for b in (j1, j2)) and S2[i1, j1] * S2[i2, j2] != S2[i1, j2] * S2[i2, j1]
            cnt[kind] += 1; out[idx] = (kind, which, [list(r_) for r_ in H2.rows()], mn)
    print("n = %d, posets %d..%d: width<=2: %d; certificates by facet move: %d, by vertex move: %d; none: %d   (%.1f s)"
          % (n, lo, hi, cnt['w2'], cnt['F'], cnt['V'], cnt['none'], time.time() - t0))
    tag = '' if len(sys.argv) <= 3 else '_%d_%d' % (lo, hi)
    pickle.dump(out, open(os.path.join(DATA, 'census_%d%s.pkl' % (n, tag)), 'wb'))
