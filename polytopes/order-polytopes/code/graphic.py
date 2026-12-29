"""
Introduction (after Question 1.3): "the order polytopes of all cycle posets with at most 8 elements are
graphic".  One program only; not repeated independently (as the text says).

Graphic [GMTW20, Def. 4.3]: the slack ideal I_P (the (d+2)-minors of the symbolic slack matrix, saturated
by the product of the variables) equals the toric ideal T_P of the non-incidence graph.  Test used:
O(P) is 2-level (its slack matrix S is the 0/1 matrix filters x facets, entry 1 iff the vertex is not on
the facet), hence I_P is contained in T_P [GMTW20, Thm 3.10], and
    I_P graphic  <=>  T_P contained in I_P  <=>  the slice of the slack variety (the variables on a spanning
                      tree of the non-incidence graph set to 1) is the reduced point (1, ..., 1),
i.e. the slice ideal, saturated by all variables, is the maximal ideal of (1, ..., 1).
"fast" test: J0 = ideal of the (d+2)-minors that border one non-vanishing (d+1)-minor of S; J0 is contained
in the ideal J of all (d+2)-minors, so if the saturation of J0 is the ideal of the point, so is that of J
(J is proper: S itself has rank d+1).  If the fast test is inconclusive, "full" uses all (d+2)-minors.
"graphic" in the output always means: the saturated slice ideal was computed to be the ideal of the point.

Cycle posets Z(l_0, ..., l_{2k-1}), k >= 2 (the definition in the text), are listed up to rotation and
reflection of the run vector (rotation by an odd number of steps gives the dual poset, whose order polytope
is affinely equivalent).  The case k = 1 (one minimal and one maximal element), excluded in the text, is
listed separately.

Usage:
  python3 graphic.py cycles NMAX        all cycle posets with <= NMAX elements (the text: NMAX = 8)
  python3 graphic.py runs l1,l2,...     one cycle poset
  python3 graphic.py covers "0<1,0<2,..." [full]
  python3 graphic.py control            pyramid over the 3-cube (0<1, 0<2, 0<3): must NOT be graphic (full test)
"""
import sys, itertools, time
from sage.all import QQ, matrix, PolynomialRing, Poset


def order_slack(n, covers):
    """covers: list of (a, b) with a < b in the poset (cover relations); returns (filters, facets, S)"""
    le = [[i == j for j in range(n)] for i in range(n)]
    for a, b in covers: le[a][b] = True
    for k in range(n):
        for i in range(n):
            for j in range(n):
                if le[i][k] and le[k][j]: le[i][j] = True
    filt = []
    for bits in itertools.product((0, 1), repeat=n):
        if all(bits[j] or not bits[i] for i in range(n) for j in range(n) if le[i][j]): filt.append(bits)
    cov = [(a, b) for a in range(n) for b in range(n) if a != b and le[a][b] and not any(c not in (a, b) and le[a][c] and le[c][b] for c in range(n))]
    mins = [i for i in range(n) if not any(le[j][i] for j in range(n) if j != i)]
    maxs = [i for i in range(n) if not any(le[i][j] for j in range(n) if j != i)]
    facets = [('min', i) for i in mins] + [('cov',) + c for c in cov] + [('max', i) for i in maxs]
    def val(x, F):
        if F[0] == 'min': return x[F[1]]
        if F[0] == 'max': return 1 - x[F[1]]
        return x[F[2]] - x[F[1]]
    S = matrix(QQ, len(filt), len(facets), lambda i, j: val(filt[i], facets[j]))
    assert all(x in (0, 1) for x in S.list()) and S.rank() == n + 1
    return filt, facets, S

def width(n, covers):
    P = Poset((list(range(n)), covers), cover_relations=True); return P.width()

def spanning_tree(S):
    n, f = S.dimensions(); edges = [(i, j) for i in range(n) for j in range(f) if S[i, j] != 0]
    par = list(range(n + f))
    def find(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    tree = []
    for (i, j) in edges:
        a, b = find(i), find(n + j)
        if a != b: par[a] = b; tree.append((i, j))
    return edges, tree, len({find(a) for a in range(n + f)})

def graphic_test(S, full=False, verbose=False):
    """returns (True/False/None, info).  True: graphic.  False (only with full): not graphic.  None: fast test inconclusive."""
    n, f = S.dimensions(); r = S.rank()
    edges, tree, comps = spanning_tree(S); free = [e for e in edges if e not in tree]
    if not free: return True, "no free variable"
    names = ['x%d_%d' % e for e in free] + (['dummy'] if len(free) == 1 else [])
    R = PolynomialRing(QQ, names, order='degrevlex'); X = dict(zip(free, R.gens())); ts = set(tree)
    M = matrix(R, n, f, lambda i, j: X.get((i, j), R(1) if (i, j) in ts else R(0)))
    gens = set()
    if not full:
        rows0 = list(S.pivot_rows()); cols0 = list(S.matrix_from_rows(rows0).pivots())
        for i in range(n):
            if i in rows0: continue
            for j in range(f):
                if j in cols0: continue
                m = M.matrix_from_rows_and_columns(sorted(rows0 + [i]), sorted(cols0 + [j])).det()
                if m != 0: gens.add(m)
    else:
        for rows in itertools.combinations(range(n), r + 1):
            Mr = M.matrix_from_rows(rows)
            for cs in itertools.combinations(range(f), r + 1):
                m = Mr.matrix_from_columns(cs).det()
                if m != 0: gens.add(m)
    if verbose: print("  %d x %d, rank %d, %d free variables, %d minors" % (n, f, r, len(free), len(gens)), flush=True)
    if len(free) == 1: gens.add(R.gens()[1] - 1)
    pt = R.ideal([v - 1 for v in R.gens()])
    # shortcut: divide the minors by their monomial factors; the new ideal lies between J0 and its saturation,
    # so if it is the ideal of the point, then so is the saturation (the point (1, ..., 1) is a zero of J0)
    def strip(f):
        g = f.monomials()[0]
        for mon in f.monomials(): g = g.gcd(mon)
        return f // g
    if gens and R.ideal([strip(f) for f in gens]) == pt: return True, "point"
    I = R.ideal(list(gens) or [R.zero()])
    for v in R.gens(): I = I.saturation(v)[0]
    if I == pt: return True, "point"
    return (False if full else None), I


def cycle_poset(runs):
    """Z(runs): extremal elements z_i = i (even = minimal, odd = maximal); run e has runs[e] cover relations
    between z_e and z_{e+1} and ascends from the end with even index.  Returns (n, covers)."""
    k2 = len(runs); assert k2 % 2 == 0 and k2 >= 2
    covers = []; nxt = k2
    for i, l in enumerate(runs):
        lo, hi = (i, (i + 1) % k2) if i % 2 == 0 else ((i + 1) % k2, i)
        chain = [lo] + list(range(nxt, nxt + l - 1)) + [hi]; nxt += l - 1
        covers += list(zip(chain, chain[1:]))
    assert nxt == sum(runs)
    return nxt, covers


def parse(s):
    cov = [tuple(int(x) for x in c.split('<')) for c in s.split(',')]
    return max(max(c) for c in cov) + 1, cov


def report(runs_or_name, n, covers, full=False):
    filt, facets, S = order_slack(n, covers)
    t0 = time.time(); res, info = graphic_test(S, full=full)
    if res is None and not full: res, info = graphic_test(S, full=True)
    txt = {True: "graphic", False: "NOT graphic", None: "undecided"}[res]
    print("%s: d = %d, width %d, vertices %d, facets %d: %s (%.1f s)"
          % (runs_or_name, n, width(n, covers), len(filt), len(facets), txt, time.time() - t0), flush=True)
    return res


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == 'cycles':
        NMAX = int(a[1]); seen = set(); tot = {}; good = {}; bad = []; t0 = time.time()
        for n in range(2, NMAX + 1):
            for k2 in range(2, n + 1, 2):
                for runs in itertools.product(range(1, n + 1), repeat=k2):
                    if sum(runs) != n: continue
                    if k2 == 2 and min(runs) < 2: continue          # not a poset with this Hasse diagram
                    rots = [runs[i:] + runs[:i] for i in range(k2)]; rots += [tuple(reversed(x)) for x in rots]
                    key = min(rots)
                    if key in seen: continue
                    seen.add(key)
                    nn, covers = cycle_poset(key)
                    res = report("k = %d, Z%s" % (k2 // 2, key), nn, covers)
                    kk = 'k = 1' if k2 == 2 else 'k >= 2'
                    tot[kk] = tot.get(kk, 0) + 1; good[kk] = good.get(kk, 0) + (res is True)
                    if res is not True: bad.append(key)
        print("cycle posets Z(l), k >= 2, with <= %d elements (up to isomorphism and duality): %d, graphic: %d"
              % (NMAX, tot.get('k >= 2', 0), good.get('k >= 2', 0)))
        print("(k = 1, not cycle posets in the sense of the text: %d, graphic: %d)" % (tot.get('k = 1', 0), good.get('k = 1', 0)))
        print("not shown graphic: %s   (%.0f s)" % (bad or "none", time.time() - t0))
    elif a[0] == 'runs':
        runs = tuple(int(x) for x in a[1].split(',')); n, covers = cycle_poset(runs)
        report("Z%s" % (runs,), n, covers, full=('full' in a))
    elif a[0] == 'covers':
        n, covers = parse(a[1]); report(a[1], n, covers, full=('full' in a))
    elif a[0] == 'control':
        n, covers = parse("0<1,0<2,0<3")
        res = report("control: pyramid over the 3-cube (0<1,0<2,0<3), full test", n, covers, full=True)
        print("control passed (not graphic):", res is False)
