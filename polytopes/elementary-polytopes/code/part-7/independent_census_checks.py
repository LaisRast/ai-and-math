"""
independent_census_checks.py -- p7-thm-one-census with independent code, the long version:
 (a) the facets of EVERY line of [Fir20] by exact hulls; f_0, f_3, f_03 compared with the headers;
     the numbers of types by g_2 (20299 with g_2 = 1: 1, 11, 371, 19916; 44211 with g_2 = 2: 3,
     381, 43827);
 (b) moves I and II compared with the geometric operations at Firsching's realization of every
     type with g_2 <= 1 (convex hull without the vertex; the same in the polar polytope);
 (c) the reduction of all types with g_2 = 1 in the five orders `split`, `move`, `any 1`, `any 2`,
     `any 3` of independent_reduce.py; every structure with at most 9 vertices that is met is a
     type of [Fir20].

  python3 independent_census_checks.py

Expected output: in particular five lines
`strategy .. bad 0 of 20299 {'terminal classes': 1, ...}` and `geometric move checks passed:
{'I': 56951, 'II': 231281}`.
Runtime: about 21 minutes (20 of them for the hulls of the 274148 types with 9 vertices).  The
five reductions alone: independent_load.py and independent_reduce.py (2 minutes).
"""
import sys, pickle, time
from independent_lib import *
import independent_reduce as RD
t = time.time()
cnt = Counter(); g2hist = Counter(); low = {}
geo = Counter()
def polar_points(pts, facets):
    n = len(pts)
    c = [sum(p[k] for p in pts)/n for k in range(4)]
    Fs = sorted(facets, key=sorted)
    out = []
    for F in Fs:
        nor, c0 = facets[F]
        b = c0 - sum(nor[k]*c[k] for k in range(4))
        assert b > 0
        out.append([x/b for x in nor])
    return Fs, out
for n in (5, 6, 7, 8, 9):
    with open(firsching_file(n)) as fh:
        for ln, line in enumerate(fh, 1):
            f, f03, pts = parse_line(line)
            H = hull_facets(pts)
            S = frozenset(H)
            assert verts(S) == frozenset(range(n)) == frozenset(range(f[0]))
            assert len(S) == f[3] and sum(len(F) for F in S) == f03, (n, ln)
            g = g2(S)
            g2hist[(n, g)] += 1
            if g <= 1:
                assert fvector(S) == f, (n, ln)
                low[(n, ln)] = S
                if n == 5: continue
                # geometric check of move I
                for (_, v, q, T) in moves_I(S):
                    idx = [i for i in range(n) if i != v]
                    G = frozenset(frozenset(idx[j] for j in F) for F in hull_facets([pts[i] for i in idx]))
                    assert G == T, ('move I mismatch', n, ln, v)
                    geo['I'] += 1
                # geometric check of move II through the polar polytope
                Fs, pp = polar_points(pts, H)
                m2 = {F: (q, T) for (_, F, q, T) in moves_II(S)}
                assert sorted((q, canon(T)) for q, T in m2.values()) == sorted((q, canon(T)) for (_, _, q, T) in moves_II_via_dual(S))
                for F, (q, T) in m2.items():
                    i0 = Fs.index(F)
                    idx = [i for i in range(len(Fs)) if i != i0]
                    G = frozenset(frozenset(idx[j] for j in X) for X in hull_facets([pp[i] for i in idx]))
                    assert canon(dual(G)) == canon(T), ('move II mismatch', n, ln)
                    geo['II'] += 1
        print(n, 'lines', ln, 'time %.1f' % (time.time()-t), flush=True)
print('all headers (f0, f3, f03) agree with exact hulls; full f-vector checked for g2<=1')
print('g2 histogram (n, g2): count for g2<=2:', sorted((k, v) for k, v in g2hist.items() if k[1] <= 2))
print('min g2', min(k[1] for k in g2hist))
print('geometric move checks passed:', dict(geo))
keys = {}
for key, S in low.items():
    k = canon(S)
    assert k not in keys, ('isomorphic census lines', key, keys[k])
    keys[k] = key
print('census types with g2<=1:', len(keys), 'pairwise non-isomorphic; time %.1f' % (time.time()-t))
data = {k: S for k, S in low.items() if g2(S) == 1}
fourkeys = {canon(S) for k, S in data.items() if k[0] + len(S) == 15}
for order, seed in (('split', None), ('move', None), ('any', 1), ('any', 2), ('any', 3)):
    R = RD.Reducer(order, seed); nb = 0
    for key, S in sorted(data.items()):
        r = R.reduce(S)
        if not (sum(r.values()) == 1 and all(R.classes[c] == fourkeys for c in r)):
            nb += 1; print('BAD', order, seed, key, sorted(map(sorted, S)))
    print('strategy', order, seed, 'bad', nb, 'of', len(data), dict(R.stats), 'maxbfs', R.maxbfs, 'terminal classes', len(R.classes), 'time %.1f' % (time.time()-t), flush=True)
inter = [k for k in RD.checked if len(verts(from_canon(k))) <= 9]
notin = [k for k in inter if k not in keys]
print('structures met by reducers:', len(RD.checked), '; with <=9 vertices:', len(inter), '; of these not census types:', len(notin))
big = [k for k in RD.checked if len(verts(from_canon(k))) > 9]
print('with >9 vertices:', len(big), sorted(Counter((len(verts(from_canon(k))), len(k), g2(from_canon(k))) for k in big).items()))
# those have a polar with <= 9 vertices?
print('of those, polar is a census type:', sum(canon(dual(from_canon(k))) in keys for k in big))
print('g2 values of all structures met:', sorted(Counter(g2(from_canon(k)) for k in RD.checked).items()))
