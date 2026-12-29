"""Gale-diagram facts for both examples: A = the 12-polytope of Theorem 6.1 (data/nonradical-d12.json,
Lemma 6.5), B = the 14-polytope of Theorem 5.1 (data/acnode-d14.json, Lemma 5.3).
Exact (integers, Fractions).
Usage: python3 gale_circuits.py A|B"""
import sys, itertools, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from gale_lib import *

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')
which = sys.argv[1]
D = load(os.path.join(ROOT, 'nonradical-d12.json' if which == 'A' else 'acnode-d14.json'))
G = [tuple(v) for v in D['gale']]
n = len(G)
print('n =', n, ' rank =', rank_rows(G), ' d =', n-4)
print('sum of vectors =', tuple(sum(g[k] for g in G) for k in range(3)))
par = [(a, b) for a, b in itertools.combinations(range(n), 2) if cross(G[a], G[b]) == (0, 0, 0)]
print('parallel pairs:', par)
ok, why = is_gale_of_polytope(G)
print('G minus any vector positively spans R^3:', ok, why)
print('min number of vectors in an open half-space bounded by a plane through two vectors:', halfspace_min_count(G))
PC = positive_circuits(G)
by = {k: [c for c, _ in PC if len(c) == k] for k in (2, 3, 4)}
print('positive circuits: size2 %d, size3 %d, size4 %d, total %d' % (len(by[2]), len(by[3]), len(by[4]), len(PC)))
# every index in some circuit, positive dependency covering everything
mu = [Fr(0)]*n
for c, co in PC:
    for i, x in zip(c, co):
        mu[i] += x
assert all(m > 0 for m in mu)
assert all(sum(mu[i]*G[i][k] for i in range(n)) == 0 for k in range(3))
print('positive dependency with full support exists (sum of all circuit dependencies)')
t2, t3 = len(by[2]), len(by[3])
f = len(PC)
d = n-4
f0f = sum(n-len(c) for c, _ in PC)
NG = d*(n+f)-f0f
print('facets =', f, ' incidences =', f0f, ' NG =', NG, ' d(d+2) =', d*(d+2), ' NG-d(d+2) =', NG-d*(d+2),
      ' Lemma 2.14: 2n-8-t3-2t2 =', 2*n-8-t3-2*t2)
CL = collinear_classes(G)
print('maximal coplanar index sets with >= 3 vectors: %d' % len(CL))
lines = [tuple(l) for l in (D['forced'] if which == 'A' else D['lines'])]
if which == 'A':
    # forced lines with helpers appended
    core = [tuple(p) for p in D['points']]
    sg = D['signs']
    assert all(G[i] == tuple(sg[i]*x for x in core[i]) for i in range(13))
    CLcore = collinear_classes(core)
    print('core K13: lines with >= 3 points:', len(CLcore))
    print('   not forced:', [l for l in CLcore if l not in lines])
    assert all(l in CLcore for l in lines), 'forced lines are whole lines of K13'
    full = []
    for l in lines:
        nn = cross(G[l[0]], G[l[1]])
        full.append(tuple(i for i in range(n) if dot(nn, G[i]) == 0))
    print('forced lines in G (with helpers):', full)
    lines_full = full
else:
    lines_full = lines
    assert all(l in CL for l in lines), 'each line = all vectors in its plane'
    print('coplanar classes that are not lines:', [l for l in CL if l not in lines])
# every 3-circuit inside exactly one line; count per line; tie
cnt = {l: [] for l in lines_full}
for c in by[3]:
    host = [l for l in lines_full if set(c) <= set(l)]
    assert len(host) == 1, ('3-cofacet not in exactly one line', c, host)
    cnt[host[0]].append(c)
for l in lines_full:
    print('  line', l, ' m =', len(l), ' 3-cofacets:', len(cnt[l]), cnt[l], ' tie(share two, cover):', tie_connected(l, cnt[l]))
    assert tie_connected(l, cnt[l])
print('all lines tied; every line with m vectors carries m-2 cofacets:', all(len(cnt[l]) == len(l)-2 for l in lines_full))
print('two lines share at most one index:', all(len(set(a) & set(b)) <= 1 for a, b in itertools.combinations(lines_full, 2)))
print('other coplanar classes (carry no 3-cofacet):', [l for l in CL if l not in lines_full])
print('all cofacets connect all indices:', connected(n, [c for c, _ in PC]))
if which == 'B':
    base = D['base']
    U = D['U']
    inb = [c for c, _ in PC if set(c) <= set(base)]
    print('cofacets inside the base: %d (size 3: %d); connect the base:' % (len(inb), sum(len(c) == 3 for c in inb)), connected(base, inb))
    print('  size-3 cofacets alone connect all:', connected(n, by[3]), ' size-3 inside base connect base:',
          connected(base, [c for c in inb if len(c) == 3]))
    fr = [0, 2, 4, 7]
    S4 = set(by[4])
    for t in itertools.combinations(fr, 3):
        ex = [c for c in by[4] if set(t) <= set(c)]
        print('  frame triple', t, 'in %d cofacets of size 4, e.g.' % len(ex), ex[:1])
        assert ex
    # construction order
    known = set(fr)
    for p in [3, 6, 8, 9, 5, 1, 10]:
        L = [l for l in lines if p in l and len(set(l) & known) >= 2]
        print('  base point', p, 'on lines with two earlier points:', [(l, sorted(set(l) & known)) for l in L])
        assert len(L) >= 2
        known.add(p)
    assert known == set(base)
    nonh = set(range(n))-set(D['helpers'])
    for h in D['helpers']:
        L = [l for l in lines if h in l and len(set(l) & nonh) >= 2]
        print('  helper', h, 'on lines:', L)
        assert len(L) >= 2
    # V5: transpositions on common lines
    cof = set(frozenset(c) for c, _ in PC)
    bad = []
    for l in lines:
        for a, b in itertools.combinations(l, 2):
            sw = {a: b, b: a}
            img = set(frozenset(sw.get(x, x) for x in c) for c in cof)
            if img == cof:
                bad.append((a, b))
    print('pairs on a common line whose transposition preserves the cofacets:', bad)
    # all pairs, for information
    bad2 = []
    for a, b in itertools.combinations(range(n), 2):
        sw = {a: b, b: a}
        if set(frozenset(sw.get(x, x) for x in c) for c in cof) == cof:
            bad2.append((a, b))
    print('all pairs with that property:', bad2)
    # gadget
    X = D['X']; b = D['b']; a = [tuple(x) for x in D['a']]
    for i in range(3):
        on = tuple(j for j in range(n) if dot(a[i], G[j]) == 0)
        print('  a_%d = %s contains' % (i+1, a[i]), on, ' X_i =', X[i], ' b_i =', b[i], ' b_i on a_i:', dot(a[i], G[b[i]]) == 0,
              ' line(b_i,U,X_i):', [l for l in lines if {b[i], U, X[i]} <= set(l)])
        assert on in lines and X[i] in on and len(set(on) & set(base)) >= 2
    Uc = [c for c in by[4] if U in c and set(c)-{U} <= set(base)]
    print('cofacets {U,p,q,r} with p,q,r in the base: %d' % len(Uc), Uc)
    print('3-cofacets containing U:', [c for c in by[3] if U in c])
