"""
Independent program: controls of gale_cert.equivalent (a transformed and positively rescaled copy is
recognized, a sign-flipped copy is not, all automorphisms of the Pi_0 diagram give self-equivalences), the
certificate search for Pi_0 and the crown (must fail: every W_i has dimension <= 1), and exact certificates
for all posets with 6 elements left undecided by census.py.  With census.py 6 and gb_generic.py this gives
part (ii) of Proposition 8.1: exactly Pi_0, its dual and the crown are projectively unique.

Usage: python3 independent/ctrl.py
"""
import sys, pickle; import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from gale_cert import *
from sage.all import random_matrix, diagonal_matrix
cov0 = [(0,1),(0,2),(1,4),(2,5),(3,4),(3,5)]
crown = [(0,3),(0,4),(1,3),(1,5),(2,4),(2,5)]
# positive control of the equivalence test
G, cof = gale_and_cofacets(6, cov0)
T = matrix(QQ, [[2,1,0],[1,3,1],[0,-1,5]]); Dg = diagonal_matrix(QQ, [1,2,3,1/2,5,7,1,1/3,2,9])
G2 = Dg*G*T
print("control: scaled/transformed copy equivalent:", equivalent(G, G2, list(range(10))), "; cofacets same:", cofacets_from_gale(G2)[0]==cof)
G3 = matrix(QQ, G2); G3.set_row(0, -G3[0])
print("control: sign-flipped row equivalent (should be False):", equivalent(G, G3, list(range(10))))
auts = automorphisms(10, cof); print("Pi_0: #aut", len(auts), "all auts give equivalence of G with itself:", all(equivalent(G, G, p) for p in auts))
for name, cov in (("Pi_0", cov0), ("crown", crown)):
    c = certificate(6, cov); print(name, {k:v for k,v in c.items() if k!='G'})
    G, cof = gale_and_cofacets(6, cov)
    from collections import Counter
    print("   cofacet sizes", Counter(len(c) for c in cof), "Gale dim", G.ncols())
# all n=6 undecided
und = [u for u in pickle.load(open(os.path.join(HERE, '..', 'data', 'independent_und.pkl'),'rb')) if u[0]==6]
ok = 0; fails = []
for (nn, cov, r) in und:
    c = certificate(nn, cov)
    if c.get('fail'): fails.append((cov, c, r['moduli'], r['corank']))
    else: ok += 1
print("n=6 undecided:", len(und), "exact non-PU certificates:", ok, "no certificate:", len(fails))
for f in fails: print("   ", f)
