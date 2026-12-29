"""
Independent program: projective uniqueness of O(Pi_0) (four different normalizations), of its dual and of
the crown, by a Groebner basis: the unknowns are the Gale vectors outside a frame cofacet of size k+1
(normalized to e_1, ..., e_k, -(1,...,1)) and the coefficients of the positive dependencies on the
cofacets; the ideal, saturated by the coefficients, must be one reduced rational point with positive
coefficients, equivalent to the Gale diagram of O(P).  Control: the fence 0<3, 1<4, 2<3, 2<4 (5 elements,
not projectively unique) gives a positive-dimensional solution set.

Usage: python3 independent/gb_generic.py
"""
import sys; import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from gale_cert import *
from sage.all import PolynomialRing
def gb_unique(nn, cov, which=0):
    G, cof = gale_and_cofacets(nn, cov); m, k = G.nrows(), G.ncols()
    big = [c for c in cof if len(c)==k+1][which]
    known = {i:a for a,i in enumerate(big[:-1])}; last = big[-1]
    unk = [i for i in range(m) if i not in big]
    # gauge fixing: spanning forest in the graph on {*} + circuits + unknown vectors
    parent = {}
    def find(x):
        while parent.setdefault(x, x) != x: x = parent[x]
        return x
    fixed = {c:set() for c in cof if c != big}
    changed = True
    for c in fixed:
        for i in c:
            a, b = find(('c', c)), find(('u', i) if i in unk else '*')
            if a != b: parent[a] = b; fixed[c].add(i)
    assert len({find(('c', c)) for c in fixed} | {find(('u', i)) for i in unk} | {find('*')}) == 1
    names = [f"g{i}_{a}" for i in unk for a in range(k)]
    lamn = {(c,i): "l_"+"_".join(map(str,c))+f"__{i}" for c in fixed for i in c if i not in fixed[c]}
    R = PolynomialRing(QQ, names+list(lamn.values()), order='degrevlex'); gd = R.gens_dict()
    def vec(i):
        if i in known: return [R(1) if a==known[i] else R(0) for a in range(k)]
        if i == last: return [R(-1)]*k
        return [gd[f"g{i}_{a}"] for a in range(k)]
    eqs = [sum((gd[lamn[(c,i)]] if (c,i) in lamn else R(1))*vec(i)[a] for i in c) for c in fixed for a in range(k)]
    J = R.ideal(eqs)
    for l in lamn.values(): J = J.saturation(gd[l])[0]
    d = J.dimension()
    out = dict(big=big, nvars=R.ngens(), dim=d)
    if d == 0:
        V = J.variety(); out['npoints_QQ'] = len(V); out['vsdim'] = J.vector_space_dimension()
        if len(V) == 1 and out['vsdim'] == 1:
            sol = V[0]
            Gp = matrix(QQ, [[QQ(sol[x]) if x in sol else QQ(x) for x in vec(i)] for i in range(m)])
            out['lam_pos'] = all(sol[gd[l]] > 0 for l in lamn.values())
            out['equiv'] = equivalent(G, Gp, list(range(m)))
    return out
if __name__ == '__main__':
    P0 = [(0,1),(0,2),(1,4),(2,5),(3,4),(3,5)]
    for w in range(4): print("Pi_0", gb_unique(6, P0, w))
    print("Pi_0 dual", gb_unique(6, [(b,a) for a,b in P0]))
    print("crown", gb_unique(6, [(0,3),(0,4),(1,3),(1,5),(2,4),(2,5)]))
    print("control non-PU n=5 fence", gb_unique(5, [(0,3),(1,4),(2,3),(2,4)]))
