"""
Independent program, census for posets with <= N elements (N <= 6; the text: parts (i), (ii) of
Proposition 8.1).  Uses Sage's Posets(n) for the enumeration and its own Jacobian code (lib.first_order),
nothing from the other programs.

At the 0/1 realization of O(P): rank of the Jacobian of the incidence equations (exact, QQ), the rank of the
gauge orbit (GL_{d+1} and scalings of the vertex and facet vectors), corank = #incidences - rank,
moduli = dim ker - gauge rank.  A poset of width >= 3 is certified "not projectively unique" if
  (A) corank 0 and moduli > 0: the incidence variety is smooth there of dimension larger than the projective
      orbit, so there is a continuum of projective classes;
  (B) P has a global maximum or minimum whose removal leaves such a poset (a pyramid over a polytope with
      a continuum of projective classes);
  (C) P is disconnected with a component of type (A), (B), (C) (a product with a factor that has a continuum
      of projective classes: a fixed polytope has finitely many faces, so not all of these products are
      projectively equivalent).
The others are "undecided" (or "locPU": moduli 0) and are written to data/independent_und.pkl, for
gale_cert.py (n = 5) and ctrl.py (n = 6), which give exact certificates.

Usage: python3 independent/census.py 6
"""
import sys, pickle; import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from lib import *
cache = {}
def data(P):
    Pc = P.canonical_label()
    key = (Pc.cardinality(), tuple(sorted(map(tuple, Pc.cover_relations()))))
    if key not in cache:
        cache[key] = first_order(order_polytope_H(key[0], key[1]))
    return cache[key]
def notpu(P):
    """certificate that O(P) has a CONTINUUM of projective classes"""
    if P.cardinality() <= 2: return None
    r = data(P)
    if r['corank'] == 0 and r['moduli'] > 0: return 'A'
    if r['moduli'] == 0: return None
    for ext in (P.maximal_elements(), P.minimal_elements()):
        if len(ext) == 1 and notpu(P.subposet([x for x in P if x != ext[0]])): return 'B'
    comps = P.connected_components()
    if len(comps) > 1 and any(notpu(C) for C in comps): return 'C'
    return None
und = []
for n in range(1, int(sys.argv[1])+1):
    from collections import Counter
    st = Counter()
    for P in Posets(n):
        r = data(P); w = P.width()
        if w <= 2: st[('w<=2', 'moduli0' if r['moduli']==0 else 'moduli>0')] += 1
        else:
            h = notpu(P)
            if h: st[('w>=3', 'notPU')] += 1; st['cert '+h] += 1
            elif r['moduli']==0:
                st[('w>=3','locPU')] += 1; print('  locPU', sorted(map(tuple,P.cover_relations())), r)
            else:
                st[('w>=3','undecided')] += 1
                und.append((n, sorted(map(tuple,P.cover_relations())), r))
                if n <= 5: print('  undecided', sorted(map(tuple,P.cover_relations())), 'f0', r['n'], 'facets', r['m'], 'moduli', r['moduli'], 'corank', r['corank'])
    print(n, sum(v for k,v in st.items() if isinstance(k,tuple)), dict(st), flush=True)
pickle.dump(und, open(os.path.join(HERE, '..', 'data', 'independent_und.pkl'),'wb'))
