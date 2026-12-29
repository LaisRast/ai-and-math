"""Checks Computation 8.4 with exact arithmetic (plain Python 3), from the certificates in certificates.json.

For each list of non-negative functionals (see flag_functionals.py) and each k from 2 to d - 1:
 - "combination": Psi_k is the given non-negative rational combination of members of the list;
 - "separated": a vector y with y.A >= 0 for every member A of the list and y.Psi_k < 0. So Psi_k is not a
   non-negative combination of members of the list."""
import json, os
from flag_functionals import *

lists, seen = {}, set()
for c in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'certificates.json'))):
    key = c['list'], c['d']
    if key not in lists:
        lists[key] = LISTS[key[0]](key[1]); print('list %s, d = %d: %d functionals' % (*key, len(lists[key])), flush=True)
    L, b = lists[key], psi(c['d'], c['k']); seen.add((*key, c['k']))
    if 'combination' in c:
        T = [(Fraction(x), tuple(A)) for x, A, _ in c['combination']]
        assert all(x > 0 and A in L for x, A in T) and add(*T) == b
        print('  k = %d: combination of %d functionals' % (c['k'], len(T)))
    else:
        y = c['separating']; dot = lambda A: sum(p * q for p, q in zip(y, A))
        assert min(map(dot, L)) >= 0 > dot(b)
        print('  k = %d: not a combination (separating functional)' % c['k'])
assert seen == {(n, d, k) for n, d in [('toric', 6), ('toric', 7), ('Ehrenborg', 6), ('facets', 6), ('facets', 7)] for k in range(2, d)}
print('all certificates are correct')
