"""Finds the certificates of Computation 8.4 with a linear program (numpy, scipy) and makes them exact.
Writes certificates.json. The check in check_certificates.py does not need this program."""
import json, sys
import numpy as np
from scipy.optimize import linprog
from flag_functionals import *

CASES = [('toric', 6), ('toric', 7), ('Ehrenborg', 6), ('facets', 6), ('facets', 7)]


def independent(rows):
    """indices of a maximal independent set of rows, greedily"""
    E, out = [], []
    for i, r in enumerate(rows):
        r = [Fraction(x) for x in r]
        for c, e in E:
            if r[c]: q = r[c]; r = [x - q * y for x, y in zip(r, e)]
        c = next((j for j, x in enumerate(r) if x), None)
        if c is not None: q = r[c]; E.append((c, [x / q for x in r])); out.append(i)
    return out


out = []
for name, d in CASES:
    D = LISTS[name](d); G = list(D); M = np.array(G, float); print(name, d, len(G), 'functionals', flush=True)
    M /= np.abs(M).max(1)[:, None]
    for k in range(2, d):
        b = psi(d, k)
        r = linprog(np.zeros(len(G)), A_eq=M.T, b_eq=np.array(b, float), method='highs-ds')
        if r.status == 0:                                  # a combination
            sup = [i for i, x in enumerate(r.x) if x > 1e-9]
            x = solve(list(zip(*[G[i] for i in sup])), b)
            assert x is not None and min(x) >= 0
            out.append(dict(list=name, d=d, k=k, combination=[[str(c), list(G[i]), D[G[i]]] for c, i in zip(x, sup) if c]))
        else:                                              # a separating functional y: y.A >= 0 for all A, y.psi < 0
            s = M.sum(0); r = linprog(np.array(b, float), A_ub=-M, b_ub=np.zeros(len(G)), A_eq=[s], b_eq=[1], bounds=[(None, None)] * len(b), method='highs-ds')
            assert r.status == 0 and r.fun < 0
            act = [i for i in range(len(G)) if abs(M[i] @ r.x) < 1e-9]; act = [act[i] for i in independent([G[i] for i in act])]
            assert len(act) == len(b) - 1
            y = solve([G[i] for i in act] + [b], [0] * len(act) + [-1])
            q = 1
            from math import lcm
            for v in y: q = lcm(q, v.denominator)
            out.append(dict(list=name, d=d, k=k, separating=[int(v * q) for v in y]))
        print('  k', k, 'combination' if 'combination' in out[-1] else 'separated', flush=True)
json.dump(out, open('certificates.json', 'w'), separators=(',', ':'))
