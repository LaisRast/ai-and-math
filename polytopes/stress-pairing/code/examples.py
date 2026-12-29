"""
The seven named examples and random elements of GL_5(Q).  Library, used with lk_random.py.
"""
import itertools, random
from lk_random import *
F = Q
tri=[(0,0),(1,0),(0,1)]
def ex_D22(): return cone_from_points([a+b for a in tri for b in tri])
def ex_cube(): return cone_from_points(list(itertools.product([0,1],repeat=4)))
def ex_cross(): return cone_from_points([tuple((s if k==i else 0) for k in range(4)) for i in range(4) for s in (1,-1)])
def ex_cross_pert(seed=1):
    r=random.Random(seed)
    return cone_from_points([tuple((s if k==i else 0)+F(r.randint(-20,20),100) for k in range(4)) for i in range(4) for s in (1,-1)])
prism = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 1], [0, 1, 1]]
def ex_bip_first():
    return cone_from_points([p + [0] for p in prism] + [[F(1, 3), F(1, 3), F(1, 2), 1], [F(1, 4), F(1, 3), F(2, 5), -1]])
def ex_bip_sym():      # apexes over the centroid: symmetric, non-generic
    return cone_from_points([p + [0] for p in prism] + [[F(1, 3), F(1, 3), F(1, 2), 1], [F(1, 3), F(1, 3), F(1, 2), -1]])
def ex_bip_generic():  # frustum (lateral edges concurrent), generic apexes
    fr = [[0,0,0],[1,0,0],[0,1,0],[F(1,10),F(1,7),1],[F(1,10)+F(3,4),F(1,7),1],[F(1,10),F(1,7)+F(3,4),1]]
    return cone_from_points([p + [0] for p in fr] + [[F(2, 7), F(3, 11), F(3, 7), 1], [F(1, 5), F(4, 13), F(5, 9), F(-7,5)]])
def rand_gl5(r, sign):
    while True:
        g=[[F(r.randint(-5,5),r.randint(1,3)) for _ in range(5)] for _ in range(5)]
        d=det(g)
        if d!=0 and (d>0)==(sign>0): return g
def apply(g, V, lam=None):
    lam = lam or [1]*len(V)
    return [[l*sum(g[a][b]*v[b] for b in range(5)) for a in range(5)] for v,l in zip(V,lam)]
EXAMPLES = [('D2xD2',ex_D22),('bipyr(prism) first',ex_bip_first),('bipyr(prism) symmetric',ex_bip_sym),
            ('bipyr(prism) generic',ex_bip_generic),('crosspolytope',ex_cross),('crosspolytope perturbed',ex_cross_pert),('cube',ex_cube)]
