"""
primes_gyrobifastigium.py -- p7-ex-gyro: the bipyramid over the gyrobifastigium (f_0 = 10,
f_3 = 16, g_2 = 4) is prime, and its flip class has 14 members (first implementation).  The
members, their numbers of vertices and their polars are listed by gyrobifastigium_class.py.

  python3 primes_gyrobifastigium.py

Expected output: `f0,f3,g2 10 16 4 direct step: no`, `prime: 10 16 4 class size 14 ...`, and the
facets of the representative.
Runtime: about 2 seconds.  No data needed.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import primes_decompose as pd
from primes_decompose import *
pd.LIMIT=3000
G=[(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(-1,0,1),(0,1,-1),(0,-1,-1)]
pts=[list(p)+[0] for p in G]+[[0,0,0,1],[0,0,0,-1]]
S,_=structure_of(pts); S=relabel(S)
print("f0,f3,g2",len(S[0]),len(S[1]),g2(S), "direct step:", "yes" if reducible_step(S) else "no")
info=dict(flips=0,reps={})
pr=decompose(S,info)
for k in pr:
    r=info["reps"][k]; print("prime:",r["f0"],r["f3"],r["g2"],"class size",r["cls"],describe(r)); print(r["facets"])
