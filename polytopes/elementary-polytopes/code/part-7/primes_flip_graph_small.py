"""
primes_flip_graph_small.py -- p7-prop-D and p7-tab-shephard (p7-sec-unique): the removal moves between
the types of [Fir20] with g_2 <= 1 and f_0 + f_3 = 14 + g_2, and the elementary types with
f_0 + f_3 <= 14 (the candidates for projective uniqueness with g_2 <= 1).

For each type: name, f-vector, g_2, `pyramid` / `sum` (connected sum along a simplex) / `sum*`
(the polar is one), and the list of its moves (kind, q, resulting type).

  python3 primes_flip_graph_small.py

Expected output: 13 lines.  The types with g_2 = 1 are exactly 6-4, 7-8, 8-5, 9-1, and their
moves are the flips of the path 6-4 -- 7-8 -- 8-5 -- 9-1:
  6-4 (6, 15, 18, 9) g2 1    [('II', 0, '7-8')]
  7-8 (7, 17, 18, 8) g2 1    [('I', 0, '6-4'), ('II', 0, '8-5')]
  8-5 (8, 18, 17, 7) g2 1    [('I', 0, '7-8'), ('II', 0, '9-1')]
  9-1 (9, 18, 15, 6) g2 1    [('I', 0, '8-5')]
The three projectively unique non-pyramids with g_2 = 0 have no flips (every move has q >= 1):
  6-3 (6, 14, 16, 8) g2 0  sum  [('I', 4, '5-1'), ('II', 1, '6-2')]
  7-4 (7, 17, 17, 7) g2 0    [('I', 1, '6-2'), ('I', 2, '6-1'), ('II', 1, '7-1'), ('II', 2, '6-1')]
  8-1 (8, 16, 14, 6) g2 0   sum* [('I', 1, '7-1'), ('II', 4, '5-1')]
Runtime: about 10 seconds (reads all five files of [Fir20]).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from primes_decompose import *
from collections import defaultdict
items=[]
for n in (5,6,7,8,9):
    for ln,l in enumerate(open(firsching_file(n))):
        if l.strip():
            f,f03_,pts=parse(l)
            G=f03_-3*(f[0]+f[3])+10
            if f[0]+f[3]==14+G and G<=1 or (G==0 and f[0]+f[3]<=14):
                items.append((f"{n}-{ln+1}",f,G,pts))
name={}
S={}
for nm,f,G,pts in items:
    s,_=structure_of(pts); S[nm]=relabel(s); name[canon(S[nm])]=nm
def pyr(s):
    return any(len(F)==len(s[0])-1 for F in s[1])
for nm,f,G,pts in items:
    s=S[nm]
    out=[]
    for m in moves(s):
        Z=relabel(m[2]); out.append((m[0],m[3],name.get(canon(Z),"?%d,%d"%(len(Z[0]),len(Z[1])))))
    print(nm,f,"g2",G,"pyramid" if pyr(s) else "", "sum" if conn_sum(s) else "", "sum*" if conn_sum(relabel(dual(s))) else "", sorted(set(out)))
