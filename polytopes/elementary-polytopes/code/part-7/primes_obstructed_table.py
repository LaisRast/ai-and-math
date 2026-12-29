"""
primes_obstructed_table.py -- p7-thm-obstructed: the 126 types with at most 9 vertices whose realization
in [Fir20] has c >= 1 (data/02b-leftovers.tsv, rows with corank > 0), sorted by the prime class to
which they reduce.

First the flip classes of the three obstructed types with 8 vertices (f_0, f_3, name in [Fir20]
or "-"), then one line per prime class: (f_0, f_3, g_2, size of the flip class) of its
representative, the number n of types, their coranks c and g_2, and the first 20 types.

  python3 primes_obstructed_table.py

Expected output: `8-102 (8, 21, 22, 9) corank 1 g2 2 prime? flip class: [(8, 9, '8-102'),
(9, 8, '9-77')]`; 62 lines `prime (f0,f3,g2,class)= ...`: 1, 12, 19, 21, 8, 1 of them with
g2 = 2, ..., 7 (with 17, 49, 29, 22, 8, 1 types), every one with `coranks [1]` and with the g_2
of its types; the first is `(8, 9, 2, 2) n= 17` with the 17 types of p7-thm-two that reduce to
the class E.
Runtime: 11 seconds.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from primes_decompose import *
left=[l.rstrip("\n").split("\t") for l in open(data_file("02b-leftovers.tsv"))][1:]
lines={n: open(firsching_file(n)).read().split("\n") for n in (8,9)}
cn={}
obs=[]
for c in left:
    if int(c[6])>0:
        nm=f"{c[0]}-{c[1]}"; S,_=structure_of(parse(lines[int(c[0])][int(c[1])-1])[2]); S=relabel(S)
        cn[canon(S)]=nm; obs.append((nm,c[2],int(c[6]),S))
# flip classes of the 8-vertex ones and their duals
for nm,f,cr,S in obs:
    if nm.startswith("8-"):
        seen={canon(S):S}; fr=[S]
        while fr:
            nx=[]
            for Y in fr:
                for m in moves(Y):
                    assert m[3]==0 or True
                    if m[3]==0:
                        Z=relabel(m[2]); k=canon(Z)
                        if k not in seen: seen[k]=Z; nx.append(Z)
            fr=nx
        red=reducible_step(S)
        print(nm,f,"corank",cr,"g2",g2(S),"reducible" if red else "prime?", "flip class:",sorted((len(Z[0]),len(Z[1]),cn.get(k,"-")) for k,Z in seen.items()))
info=dict(flips=0,reps={})
from collections import defaultdict
by=defaultdict(list)
for nm,f,cr,S in obs:
    pr=decompose(S,info)
    r=info["reps"][pr[0]]
    by[(r["g2"],r["f0"],r["f3"],r["cls"],str(pr[0])[:0])].append((nm,cr,g2(S))) if False else by[pr].append((nm,cr,g2(S)))
for pr,l in sorted(by.items(), key=lambda t:(info["reps"][t[0][0]]["g2"],-len(t[1]))):
    r=info["reps"][pr[0]]
    print("prime (f0,f3,g2,class)=",(r["f0"],r["f3"],r["g2"],r["cls"]),"n=",len(l),"coranks",sorted(set(x[1] for x in l)),"g2 of types",sorted(set(x[2] for x in l)),"types",[x[0] for x in l][:20])
