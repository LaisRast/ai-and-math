"""
The pairing for polygons: for a cone over a convex t-gon the pairing <a, b> = sum_{k <= i} a_k H_i(V_k) b_i
on Dep(V) x Dep(H) has rank t - 3 and does not depend on the place where the cyclic order is cut.
16 random cones, t = 4, ..., 9.

  python3 polygon.py                      (1 second; needs gmpy2)
"""
import random, sys
from lk_random import *
def cross3(u,v): return [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
r=random.Random(5); allok=True; cnt=0; ts=set()
for t in range(4,10):
    for rep in range(3):
        # convex polygon: points on a parabola, perturbed projectively
        xs=sorted(r.sample(range(-30,30),t))
        V=[[Q(1),Q(x),Q(x*x)+ (0 if rep==0 else Q(r.randint(0,3),7)*0)] for x in xs]
        g=[[Q(r.randint(-4,4)) for _ in range(3)] for _ in range(3)]
        if det(g)==0: continue
        V=[[sum(g[a][b]*v[b] for b in range(3)) for a in range(3)] for v in V]
        V=[[x*l for x in v] for v,l in ((v,Q(r.randint(1,5))) for v in V)]
        H=[]
        for i in range(t):
            h=cross3(V[i],V[(i+1)%t]); o=next(k for k in range(t) if k not in (i,(i+1)%t))
            if dot(h,V[o])<0: h=[-x for x in h]
            assert all(dot(h,v)>=0 for v in V)
            H.append(h)
        S=[[dot(H[j],V[i]) for j in range(t)] for i in range(t)]
        A=nullspace([[V[i][c] for i in range(t)] for c in range(3)], t)
        B=nullspace([[H[i][c] for i in range(t)] for c in range(3)], t)
        def pair(a,b,cut):
            order=[(cut+s)%t for s in range(t)]
            return sum(a[order[p]]*S[order[p]][order[q]]*b[order[q]] for q in range(t) for p in range(q+1))
        M=[[pair(a,b,0) for b in B] for a in A]
        cutok=all([[pair(a,b,c) for b in B] for a in A]==M for c in range(t))
        print('t',t,'dim',len(A),len(B),'rank',rank(M,len(B)),'det',matdet(M),'cut-independent',cutok)
        cnt+=1; ts.add(t); allok &= len(A)==len(B)==t-3 and rank(M,len(B))==t-3 and cutok
allok &= ts==set(range(4,10))
print('polygon: %d cones over t-gons, t = 4..9, rank t - 3 and independent of the cut: %s' % (cnt, allok))
sys.exit(0 if allok else 1)
