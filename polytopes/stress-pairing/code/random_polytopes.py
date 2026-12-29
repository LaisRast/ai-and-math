"""
The rank of lk is g_2 on random polytopes with 7 to 11 vertices, with lk_random.py: random integer
points in a box, rational points near a sphere, perturbed moment-curve points, perturbed cross-polytopes.

  python3 random_polytopes.py TIMELIMIT SEED [SAMPLES]
  python3 random_polytopes.py 3600 3 537      used for the text: 499 polytopes (3 minutes; needs gmpy2)
"""
import sys, time, random, collections
from lk_random import *
TL=float(sys.argv[1]); r=random.Random(int(sys.argv[2])); t0=time.time(); st=collections.Counter()
NS=int(sys.argv[3]) if len(sys.argv)>3 else None; ns=0
while time.time()-t0<TL and (NS is None or ns<NS):
    ns+=1
    n=r.randint(7,11)
    mode=r.choice(['sphere','box','near-cross','moment'])
    if mode=='box': pts=[[r.randint(-50,50) for _ in range(4)] for _ in range(n)]
    elif mode=='sphere':
        pts=[]
        while len(pts)<n:
            p=[r.randint(-30,30) for _ in range(4)]; s=sum(x*x for x in p)
            if 400<s<=900: pts.append([Q(x*1000, int(s**0.5*1000)) for x in p])
    elif mode=='moment':
        ts=r.sample(range(-12,13),n); pts=[[t,t*t+r.randint(0,1),t**3,t**4+r.randint(0,2)] for t in ts]
    else:
        n=8; pts=[[ (s*10 if k==i else 0)+r.randint(-6,6) for k in range(4)] for i in range(4) for s in (1,-1)]
    try:
        C=Cone(cone_from_points(pts))
    except Exception as e:
        st['skipped (not generic)']+=1; continue
    if C.g2==0: st['g2=0']+=1; continue
    A=C.lk_matrix(); rk=rank(A,C.g2)
    st['polytopes']+=1; st['mode '+mode]+=1; st['n=%d'%C.n]+=1; st['nondegenerate' if rk==C.g2 else 'DEGENERATE']+=1
    st['simplicial' if all(len(f)==4 for f in C.F) else 'non-simplicial']+=1
    st['max g2']=max(st['max g2'],C.g2)
    if rk<C.g2: print('DEGENERATE', pts, flush=True)
for k in sorted(st): print('%s\t%d'%(k,st[k]))
print('time %.1f'%(time.time()-t0))
ok = st['DEGENERATE']==0 and st['polytopes']>0 and st['nondegenerate']==st['polytopes'] and (NS is None or ns==NS)
print('random_polytopes seed %s: %d samples, %d polytopes with g2 >= 1, %d simplicial, max g2 %d, degenerate %d: %s'
      % (sys.argv[2], ns, st['polytopes'], st['simplicial'], st['max g2'], st['DEGENERATE'], ok))
sys.exit(0 if ok else 1)
