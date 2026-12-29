# pushed_hulls.py SEED SECONDS: exact convex hulls of P(L,D) from the definition, for random L, D and random choices of the
# points, compared with the list of facets in the theorem; also without the condition (star).
import random,sys,time
from fractions import Fraction as Fr
from itertools import combinations
from hull import facets
random.seed(int(sys.argv[1]));T=float(sys.argv[2]);t0=time.process_time()
def hull3(p):
    F=facets(p,3);used=[i for i in range(len(p)) if sum(f>>i&1 for f in F)>=3]
    # a point is a vertex iff the facets through it have only it in common
    ver=[]
    for i in used:
        m=-1
        for f in F:
            if f>>i&1:m&=f
        if m==1<<i:ver.append(i)
    q=[p[i] for i in ver];return q,facets(q,3)
def rank4(p): return any(True for c in combinations(range(len(p)),4) if vol([p[i] for i in c])!=0)
def vol(q):
    a,b,c=[[q[i][k]-q[0][k] for k in range(3)] for i in (1,2,3)]
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def polar(p,F):
    c=[sum(x[k] for x in p)/Fr(len(p)) for k in range(3)];q=[[x[k]-c[k] for k in range(3)] for x in p];out=[]
    for f in F:
        i=[j for j in range(len(p)) if f>>j&1]
        for a,b,d in combinations(i,3):
            A=[q[a],q[b],q[d]];D=det(A)
            if D:out.append([det([[1 if k==kk else r[kk] for kk in range(3)] for r in A])/D for k in range(3)]);break
        else: raise Exception
    return out
def det(M):
    a,b,c=M;return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
cnt=dict(star=0,nostar=0,plane=0,bad=0,v=0,degenerate_polytope=0)
sizes={}
while time.process_time()-t0<T:
    kind=random.randrange(4)
    if kind==0: p=[list(map(Fr,x)) for x in random.sample([(a,b,c) for a in range(3) for b in range(3) for c in range(3)],random.randint(4,12))]
    else: p=[[Fr(random.randint(-6,6)) for _ in range(3)] for _ in range(random.randint(4,8))]
    p=[list(x) for x in {tuple(x) for x in p}]
    if len(p)<4 or not rank4(p):continue
    p,F=hull3(p)
    if kind>=2:
        p=polar(p,F);p,F=hull3(p)
    n=len(p)
    if n>12:continue
    deg=[sum(f>>i&1 for f in F) for i in range(n)];d3=[i for i in range(n) if deg[i]==3]
    if not d3:continue
    k=random.randint(1,len(d3));D=set(random.sample(d3,k))
    E=[(i,j) for i in range(n) for j in range(i) if sum((f>>i&1)&(f>>j&1) for f in F)==2]
    pts=[None if i in D else p[i]+[Fr(0)] for i in range(n)];rows=list(F);nx={o:[] for o in D};lab=n
    for i,j in E:
        if i in D and j in D:
            l=Fr(random.randint(1,9),10);pts.append([l*p[i][c]+(1-l)*p[j][c] for c in range(3)]+[Fr(0)])
            rows=[r|(1<<lab) if (r>>i&1)and(r>>j&1) else r for r in rows];nx[i].append(lab);nx[j].append(lab);lab+=1
        elif i in D:nx[i].append(j)
        elif j in D:nx[j].append(i)
    if lab>17:continue
    star=all(bin(r).count('1')>=4 for r in rows if any(r>>o&1 for o in D))
    a=[Fr(random.randint(-9,9)) for _ in range(3)]+[Fr(1)];eps=Fr(random.randint(1,9),10)
    for o in D:pts[o]=[(1-eps)*p[o][c]+eps*a[c] for c in range(3)]+[eps]
    pts.append(a);W=[pts[i][:3] for i in range(lab) if i not in D]
    flat=not (len(W)>=4 and rank4(W))
    if flat:
        cnt['plane']+=1;assert not star;continue
    want={r|(1<<lab) for r in rows}|{sum(1<<i for i in range(lab) if i not in D)}|{(1<<o)|sum(1<<i for i in nx[o]) for o in D}
    got=set(facets(pts,4));cnt['star' if star else 'nostar']+=1;cnt['v']+=lab>n
    g2=sum(bin(f).count('1') for f in got)-3*(lab+1+len(got))+10
    if got!=want or g2!=0:cnt['bad']+=1;print('BAD',p,D,star,got^want)
    sizes[lab+1]=sizes.get(lab+1,0)+1
print(cnt,'number of points:',dict(sorted(sizes.items())))
