"""Normal form of a gluing: exact test for random gluings in dimension 3, 4, 5, and the moves of the hypersimplices.

  python3 gluing_normal_form.py [SEED]          (seed 1 is used in the text; about 2 seconds)

Two given cones over the pieces are moved into the position with given numbers c_i (c_i = 0 on M, c_i > 0 off M).
The program checks that every facet of the gluing has a form that vanishes on it and is positive at all other
vectors, and that every vector is a vertex.  If one of the positive c_i is made negative, this has to fail.
Then it carries out the removal moves of Delta(m,2), m = 5, ..., 8, at T_1, ..., T_(m-1) and O_m.
"""
import itertools
import random
import sys
from fractions import Fraction as Fr
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def null(rows,n):
    A=[list(map(Fr,r)) for r in rows]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(A)) if A[i][c]!=0),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; q=A[r][c]; A[r]=[a/q for a in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]!=0:
                f=A[i][c]; A[i]=[a-f*b for a,b in zip(A[i],A[r])]
        piv.append(c); r+=1
        if r==len(A): break
    out=[]
    for f in range(n):
        if f in piv: continue
        v=[Fr(0)]*n; v[f]=Fr(1)
        for i,c in enumerate(piv): v[c]=-A[i][f]
        out.append(v)
    return out
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def form(V,F,n):
    N=null([V[i] for i in F],n); assert len(N)==1; h=N[0]
    s=[dot(h,V[i]) for i in V if i not in F]
    if all(x<0 for x in s): h=[-x for x in h]
    elif not all(x>0 for x in s): return None
    return h
def hyp(m):
    names=list(itertools.combinations(range(m),2))
    V={p:[Fr(int(i in p)) for i in range(m)] for p in names}
    F=[frozenset(p for p in names if i in p) for i in range(m)]+[frozenset(p for p in names if i not in p) for i in range(m)]
    return V,F            # vectors in R^m (cone form)
def pyr(V,F,a):
    n=len(next(iter(V.values())))
    W={k:v+[Fr(0)] for k,v in V.items()}; W[a]=[Fr(0)]*n+[Fr(1)]
    return W,[frozenset(V)]+[f|{a} for f in F]
def simp(n): 
    V={('s',i):[Fr(int(i==j)) for j in range(n)] for i in range(n)}
    return V,[frozenset(set(V)-{k}) for k in V]
def cube3():
    V={('c',)+p:[Fr(1)]+[Fr(x) for x in p] for p in itertools.product((-1,1),repeat=3)}
    V={k:v for k,v in V.items() if k!=('c',1,1,1)}   # cube minus a vertex: 7 vertices
    F=[frozenset(k for k in V if k[1+i]==s) for i in range(3) for s in(-1,1)]+[frozenset([('c',-1,1,1),('c',1,-1,1),('c',1,1,-1)])]
    return V,F
def solve(B,b):  # solve x*B=b, rows B basis
    n=len(B); A=[[B[j][i] for j in range(n)]+[b[i]] for i in range(n)]
    for c in range(n):
        p=next(i for i in range(c,n) if A[i][c]!=0); A[c],A[p]=A[p],A[c]
        q=A[c][c]; A[c]=[a/q for a in A[c]]
        for i in range(n):
            if i!=c and A[i][c]!=0: f=A[i][c]; A[i]=[a-f*g for a,g in zip(A[i],A[c])]
    return [A[i][n] for i in range(n)]
def frame(V,F,T,order,n):
    """coordinates: V_{n_i}->e_i, pole->e_0 with H_T(pole)=-1 ; returns V in coordinates (x_1..x_d, x_0)"""
    d=n-1; HT=form(V,T,n)
    A=[]
    for p in order:
        tau=T-{p}; G=[f for f in F if f!=T and tau<=f]; assert len(G)==1
        A.append((form(V,G[0],n),G[0]))
    z=null([a for a,_ in A],n)[0]; s=dot(HT,z); z=[-x/s for x in z]
    B=[V[p] for p in order]+[z]
    return {k:solve(B,v) for k,v in V.items()}, [g for _,g in A]
def glue(Q1,T1,Q2,T2,M,c,n):
    d=n-1; o1=sorted(T1,key=str); o2=sorted(T2,key=str); random.shuffle(o2)
    U1,G1=frame(*Q1,T1,o1,n); U2,G2=frame(*Q2,T2,o2,n)
    # Q1 has H=-x0>0. Q2: H^2=-x0'>0 must be -H: x0=-x0'. A1_i=x_i. A2_i = x_i + c_i H  =>  x_i = x_i' - c_i H, H = x0'
    s2=[Fr(random.randint(1,5)) for _ in range(d)]
    W={}
    for k,v in U1.items(): W[('n',o1.index(k)) if k in T1 else (1,k)]=v
    for k,v in U2.items():
        if k in T2: continue
        H=v[d]; W[(2,k)]=[v[i]-c[i]*H for i in range(d)]+[-v[d]]
    r1=lambda k:('n',o1.index(k)) if k in T1 else (1,k)
    r2=lambda k:('n',o2.index(k)) if k in T2 else (2,k)
    Fs=[]
    for f in Q1[1]:
        if f==T1 or f in [G1[i] for i in M]: continue
        Fs.append(frozenset(map(r1,f)))
    for f in Q2[1]:
        if f==T2 or f in [G2[i] for i in M]: continue
        Fs.append(frozenset(map(r2,f)))
    for i in M: Fs.append(frozenset(map(r1,G1[i]))|frozenset(map(r2,G2[i])))
    # vertex condition
    phi=lambda F,p:sum(p in f for f in F)
    vc=not any(all(j in M for j in range(d) if j!=i) and phi(Q1[1],o1[i])==d and phi(Q2[1],o2[i])==d for i in range(d))
    return W,Fs,vc
def ok(W,Fs,n):
    for f in Fs:
        N=null([W[i] for i in f],n)
        if len(N)!=1: return False
        if form(W,f,n) is None: return False
    # every x is a vertex: the facets at x meet only in x
    for x in W:
        S=set(W)
        for f in Fs:
            if x in f: S&=f
        if S!={x}: return False
    return True
def move1(Fs,v,d):
    st=[f for f in Fs if v in f]; assert len(st)==d
    N=frozenset().union(*st); T=frozenset(x for x in N if x!=v and sum(x in f for f in st)==d-1)
    q=sum(len(f)==d for f in st)
    return [f for f in Fs if v not in f]+[f-{v} for f in st if len(f)>d]+[T],q
def polar(Fs):
    V=frozenset().union(*Fs); return [frozenset(i for i,f in enumerate(Fs) if v in f) for v in V]
if __name__=='__main__':
    total=[0,0,0]
    for d in (3,4,5):
        n=d+1
        pool=[simp(n)]
        if d>=4: pool.append(hyp(n))
        a=cube3()
        for i in range(d-3): a=pyr(*a,('a',i))
        pool.append(a)
        if d==5: pool.append(pyr(*hyp(5),'a0'))
        for t in range(14 if d<5 else 8):
            Q1,Q2=random.choice(pool),random.choice(pool)
            T1=random.choice([f for f in Q1[1] if len(f)==d]); T2=random.choice([f for f in Q2[1] if len(f)==d])
            M=set(random.sample(range(d),random.randint(0,d)))
            c=[Fr(0) if i in M else Fr(random.randint(1,9),random.randint(1,9)) for i in range(d)]
            W,Fs,vc=glue(Q1,T1,Q2,T2,M,c,n); r=ok(W,Fs,n)
            # a negative c_i must fail
            bad=None
            if len(M)<d:
                j=next(i for i in range(d) if i not in M); c2=list(c); c2[j]=-Fr(1,100)
                W2,Fs2,_=glue(Q1,T1,Q2,T2,M,c2,n); bad=ok(W2,Fs2,n)
            f0,fd=len(W),len(Fs); inc=sum(map(len,Fs))
            idt=(inc==(d-1)*(f0+fd)-(d+1)*(d-2)) if vc else None
            assert r==vc and not bad and idt in (None,True)
            total[0]+=1; total[1]+=vc; total[2]+=bad is not None
    print('gluings %d; vertex condition holds for %d, and exactly these are realized; negative c_i tried %d times, never realized'%tuple(total[:3]))
    # hypersimplex: moves of type II at T_1..T_{m-1}, then O_m, keeping T_m
    for m in (5,6,7,8):
        V,F=hyp(m); d=m-1
        # polar: nodes = facets ; type II at facet = move1 in polar at that node
        P=[frozenset(i for i,f in enumerate(F) if v in f) for v in V]; qs=[]
        for node in list(range(m-1))+[2*m-1]:
            P,q=move1(P,node,d); qs.append(q)
        print('Delta(%d,2)'%m,'q:',qs,'end: vertices',len(P),'facets',len(frozenset().union(*P)), 'T_m kept',any(m-1 in f for f in P))
