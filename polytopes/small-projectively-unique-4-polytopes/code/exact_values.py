from fractions import Fraction as Fr
from math import gcd,lcm
# field Q(x), 4x^3=7x+4
class K:
    __slots__='c'
    def __init__(s,*c): s.c=tuple(Fr(a) for a in (list(c)+[0,0,0])[:3])
    def __add__(s,o): o=k(o); return K(*[a+b for a,b in zip(s.c,o.c)])
    __radd__=__add__
    def __neg__(s): return K(*[-a for a in s.c])
    def __sub__(s,o): return s+(-k(o))
    def __rsub__(s,o): return k(o)-s
    def __mul__(s,o):
        o=k(o); p=[Fr(0)]*5
        for i,a in enumerate(s.c):
            for j,b in enumerate(o.c): p[i+j]+=a*b
        for d in(4,3):
            a=p[d]; p[d]=0; p[d-2]+=a*Fr(7,4); p[d-3]+=a
        return K(*p[:3])
    __rmul__=__mul__
    def inv(s):
        M=[[ (s*K(*[int(i==j) for i in range(3)])).c[r] for j in range(3)]+[Fr(int(r==0))] for r in range(3)]
        for i in range(3):
            p=next(r for r in range(i,3) if M[r][i]); M[i],M[p]=M[p],M[i]
            M[i]=[a/M[i][i] for a in M[i]]
            for r in range(3):
                if r!=i: M[r]=[a-M[r][i]*b for a,b in zip(M[r],M[i])]
        return K(*[M[r][3] for r in range(3)])
    def __truediv__(s,o): return s*k(o).inv()
    def z(s): return not any(s.c)
    def iv(s):
        l=h=s.c[0]
        for a,(p,q) in((s.c[1],(LO,HI)),(s.c[2],(LO*LO,HI*HI))):
            l+=min(a*p,a*q);h+=max(a*p,a*q)
        return l,h
    def sgn(s):
        if s.z(): return 0
        l,h=s.iv(); assert l>0 or h<0; return 1 if l>0 else -1
    def __float__(s): return float(s.iv()[0])
    def __repr__(s): return "+".join(f"{a}*x^{i}" for i,a in enumerate(s.c) if a) or "0"
def k(o): return o if isinstance(o,K) else K(o)
LO,HI=Fr(3,2),Fr(8,5)
for _ in range(400):
    m=(LO+HI)/2
    if 4*m**3-7*m-4<0: LO=m
    else: HI=m
x=K(0,1)
# coordinates: basis c0..c4, c5=c0-c1+c2-c3+c4
def red(v):
    v=[k(a) for a in v]; t=v[5]; return [v[0]+t,v[1]-t,v[2]+t,v[3]-t,v[4]+t]
def comb(d,i):
    v=[K(0)]*6
    for j,a in d.items(): v[(i+j)%6]+=k(a)
    return red(v)
V={}
for i in range(6):
    V['a%d'%i]=comb({0:x+3+k(2)/x,3:-x,5:1},i)
    V['b%d'%i]=comb({0:1+x,3:-x,5:2*(1+x)},i)
    V['c%d'%i]=comb({0:1},i)
for i in range(3): V['d%d'%i]=comb({0:1,1:-(1+x),2:2*x*x+4*x+3,4:-x,5:2*(1+x)*(1+x)},i)
def val(h,v): return sum((a*b for a,b in zip(h,v)),K(0))
def null(rows,n):
    M=[r[:] for r in rows]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if not M[i][c].z()),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; q=M[r][c].inv(); M[r]=[a*q for a in M[r]]
        for i in range(len(M)):
            if i!=r and not M[i][c].z():
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; assert len(free)==1,free
    s=[K(0)]*n; s[free[0]]=K(1)
    for i,c in enumerate(piv): s[c]=-M[i][free[0]]
    return s
def form(*n):
    h=null([V[a] for a in n],5); s=val(h,V['c1']).sgn(); assert s; h=[a*s for a in h]
    # make h(c1)=1 -> later choose
    return h
def meet(p,q,h): # point p*|h(q)| + q*|h(p)| 
    a,b=val(h,V[p]),val(h,V[q]); assert a.sgn()*b.sgn()<0,(p,q)
    # p + t q, t=-a/b >0
    t=-a/b; return [u+t*w for u,w in zip(V[p],V[q])],t
T={}
# v0 = a1 + t b1 in span(a0,a2,c2)
s=null([[V[n][r]*g for n,g in(('a1',1),('b1',1),('a0',-1),('a2',-1),('c2',-1))] for r in range(5)],5)
t=s[1]/s[0]; assert t.sgn()>0; T['v0']=('a1','b1',t); V['v0']=[u+t*w for u,w in zip(V['a1'],V['b1'])]
H={}
def add(nm,p,q,h):
    V[nm],t=meet(p,q,H[h]); T[nm]=(p,q,t)
H['h0']=form('a3','b3','d1','v0')
for a in(('v1','a1','a2'),('v2','a2','b2'),('w','a2','c2'),('v3','b1','c0')): add(*a,'h0')
H['h1']=form('a0','a2','c2','v3')
H['h2']=form('c4','d2','v2','w')
for a in(('v4','a3','b3'),('v5','b3','c2'),('v6','b3','d0')): add(*a,'h2')
H['h3']=form('a4','c4','v4','v6')
H['h4']=form('v1','v3','v4','v5')
for a in(('v7','w','c2'),('v8','w','d2'),('v9','w','v0'),('v10','w','v2')): add(*a,'h4')
if __name__=='__main__':
    for n,t in T.items(): print(n,t[0],'+ t',t[1],' t=',t[2],float(t[2]))
    names=[n for n in V if n not in('a2','b1','b3','w')]; assert len(names)==29
    pos=0;zero=0
    for h in H:
        print(h,[ (str(val(H[h],V['c%d'%j])),round(float(val(H[h],V['c%d'%j])),4)) for j in range(6)])
        z=[n for n in names if val(H[h],V[n]).z()]; zero+=len(z); ps=[n for n in names if val(H[h],V[n]).sgn()>0]; pos+=len(ps); assert len(z)+len(ps)==29
        print('  zeros',z,' min pos',min(float(val(H[h],V[n])) for n in ps))
        print('  negative at',[n for n in V if val(H[h],V[n]).sgn()<0])
    print(pos,zero)
