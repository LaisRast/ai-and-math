"""
The last sentences of the example "product of two triangles": the exchange of the two factors maps the
rule for the paths ("the chord from (i, j) to (i+1, j +- 1) runs through (i+1, j)") to the rule "the chord
from (i, j) to (i +- 1, j+1) runs through (i, j+1)", and the chain Y to a bounding chain for that rule, for
which the three triangles G''_i contribute 2/3 each and the other 2-faces contribute 0.

  python3 check_example_mirror.py         (1 second; pure Python)
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
def V(i,j):
    v=[Fr(0)]*5; v[i]=Fr(1)
    if j>0: v[2+j]=Fr(1)
    return v
# a_i, b_j are not in W; use differences. A(i,k)=a_i-a_k, and V's.
X=[[Fr(int(c==i)) for c in range(5)] for i in range(3)]
Yf=[[Fr(1),Fr(1),Fr(1),Fr(-1),Fr(-1)],[Fr(0)]*3+[Fr(1),Fr(0)],[Fr(0)]*3+[Fr(0),Fr(1)]]
PAIRS=list(combinations(range(5),2))
def wedge(a,b): return [a[p]*b[q]-a[q]*b[p] for p,q in PAIRS]
def add(a,b,s=1): return [x+s*y for x,y in zip(a,b)]
def sc(s,a): return [s*x for x in a]
def dot(a,b): return sum(x*y for x,y in zip(a,b))
Z=[Fr(0)]*10; m=lambda i:i%3
eps=lambda i,k:{0:0,1:1,2:-1}[(k-i)%3]
def cyc(rule):
    z={}
    def addz(k,v): z[k]=add(z.get(k,Z),v)
    for i in range(3):
        for j in range(3):
            for dj in (1,-1):
                L=eps(i,i+1)*eps(j,j+dj)
                coef=sc(Fr(L),wedge(V(i,j),V(m(i+1),m(j+dj))))   # chord (i,j)->(i+1,j+dj)
                if rule=='example_rule':      # through (i+1,j)
                    corner=(m(i+1),j)
                elif rule=='third_rule':    # through (i,j+dj)
                    corner=(i,m(j+dj))
                elif rule=='mirror':         # image of first rule under swap of factors
                    corner=(i,m(j+1)) if dj==1 else (m(i+1),j)
                # path (i,j)->corner->(i+1,j+dj)
                pts=[(i,j),corner,(m(i+1),m(j+dj))]
                for (p,q) in zip(pts,pts[1:]):
                    if p[1]==q[1]:   # horizontal
                        if m(p[0]+1)==q[0]: addz(('h',p[0],p[1]),coef)
                        else: addz(('h',q[0],q[1]),sc(-1,coef))
                    else:
                        if m(p[1]+1)==q[1]: addz(('v',p[0],p[1]),coef)
                        else: addz(('v',q[0],q[1]),sc(-1,coef))
    return z
def bdry(Ysq,Yt1,Yt2):
    bd={}
    def addb(k,v): bd[k]=add(bd.get(k,Z),v)
    for (i,j),s in Ysq.items():
        addb(('h',i,j),s); addb(('v',m(i+1),j),s); addb(('h',i,m(j+1)),sc(-1,s)); addb(('v',i,j),sc(-1,s))
    for j in range(3):
        for i in range(3): addb(('h',i,j),Yt1[j])
    for i in range(3):
        for j in range(3): addb(('v',i,j),Yt2[i])
    return bd
def same(a,b):
    ks=set(a)|set(b)
    return all(a.get(k,Z)==b.get(k,Z) for k in ks)
# the chain Y of the example
def g(j): return add(add(V(0,j),V(0,m(j+1))),sc(2,V(0,m(j-1))),-1)
Ysq={(i,j):sc(Fr(1,3),wedge(V(i,j),g(j))) for i in range(3) for j in range(3)}
Yt1={j:sc(Fr(2,3),wedge(add(V(0,1),V(0,0),-1),add(V(0,2),V(0,0),-1))) for j in range(3)}
Yt2={i:sc(Fr(2,3),wedge(add(V(m(i-1),0),V(i,0),-1),add(add(V(i,0),V(i,1)),V(i,2)))) for i in range(3)}
c1=same(bdry(Ysq,Yt1,Yt2),cyc('example_rule'))
print("Y bounds z(rule of the example):",c1)
# mirror chain: swap sigma (i,j)->(j,i). sigma G_ij (oriented (i,j),(i+1,j),(i+1,j+1)) = square G_ji with opposite orientation;
# sigma G'_j = G''_j, sigma G''_i = G'_i with matching orientations.
def gs(i): return add(add(V(i,0),V(m(i+1),0)),sc(2,V(m(i-1),0)),-1)   # a_i+a_{i+1}-2a_{i-1}
Ysq_m={(i,j):sc(Fr(-1,3),wedge(V(i,j),gs(i))) for i in range(3) for j in range(3)}
Yt2_m={i:sc(Fr(2,3),wedge(add(V(1,0),V(0,0),-1),add(V(2,0),V(0,0),-1))) for i in range(3)}
Yt1_m={j:sc(Fr(2,3),wedge(add(V(0,m(j-1)),V(0,j),-1),add(add(V(0,j),V(1,j)),V(2,j)))) for j in range(3)}
bm=bdry(Ysq_m,Yt1_m,Yt2_m)
c2=same(bm,cyc('mirror'))
print("mirror chain bounds z(mirror rule):",c2)
c3=same(bm,cyc('third_rule'))
print("mirror chain bounds z(rule 'through (i,j+-1)'):",c3)
# contributions of mirror chain
sq=sum(dot(Ysq_m[(i,j)],wedge(X[m(i-1)],Yf[m(j-1)])) for i in range(3) for j in range(3))
t1=sum(dot(Yt1_m[j],wedge(Yf[m(j+1)],Yf[m(j-1)])) for j in range(3))
t2=[dot(Yt2_m[i],wedge(X[m(i+1)],X[m(i-1)])) for i in range(3)]
print("mirror chain: squares",sq,"G'",t1,"G''",t2)
ok = c1 and c2 and (not c3) and sq == 0 and t1 == 0 and t2 == [Fr(2, 3)] * 3
print("check_example_mirror: Y bounds for the rule of the example, the mirror chain bounds for the mirror rule "
      "(not for the rule 'through (i,j+-1)'), contributions 0, 0, 3 x 2/3: %s" % ok)
sys.exit(0 if ok else 1)
