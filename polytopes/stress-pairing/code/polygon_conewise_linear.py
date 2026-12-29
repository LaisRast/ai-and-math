"""
The second description of the pairing for polygons: for a cone over a convex t-gon and theta in Q^t let
lam_i be the linear form with the values theta on V_{i-1}, V_i, V_{i+1}; then lam_{i+1} - lam_i = b_i H_i,
b is in Dep(H), and <a, b> = - sum_i a_i theta_i for all a in Dep(V).  One random cone and 5 random
theta for each t = 4, ..., 9.

  python3 polygon_conewise_linear.py      (1 second; pure Python)
"""
import sys
from fractions import Fraction as Fr
import random, itertools
def cross(u,v): return [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]
def dot(u,v): return sum(x*y for x,y in zip(u,v))
def solve3(A,b):
    # Cramer
    def det(M): return dot(M[0],cross(M[1],M[2]))
    d=det(A); out=[]
    for c in range(3):
        M=[[ (b[r] if cc==c else A[r][cc]) for cc in range(3)] for r in range(3)]
        out.append(det(M)/d)
    return out
def nullspace(rows,n):
    M=[r[:] for r in rows]; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; M[r]=[x/M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: M[i]=[x-M[i][c]*y for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
    free=[c for c in range(n) if c not in piv]; basis=[]
    for fcol in free:
        v=[Fr(0)]*n; v[fcol]=Fr(1)
        for i,c in enumerate(piv): v[c]=-M[i][fcol]
        basis.append(v)
    return basis
random.seed(7); allok=True
for t in range(4,10):
    # convex polygon: points on parabola, scaled rays
    xs=sorted(random.sample(range(-20,20),t))
    pts=[(Fr(x),Fr(x*x)) for x in xs]
    # cyclic order of convex position on a parabola is the sorted order
    V=[[p[0]*s,p[1]*s,s] for p,s in zip(pts,[Fr(random.randint(1,5)) for _ in pts])]
    H=[]
    for i in range(t):
        h=cross(V[i],V[(i+1)%t]); 
        sgn=1 if dot(h,V[(i+2)%t])>0 else -1
        m=Fr(random.randint(1,4))
        H.append([sgn*m*x for x in h])
    assert all(dot(H[i],V[k])>=0 for i in range(t) for k in range(t))
    depV=nullspace([[V[i][c] for i in range(t)] for c in range(3)],t)
    assert len(depV)==t-3
    ok=True
    for _ in range(5):
        f=[Fr(random.randint(-9,9)) for _ in range(t)]
        lam=[solve3([V[(i-1)%t],V[i],V[(i+1)%t]],[f[(i-1)%t],f[i],f[(i+1)%t]]) for i in range(t)]
        b=[]
        for i in range(t):
            d=[x-y for x,y in zip(lam[(i+1)%t],lam[i])]
            bi=dot(d,V[(i+2)%t])/dot(H[i],V[(i+2)%t])
            assert d==[bi*x for x in H[i]]
            b.append(bi)
        assert [sum(b[i]*H[i][c] for i in range(t)) for c in range(3)]==[0,0,0]
        for a in depV:
            X=[0,0,0]; val=Fr(0)
            for i in range(t):
                X=[x+a[i]*v for x,v in zip(X,V[i])]
                val+=b[i]*dot(H[i],X)
            ok &= (val==-sum(a[i]*f[i] for i in range(t)))
    print(t,"ok" if ok else "FAIL"); allok &= ok
print("polygon_conewise_linear: t = 4..9, the identity for 5 random theta each: %s" % allok)
sys.exit(0 if allok else 1)
