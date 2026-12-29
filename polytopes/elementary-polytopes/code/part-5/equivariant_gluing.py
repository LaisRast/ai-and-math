"""Dimensions of realization spaces, and the equivariant gluing, with exact arithmetic.

  python3 equivariant_gluing.py dim     dimension of the space of cones at one realization, for the polytopes of the table
  python3 equivariant_gluing.py sym     the construction in the proof of the theorem on equivariant gluing

"dim": the rank of the differentials of the incidence equations is computed modulo the prime 2^31 - 1.  Printed
are N found from the rank, N = lambda - d - 1 + j, and whether the equations are independent.
"sym": the central pieces are the octahedron, the 4-simplex and Delta(5,2), and all their simplex facets are seams.
Runs marked "naive" or "neg" use wrong forms on purpose (the form of a neighbouring seam in place of the sum of two forms,
and negative c).  They have to fail, except "neg" with M = all, where all c are 0.  The program does not use gluing_normal_form.py.
"""
import itertools
import sys
from fractions import Fraction as Fr
def rref(rows):
    A=[list(map(Fr,r)) for r in rows]; piv=[]; r=0
    for c in range(len(A[0])):
        p=next((i for i in range(r,len(A)) if A[i][c]),None)
        if p is None: continue
        A[r],A[p]=A[p],A[r]; q=A[r][c]; A[r]=[a/q for a in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]:
                f=A[i][c]; A[i]=[a-f*b for a,b in zip(A[i],A[r])]
        piv.append(c); r+=1
        if r==len(A): break
    return A[:r],piv
def normal(vs):
    n=len(vs[0]); R,p=rref(vs)
    if len(p)!=n-1: return None
    f=[c for c in range(n) if c not in p][0]; h=[Fr(0)]*n; h[f]=Fr(1)
    for i,c in enumerate(p): h[c]=-R[i][f]
    return h
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def form(V,F):
    h=normal([V[i] for i in F])
    if h is None: return None
    s=[dot(h,V[x]) for x in V if x not in F]
    if all(t>0 for t in s): return h
    if all(t<0 for t in s): return [-t for t in h]
    return None
def solve(A,b):   # A x = b, A square invertible
    R,p=rref([list(r)+[t] for r,t in zip(A,b)]); assert p==list(range(len(A)))
    return [r[-1] for r in R]
def check(V,Fs):
    """exact: every F spans a supporting hyperplane with exactly its vertices, every ridge is in two facets, every x a vertex"""
    for F in Fs:
        if form(V,F) is None: return 'facet fails'
    for x in V:
        S=set(V)
        for F in Fs:
            if x in F: S&=F
        if S!={x}: return 'not a vertex'
    n=len(next(iter(V.values()))); cnt={}
    for F,G in itertools.combinations(Fs,2):
        I=F&G
        if len(I)>=n-2 and len(rref([V[i] for i in I])[1])==n-2: cnt[I]=cnt.get(I,0)+1
    # each facet: its ridges must close up: ridge polytope boundary is checked by (codim 2 faces of F each in two ridges)
    for F in Fs:
        rd=[F&G for G in Fs if G!=F and (F&G) in cnt]
        c2={}
        for a,b in itertools.combinations(rd,2):
            I=a&b
            if n-3==0: continue
            if len(I)>=n-3 and len(rref([V[i] for i in I])[1])==n-3: c2.setdefault(I,set()).update([a,b])
        if n>3:
            for a in rd:
                # a has at least n-2 codim-1 faces among c2
                if sum(a in s for s in c2.values())<n-2: return 'not closed'
    return 'ok' if all(v==1 for v in cnt.values()) else 'ridge in >2'
def glue_sym(V0,F0,G,seams,leaf,M,mode='report'):
    """V0: central vectors (dict), G: list of permutations of vert B0 acting by permuting coordinates via act;
    seams: list of frozensets; leaf=(VL,FL,TL,ident) ident(S,g)->dict from TL vertices to S; M: set of ridges"""
    n=len(next(iter(V0.values())))
    H={F:form(V0,F) for F in F0}
    # normalise the forms so that H is invariant: scale by value sum over all vertices (an invariant quantity)
    for F in H:
        s=sum(dot(H[F],v) for v in V0.values()); H[F]=[t/s for t in H[F]]
    W={('0',x):v for x,v in V0.items()}; parts=[]; link=[]
    for F in F0:
        if F not in seams: parts.append((('0',F),frozenset(('0',x) for x in F)))
    VL,FL,TL,ident=leaf
    HL={F:form(VL,F) for F in FL}
    for S in seams:
        idm=ident(S); inv={b:a for a,b in idm.items()}
        order=sorted(S)
        rows=[];rhsforms=[]
        for p in order:
            rho=S-{p}; N=[F for F in F0 if F!=S and rho<=F]; assert len(N)==1; N=N[0]
            B=[a+b for a,b in zip(H[S],H[N])] if N in seams else H[N]
            if mode=='naive' and N in seams: B=H[N]
            t=dot(B,V0[p]); B=[a/t for a in B]
            c=Fr(0) if rho in M else Fr(1)
            if mode=='neg': c=-c if c else Fr(0)
            A=[a+c*b for a,b in zip(B,H[S])]
            tl=TL-{inv[p]}; g=[F for F in FL if F!=TL and tl<=F]; assert len(g)==1; g=g[0]
            t=dot(HL[g],VL[inv[p]]); rows.append((A,[a/t for a in HL[g]],g,rho,N))
        # leaf vector y: unknown image u with A_rho(u)=A^L_rho(y), H_S(u)=-H_T(y)
        # scale of the leaf's H_T: invariant normalisation
        s=sum(dot(HL[TL],v) for v in VL.values())
        mat=[r[0] for r in rows]+[H[S]]
        for y,v in VL.items():
            u=solve(mat,[dot(r[1],v) for r in rows]+[-dot(HL[TL],v)/s])
            if y in TL: assert u==list(V0[idm[y]]),(u,V0[idm[y]])
            else: W[(S,y)]=u
        nm=lambda y:('0',idm[y]) if y in TL else (S,y)
        for F in FL:
            if F!=TL: parts.append(((S,F),frozenset(nm(y) for y in F)))
        for A,_,g,rho,N in rows:
            if rho in M:
                if N in seams: link.append(((S,g),('seam',rho)))
                else: link.append(((S,g),('0',N)))
    par={k:k for k,_ in parts}
    def fd(k):
        par.setdefault(k,k)
        while par[k]!=k: k=par[k]
        return k
    for a,b in link: par[fd(a)]=fd(b)
    cl={}
    for k,s in parts: cl[fd(k)]=cl.get(fd(k),frozenset())|s
    return W,list(cl.values())
def invariant(W,perms):  # coordinate permutations (as maps on coordinate index, sign) preserve the set of rays exactly as vectors
    S={tuple(v) for v in W.values()}
    return len(S)==len(W) and all({tuple(s[i]*v[p[i]] for i in range(len(p))) for v in S}==S for p,s in perms)
def hyp(m):
    nm=list(itertools.combinations(range(m),2))
    return ({p:[Fr(int(i in p)) for i in range(m)] for p in nm},
            [frozenset(p for p in nm if i in p) for i in range(m)]+[frozenset(p for p in nm if i not in p) for i in range(m)])
def simplex(n):
    return {i:[Fr(int(i==j)) for j in range(n)] for i in range(n)},[frozenset(set(range(n))-{i}) for i in range(n)]
def inc_rank_N(V,Fs,j):
    """independent dimension count: tangent space of {H_F(V_x)=0} mod GL and rescalings, rank mod a prime"""
    n=len(next(iter(V.values()))); P=2**31-1; xs=list(V); H=[form(V,F) for F in Fs]
    md=lambda q:q.numerator%P*pow(q.denominator,-1,P)%P
    nc=n*(len(xs)+len(Fs)); rows=[]
    for a,F in enumerate(Fs):
        for x in F:
            i=xs.index(x); r=[0]*nc
            for k in range(n): r[n*i+k]=md(Fr(H[a][k])); r[n*(len(xs)+a)+k]=md(Fr(V[x][k]))
            rows.append(r)
    rk=0
    for c in range(nc):
        p=next((i for i in range(rk,len(rows)) if rows[i][c]),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]; q=pow(rows[rk][c],-1,P); rr=[t*q%P for t in rows[rk]]; rows[rk]=rr
        for i in range(rk+1,len(rows)):
            f=rows[i][c]
            if f: rows[i]=[(s-f*t)%P for s,t in zip(rows[i],rr)]
        rk+=1
    N=nc-rk-n*n-(len(xs)+len(Fs)-j)
    lam=len(xs)+len(Fs)-2*n
    return N, lam-n+j, rk==len(rows)
def joins(V,Fs):
    par={x:x for x in V}
    def fd(k):
        while par[k]!=k: k=par[k]
        return k
    for F in Fs:
        o=[x for x in V if x not in F]
        for x in o[1:]: par[fd(x)]=fd(o[0])
    return len({fd(x) for x in V})
def rep(name,W,Fs,perms=None):
    j=joins(W,Fs)
    print(name,'f0,fd-1=',len(W),len(Fs),'check:',check(W,Fs),'' if perms is None else 'G-invariant: %s'%invariant(W,perms),
          'N(tangent count), lambda-d-1+j, independent:',inc_rank_N(W,Fs,j) if check(W,Fs)=='ok' and len(W)+len(Fs)<60 else '-',flush=True)
if __name__=='__main__':
    part=sys.argv[1]
    if part=='dim':
        V,F=hyp(5); rep('Delta(5,2)',V,F)
        t,Ft=simplex(4)
        pr={(i,s):t[i]+[Fr(s)] for i in range(4) for s in(0,1)}
        rep('prism over tetrahedron',pr,[frozenset((i,s) for i in range(4)) for s in(0,1)]+[frozenset((i,s) for i in range(4) if i!=k for s in (0,1)) for k in range(4)])
        def pyr(V,F,a):
            n=len(next(iter(V.values()))); W={k:v+[Fr(0)] for k,v in V.items()}; W[a]=[Fr(0)]*n+[Fr(1)]
            return W,[frozenset(V)]+[f|{a} for f in F]
        sq={(a,b):[Fr(1),Fr(a),Fr(b)] for a in(-1,1) for b in(-1,1)}; Fq=[frozenset(k for k in sq if k[i]==s) for i in(0,1) for s in(-1,1)]
        p1=pyr(sq,Fq,'u'); rep('square pyramid d=3',*p1); rep('pyr(square pyramid) d=4',*pyr(*p1,'w'))
        cu={p:[Fr(1)]+[Fr(x) for x in p] for p in itertools.product((-1,1),repeat=3)}; Fc=[frozenset(k for k in cu if k[i]==s) for i in range(3) for s in(-1,1)]
        rep('cube',cu,Fc); rep('pyr(cube)',*pyr(cu,Fc,'w'))
        s4,F4=simplex(5); bp=dict(s4); bp['v']=[Fr(1)]*4+[Fr(-1)]
        rep('bipyramid over tetrahedron',bp,[F for F in F4 if F!=frozenset(range(4))]+[frozenset(set(range(4))-{i}|{'v'}) for i in range(4)])
        V,F=hyp(6); rep('Delta(6,2)',V,F)
    if part=='sym':
        # d=3, B0 = octahedron, all 8 triangles are seams, group B_3 (order 48, coordinate permutations and signs)
        oc={(i,s):[Fr(1)]+[Fr(s if k==i else 0) for k in range(3)] for i in range(3) for s in(-1,1)}
        Fo=[frozenset((i,s[i]) for i in range(3)) for s in itertools.product((-1,1),repeat=3)]
        B3=[((0,)+tuple(q+1 for q in p),(1,)+s) for p in itertools.permutations(range(3)) for s in itertools.product((-1,1),repeat=3)]
        sx,Fs=simplex(4); T=frozenset(range(3))
        id3=lambda S:dict(zip(range(3),sorted(S)))
        edges={frozenset(e) for f in Fo for e in itertools.combinations(f,2)}
        for nm,M in (('M=0',set()),('M=all',edges)):
            for mode in ('report','naive','neg'):
                W,Fs2=glue_sym(oc,Fo,None,set(Fo),(sx,Fs,T,id3),M,mode); print('oct+8 tetrahedra',nm,mode); rep('  ',W,Fs2,B3)
        # leaves octahedra (glued along a triangle), stabilizer S3 acts on the leaf
        Tl=Fo[-1]; idl=lambda S:dict(zip(sorted(Tl),sorted(S)))
        for nm,M in (('M=0',set()),('M=all',edges)):
            W,Fs2=glue_sym(oc,Fo,None,set(Fo),(oc,Fo,Tl,idl),M); rep('oct+8 octahedra '+nm,W,Fs2,B3)
        # d=4, B0 = simplex, all 5 facets seams; M = one D5-orbit of triangles, all, none; leaves simplices or Delta(5,2)
        s4,F4=simplex(5); tri=[frozenset(c) for c in itertools.combinations(range(5),3)]
        cons={t for t in tri if any(t==frozenset(((i,(i+1)%5,(i+2)%5))) for i in range(5))}
        one=(1,)*5; S5=[(p,one) for p in itertools.permutations(range(5))]
        D5=[(tuple((e*i+k)%5 for i in range(5)),one) for e in(1,-1) for k in range(5)]
        hV,hF=hyp(5); hT=hF[4]
        for nm,M,Gp in (('M=0',set(),S5),('M=all',set(tri),S5),('M=consecutive',cons,D5),('M=others',set(tri)-cons,D5)):
            W,Fs2=glue_sym(s4,F4,None,set(F4),(s4,F4,F4[4],lambda S:dict(zip(range(4),sorted(S)))),M); rep('simplex+5 simplices '+nm,W,Fs2,Gp)
            W,Fs2=glue_sym(s4,F4,None,set(F4),(hV,hF,hT,lambda S:{(i,4):x for i,x in enumerate(sorted(S))}),M); rep('simplex+5 Delta(5,2) '+nm,W,Fs2,Gp)
        # mixed: B0 = Delta(5,2), seams T_1..T_5, N_rho octahedra
        tr={F-{p} for F in hF[:5] for p in F}
        for nm,M in (('M=0',set()),('M=all',tr)):
            W,Fs2=glue_sym(hV,hF,None,set(hF[:5]),(s4,F4,F4[4],lambda S:dict(zip(range(4),sorted(S)))),M); rep('Delta(5,2)+5 simplices '+nm,W,Fs2,S5)
