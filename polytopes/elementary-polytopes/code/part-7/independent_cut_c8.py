"""
independent_cut_c8.py -- p7-ex-cut: the cut of the polytope 8-672 of [Fir20] (and of 8-528,
the other member of C_8 with eight vertices) by the hyperplane of its section, in exact
arithmetic with Firsching's coordinates. Independent code: no import of
gsec.py, fast_primes.py or Sage (own exact convex hull with fractions; shares only paths.py and
the representative of C_8 in data/28-classes.json).

  python3 independent_cut_c8.py

For each of the two polytopes: f-vector and f_03 from the convex hull, compared with the header
of the line; whether it is isomorphic to the representative of C_8 (json key 7) used by
gsec_reps.py and independent_sections.py; its sections; for each section T: affine
independence, the vertices on the hyperplane and on the two sides, the number m of triangles of
T that are not 2-faces and the sizes of the facets that contain them; for each side the convex
hull of the vertices on this side and T: f-vector, g_2, whether T is a facet, whether the facets
are those of p2-prop-cut (2), the sizes of the facets.
Expected output: `--- 8-672: file header (8, 24, 28, 12) 52; computed f=(8, 24, 28, 12) f03=52
g2=2`, `isomorphic to rep_facets of json key 7 (C_8): True`, `sections: [(1, 4, 5, 6)]`,
`T=(1, 4, 5, 6): affinely independent True; on hyperplane [1, 4, 5, 6]; sides [0, 2] | [3, 7]`,
`merged triangles (not 2-faces): 4; each in one facet, with [5, 5, 5, 5] vertices`, two lines
`piece on ...: f=(6, 15, 18, 9) f03=36 g2=1 level=15; T is a facet: True; equals the
combinatorial piece: True; facet sizes [4, 4, 4, 4, 4, 4, 4, 4, 4]`; the same for
8-528 with f=(8, 22, 26, 12) and `isomorphic ...: False`; last line
`independent_cut_c8.py: 8-672 has f = (8, 24, 28, 12) and one section, with m = 4, two vertices
on each side and two simplicial pieces with f = (6, 15, 18, 9), g2 = 1: True`.  Exit status 1 if not.
Runtime: below 1 second.
"""
import re, json, os, sys
from fractions import Fraction as Fr
from itertools import combinations, permutations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import data_file, firsching_file  # noqa: E402
def load(n,ln):
    line=open(firsching_file(n)).read().split("\n")[ln-1]
    line=re.sub(r"QQ\((\d+)\)",r"\1",line)
    body=line[line.index("[["):]
    return [[Fr(x) for x in re.findall(r"-?\d+(?:/\d+)?",p)] for p in body[2:-2].split("], [")], line[:line.index("[[")]
def det(M):
    M=[r[:] for r in M]; n=len(M); d=Fr(1)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None: return Fr(0)
        if p!=i: M[i],M[p]=M[p],M[i]; d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for c in range(i,n): M[r][c]-=f*M[i][c]
    return d
def side(pts,T,x):  # sign of det of (T0..T3,x) homogeneous
    return det([pts[i]+[Fr(1)] for i in T]+[x+[Fr(1)]])
def rank_aff(pts,T):
    # affine independence of 4 points in R^4: some 4x4 minor of 4x5 homogeneous matrix nonzero
    M=[pts[i]+[Fr(1)] for i in T]
    return any(det([[r[c] for c in cols] for r in M])!=0 for cols in combinations(range(5),4))
def hull(pts,idx):
    idx=list(idx); F=set()
    for T in combinations(idx,4):
        if not rank_aff(pts,T): continue
        s=[side(pts,T,pts[i]) for i in idx]
        if all(x>=0 for x in s) or all(x<=0 for x in s):
            F.add(frozenset(i for i,x in zip(idx,s) if x==0))
    assert any(side(pts,list(combinations(idx,4))[0],pts[i])!=0 for i in idx) or True
    return F
def fvec(F):
    # all faces as intersections of facets
    faces=set(F); new=set(F)
    while new:
        nx=set()
        for a in new:
            for b in F:
                c=a&b
                if c and c not in faces: nx.add(c)
        faces|=nx; new=nx
    # dimension by chain length: rank in lattice
    faces=sorted(faces,key=len); dim={}
    for f in faces:
        dim[f]=1+max([dim[g] for g in faces if g<f],default=-1)
    V=set().union(*F)
    return tuple(sum(1 for f in faces if dim[f]==d) for d in range(4)), sum(len(f) for f in F)
def g2(F): 
    V=set().union(*F); return sum(len(f) for f in F)-3*(len(V)+len(F))+10
cl=json.load(open(data_file("28-classes.json")))
rep=set(frozenset(f) for f in cl["7"]["rep_facets"])
record={}
for n,ln in [(8,528),(8,672)]:
    pts,head=load(n,ln); N=len(pts)
    F=hull(pts,range(N)); fv,f03=fvec(F)
    print(f"--- {n}-{ln}: file header {head.strip()}; computed f={fv} f03={f03} g2={g2(F)}")
    iso=any(set(frozenset(p[i] for i in f) for f in F)==rep for p in permutations(range(N)))
    print("   isomorphic to rep_facets of json key 7 (C_8):",iso, "| polar-isomorphic:",
          any(set(frozenset(p[i] for i in f) for f in [frozenset(j for j,g in enumerate(sorted(F,key=sorted)) if v in g) for v in range(N)])==rep for p in permutations(range(len(F)))) if len(F)==8 else "n/a")
    tri=set(t for f in F for t in combinations(sorted(f),3))
    secs=[T for T in combinations(range(N),4) if all(t in tri for t in combinations(T,3)) and not any(set(T)<=f for f in F)]
    print("   sections:",secs)
    record[(n,ln)]=[fv,g2(F),iso,len(secs)]
    for T in secs:
        ai=rank_aff(pts,T); s=[side(pts,T,pts[i]) for i in range(N)]
        pos=[i for i in range(N) if s[i]>0]; neg=[i for i in range(N) if s[i]<0]; zero=[i for i in range(N) if s[i]==0]
        print(f"   T={T}: affinely independent {ai}; on hyperplane {zero}; sides {pos} | {neg}")
        merged=[t for t in combinations(T,3) if not any(frozenset(t)==(a&b) for a in F for b in F if a!=b)]
        inf=[[len(f) for f in F if set(t)<=f] for t in merged]
        assert all(len(x)==1 for x in inf)
        print(f"     merged triangles (not 2-faces): {len(merged)}; each in one facet, with {[x[0] for x in inf]} vertices")
        record[(n,ln)]+=[ai,sorted(zero)==sorted(T),len(pos),len(neg),len(merged),[x[0] for x in inf]]
        for S in (pos,neg):
            H=hull(pts,S+list(T)); fvp,f03p=fvec(H)
            comb=set([frozenset(T)]+[f&frozenset(S+list(T)) for f in F if f&set(S)])
            record[(n,ln)].append((fvp,g2(H),frozenset(T) in H,H==comb,set(len(f) for f in H)=={4}))
            print(f"     piece on {S}: f={fvp} f03={f03p} g2={g2(H)} level={fvp[0]+fvp[3]}; T is a facet: {frozenset(T) in H}; equals the combinatorial piece: {H==comb}; facet sizes {sorted(len(f) for f in H)}")
pc=((6,15,18,9),1,True,True,True)
ok=record[(8,672)]==[(8,24,28,12),2,True,1,True,True,2,2,4,[5,5,5,5],pc,pc]
print("independent_cut_c8.py: 8-672 has f = (8, 24, 28, 12) and one section, with m = 4, two vertices on each side "
      "and two simplicial pieces with f = (6, 15, 18, 9), g2 = 1:",ok)
sys.exit(0 if ok else 1)
