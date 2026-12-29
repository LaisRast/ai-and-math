"""
independent_sections.py -- p7-prop-cut-classes with independent code, and the example before
it (the member of C_8 with (f_0, f_3) = (8, 12), which is 8-672 of [Fir20] by
independent_cut_c8.py, has one section and its polar has nine).  Independent code:
own sections, sides, pieces, m and g_2 on sets of vertices; no import of gsec.py or
fast_primes.py (shares only paths.py and the representatives in data/28-classes.json).

  python3 independent_sections.py

One line for each class C_n (numbering of p7-tab-classes, key of the json file): the numbers of
sections of the representative and of its polar, the numbers of essential ones, and for the first
essential ones m and (f_0, f_3, g_2) of the two pieces.  For every section it is asserted that
the graph without it has two components, that g_2 of the pieces is >= 0 and adds up to 2, and the
second equation of p2-prop-cut.
Expected output: `C_8 key 7 level 20 size 19 f=(8,12) sections 1 polar 9 ess 1/1 [(4, [(6, 9, 1),
(6, 9, 1)])] [(4, [(8, 7, 1), (8, 7, 1)])]`; `E true: [8, 11, 15, 21, 26, 29, 30, 36, 37, 38, 40,
41, 42, 43, 45, 46, 47, 48, 49] 19`; `C_8: one section, nine sections of the polar: True`; last
line `independent_sections.py: the 19 classes of p7-prop-cut-classes: True`.
Exit status 1 if not.
Runtime: below 1 second.
"""
import json, os, sys
from itertools import combinations
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import data_file  # noqa: E402
cl=json.load(open(data_file("28-classes.json")))
order=sorted(cl,key=lambda k:(cl[k]["level"],-cl[k]["n_types"],int(k)))
def g2(nv,facets): return sum(len(f) for f in facets)-3*(nv+len(facets))+10
def polar(facets):
    V=sorted(set().union(*facets))
    return [frozenset(j for j,f in enumerate(facets) if v in f) for v in V]
def edges(facets,V):
    E=set()
    for u,v in combinations(V,2):
        fs=[f for f in facets if u in f and v in f]
        if len(fs)>=3 and frozenset.intersection(*fs)=={u,v}: E.add((u,v))
    return E
def comps(V,E,T):
    rest=set(V)-set(T); adj={v:set() for v in rest}
    for u,v in E:
        if u in rest and v in rest: adj[u].add(v); adj[v].add(u)
    out=[]
    while rest:
        s=rest.pop(); c={s}; st=[s]
        while st:
            x=st.pop()
            for y in adj[x]:
                if y in rest: rest.discard(y); c.add(y); st.append(y)
        out.append(c)
    return out
def sections(facets):
    facets=[frozenset(f) for f in facets]; V=sorted(set().union(*facets))
    E=edges(facets,V); res=[]
    # triples in a common facet
    tri=set()
    for f in facets:
        for t in combinations(sorted(f),3): tri.add(t)
    for T in combinations(V,4):
        if all(t in tri for t in combinations(T,3)) and not any(set(T)<=f for f in facets):
            cs=comps(V,E,T)
            Ts=frozenset(T); pieces=[]
            for c in cs:
                pf=[Ts]+[f&(c|Ts) for f in facets if f&c]
                assert len(set(pf))==len(pf), "duplicate facet in piece"
                pieces.append((len(c)+4,len(pf),g2(len(c)+4,pf)))
            # m = triangles that are not 2-faces: 2-face iff intersection of facets containing it is the triangle and >=2 facets
            m=0
            for t in combinations(T,3):
                fs=[f for f in facets if set(t)<=f]
                if not (len(fs)>=2 and frozenset.intersection(*fs)==set(t)): m+=1
            res.append((T,m,pieces,len(cs)))
    return res,len(V),len(facets)
def E_of(facets):
    res,nv,nf=sections(facets); G=g2(nv,facets); ess=[]
    for T,m,pc,nc in res:
        assert nc==2,("components",nc,T)
        assert pc[0][2]+pc[1][2]==G and min(pc[0][2],pc[1][2])>=0,("g2",T,pc)
        assert nv+nf==pc[0][0]+pc[0][1]+pc[1][0]+pc[1][1]-6-m,("level",T,m,pc)
        if pc[0][2]>=1 and pc[1][2]>=1: ess.append((T,m,pc))
    return ess,len(res)
if __name__=="__main__":
    true=[]; differ=False; counts={}
    for i,k in enumerate(order):
        F=[frozenset(f) for f in cl[k]["rep_facets"]]
        nv=len(set().union(*F)); assert g2(nv,F)==2
        e1,n1=E_of(F); e2,n2=E_of(polar(F)); counts[i+1]=(nv,len(F),n1,n2)
        print(f"C_{i+1} key {k} level {cl[k]['level']} size {cl[k]['size']} f=({nv},{len(F)}) sections {n1} polar {n2} ess {len(e1)}/{len(e2)}",
              [(m,pc) for T,m,pc in e1][:2],[(m,pc) for T,m,pc in e2][:1])
        if e1 or e2: true.append(i+1)
        if bool(e1)!=bool(e2): print("  !! primal/polar differ"); differ=True
    print("E true:",true,len(true))
    claim=[8,11,15,21,26,29,30,36,37,38,40,41,42,43,45,46,47,48,49]
    ok2=counts[8]==(8,12,1,9)
    print("C_8: one section, nine sections of the polar:",ok2)
    ok=true==claim and not differ and len(order)==49 and ok2
    print("independent_sections.py: the 19 classes of p7-prop-cut-classes:",ok)
    sys.exit(0 if ok else 1)
