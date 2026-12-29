"""
small_examples.py -- independent recomputation (pure Python with Fractions, fraction_lib.py; no
Sage, shares no code with the other scripts) of exact values (g_2, c) at one rational realization
each; c = corank of the Jacobian of the incidence equations, g_2 from the face lattice.

  python3 small_examples.py 4d
      Section 6, paragraph after Conjecture 6.4:
        bipyramid over the triangular prism      (g_2, c) = (2, 1)
        bipyramid over the cube                  (4, 2)
        prism over the octahedron                (4, 2)
        bipyramid over the pentagonal prism      (6, 3)
        regular 24-cell                          (10, 4)
  python3 small_examples.py d5
      Example 6.3 (d = 5): the bipyramid over the prism over a tetrahedron, g_2 = 3, c = 5, at
      the realization of the text and at a projective image of it; the six product stresses of
      its squares (Proposition 6.2) have rank 5 and span Omega(P) ("rank Om+prods" = 5);
      c = 5 also at a second realization (prism replaced by a frustum over a tetrahedron, other
      apexes); the bipyramid over the pyramid over a triangular prism, g_2 = 2, c = 3.
  python3 small_examples.py            both

Expected output:
  4d:  bipyr(prism): f=[8, 21, 23, 10] g2=2 NG=26 c=1
       bipyr(cube): f=[10, 28, 30, 12] g2=4 NG=28 c=2
       prism(octahedron): f=[12, 30, 28, 10] g2=4 NG=28 c=2
       bipyr(pent prism): f=[12, 35, 37, 14] g2=6 NG=30 c=3
       24-cell: f=[24, 96, 96, 24] g2=10 NG=48 c=4
  d5:  bip(D1xD3): f=[10, 32, 46, 34, 12] g2=3 NG=34 c=5
       bip(D1xD3) projective image: f=[10, 32, 46, 34, 12] g2=3 NG=34 c=5
       bip(pyr(prism)): f=[9, 29, 44, 34, 12] g2=2 NG=35 c=3
       squares 6
       c 5 rank of 6 product stresses 5 rank Om+prods 5
       product stresses verified
       f [10, 32, 46, 34, 12] c 5                     (second realization, frustum)
Runtime: about 5 seconds in all (single thread).
"""
import os
import sys
from fractions import Fraction as Fr
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fraction_lib import *  # noqa: E402,F401,F403


def report(name, pts):
    fv, F, dims = fvector(pts)
    d = len(pts[0])
    g2 = g2_from(dims, d)
    mu, rk, c, NG, Fl, b, _ = jacobian_corank(pts)
    print(f"{name}: f={fv} g2={g2} NG={NG} c={c}", flush=True)
    return F, dims


def bipyr(Q, ep, em, hp=Fr(1), hm=Fr(-4, 3)):
    n = len(Q); d = len(Q[0])
    z = [sum(Fr(p[k]) for p in Q) / n for k in range(d)]
    return [list(map(Fr, p)) + [Fr(0)] for p in Q] + [[z[k] + ep[k] for k in range(d)] + [hp],
                                                     [z[k] + em[k] for k in range(d)] + [hm]]


ep = [Fr(1, 20), Fr(1, 23), Fr(1, 26), Fr(1, 29)]
em = [Fr(-1, 17), Fr(-1, 22), Fr(-1, 27), Fr(-1, 32)]


# ----------------------------------------------------------------------------- d = 4
def bip3(Q, hp=Fr(1), hm=Fr(-3,2)):
    n=len(Q); d=len(Q[0])
    z=[sum(Fr(p[k]) for p in Q)/n for k in range(d)]
    ep=[Fr(1,20),Fr(1,23),Fr(1,26)]; em=[Fr(-1,17),Fr(-1,22),Fr(-1,27)]
    return [list(map(Fr,p))+[Fr(0)] for p in Q]+[[z[k]+ep[k] for k in range(d)]+[hp],[z[k]+em[k] for k in range(d)]+[hm]]


def four():
    # triangular prism, bipyramid over it
    prism = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 1], [0, 1, 1]]
    bip = [p + [0] for p in prism] + [[Fr(1, 3), Fr(1, 3), Fr(1, 2), 1], [Fr(1, 4), Fr(1, 3), Fr(2, 5), -1]]
    report("bipyr(prism)", bip)
    cube=[list(p) for p in product((0,1),repeat=3)]
    report("bipyr(cube)",bip3(cube))
    octa=[[1,0,0],[-1,0,0],[0,1,0],[0,-1,0],[0,0,1],[0,0,-1]]
    report("prism(octahedron)",[p+[0] for p in octa]+[p+[1] for p in octa])
    pent=[(0,0),(2,0),(3,2),(1,3),(-1,2)]
    pp=[list(p)+[0] for p in pent]+[list(p)+[1] for p in pent]
    report("bipyr(pent prism)",bip3(pp))
    c24=set()
    for i in range(4):
        for j in range(i+1,4):
            for s in product((1,-1),repeat=2):
                v=[0]*4; v[i]=s[0]; v[j]=s[1]; c24.add(tuple(v))
    report("24-cell",[list(v) for v in sorted(c24)])


# ----------------------------------------------------------------------------- d = 5
def five():
    tet = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]]
    Q = [[t] + p for t in (0, 1) for p in tet]
    P = bipyr(Q, ep, em)
    F, dims = report("bip(D1xD3)", P)

    # projective image: y -> y / (1 + l.y) with small l
    l = [Fr(1, 31), Fr(-1, 37), Fr(1, 41), Fr(1, 43), Fr(-1, 47)]
    Pp = [[x / (1 + sum(a * b for a, b in zip(l, p))) for x in p] for p in P]
    report("bip(D1xD3) projective image", Pp)

    # pyramid over triangular prism, in R^4
    prism = [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 0, 1], [0, 1, 1]]
    pp = [p + [0] for p in prism] + [[Fr(1, 3), Fr(1, 3), Fr(1, 2), 1]]
    report("bip(pyr(prism))", bipyr(pp, ep, em))

    # the six product stresses of the squares of bip(D1xD3)
    tet=[[0,0,0],[1,0,0],[0,1,0],[0,0,1]]
    Q=[[t]+p for t in (0,1) for p in tet]
    pts0=bipyr(Q,ep,em)
    fv,Fd,dims=fvector(pts0)
    pts=centered(pts0); n=len(pts); d=5
    Fl=list(facets(pts).items())
    V=[p+[Fr(1)] for p in pts]
    H=[[-x/beta for x in a]+[Fr(1)] for S,(a,beta) in Fl]
    Fs=[S for S,_ in Fl]
    inc=[(i,j) for j,S in enumerate(Fs) for i in sorted(S)]
    squares=[G for G,k in dims.items() if k==2 and len(G)==4]
    print("squares",len(squares))
    prods=[]
    for G in squares:
        Gl=sorted(G)
        al=nullspace([[V[i][c] for i in Gl] for c in range(d+1)])
        J=[j for j,S in enumerate(Fs) if G<=S]
        be=nullspace([[H[j][c] for j in J] for c in range(d+1)])
        assert len(al)==1 and len(be)==1, (len(al),len(be),len(J))
        a=dict(zip(Gl,al[0])); b=dict(zip(J,be[0]))
        prods.append([a.get(i,0)*b.get(j,0) for (i,j) in inc])
    rows=[]
    for i in range(n):
        for c in range(d+1):
            rows.append([H[j][c] if ii==i else Fr(0) for (ii,j) in inc])
    for j in range(len(Fs)):
        for c in range(d+1):
            rows.append([V[i][c] if jj==j else Fr(0) for (i,jj) in inc])
    Om=nullspace(rows)
    print("c",len(Om),"rank of 6 product stresses",rank(prods),"rank Om+prods",rank(Om+prods))
    # check each product stress satisfies conditions
    assert all(sum(r[k]*p[k] for k in range(len(p)))==0 for p in prods for r in rows)
    print("product stresses verified")

    # second realization: frustum over a tetrahedron: top tetrahedron scaled by 2/3 about a point,
    # not a translate
    tet=[[0,0,0],[1,0,0],[0,1,0],[0,0,1]]
    top=[[Fr(1,10)+Fr(2,3)*x for x in p] for p in tet]
    Q=[[Fr(0)]+[Fr(x) for x in p] for p in tet]+[[Fr(1)]+p for p in top]
    ep2=[Fr(1,31),Fr(1,37),Fr(-1,41),Fr(1,43)]; em2=[Fr(-1,19),Fr(1,53),Fr(-1,29),Fr(1,61)]
    pts0=bipyr(Q,ep2,em2,hp=Fr(3,2),hm=Fr(-1))
    fv,Fd,dims=fvector(pts0)
    pts=centered(pts0); n=len(pts); d=5
    Fl=list(facets(pts).items())
    V=[p+[Fr(1)] for p in pts]
    H=[[-x/beta for x in a]+[Fr(1)] for S,(a,beta) in Fl]
    Fs=[S for S,_ in Fl]
    inc=[(i,j) for j,S in enumerate(Fs) for i in sorted(S)]
    rows=[]
    for i in range(n):
        for c in range(d+1):
            rows.append([H[j][c] if ii==i else Fr(0) for (ii,j) in inc])
    for j in range(len(Fs)):
        for c in range(d+1):
            rows.append([V[i][c] if jj==j else Fr(0) for (i,jj) in inc])
    print("f",fv,"c",len(nullspace(rows)))


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    if mode in ("4d", "all"):
        four()
    if mode in ("d5", "all"):
        five()
