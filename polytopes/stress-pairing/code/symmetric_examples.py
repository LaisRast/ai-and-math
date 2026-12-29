"""
The rank of lk is g_2 on 16 symmetric and named examples, with lk_random.py: bipyramids and prisms over
3-polytopes, products of polygons, cyclic polytopes, the 24-cell (g_2 = 10), free sums of polygons.

  python3 symmetric_examples.py           (5 seconds; needs gmpy2)
"""
import sys, itertools, time
from lk_random import *
F=Q
def ngon(k):   # rational convex k-gon (points on a parabola / circle param)
    return [(F(2*t,1+t*t), F(1-t*t,1+t*t)) for t in [F(i,1) for i in range(-(k//2), k-(k//2))]]
def prod(A,B): return [tuple(a)+tuple(b) for a in A for b in B]
def bip(P3, ap=(F(1,3),F(1,3),F(1,2))): return [tuple(p)+(0,) for p in P3]+[tuple(ap)+(1,), tuple(ap)+(-1,)]
def prism(P3): return [tuple(p)+(0,) for p in P3]+[tuple(p)+(1,) for p in P3]
cube3=list(itertools.product([0,1],repeat=3))
octa=[tuple((s if k==i else 0) for k in range(3)) for i in range(3) for s in (1,-1)]
pent=[(0,0),(2,0),(3,2),(1,3),(-1,2)]
pprism=[p+(z,) for p in pent for z in (0,1)]
def cyclic(n): return [(t,t**2,t**3,t**4) for t in range(n)]
c24=[p for p in itertools.product([-1,0,1],repeat=4) if sum(abs(x) for x in p)==2]
EX={'bipyr(cube) centre':lambda: bip(cube3,(F(1,2),F(1,2),F(1,2))),
    'bipyr(cube) off-centre':lambda: bip(cube3,(F(1,3),F(2,5),F(3,7))),
    'prism(octahedron)':lambda: prism(octa),
    'bipyr(pentagonal prism)':lambda: bip(pprism,(F(1),F(1),F(1,2))),
    'square x square':lambda: prod(ngon(4),ngon(4)),
    'triangle x square':lambda: prod([(0,0),(1,0),(0,1)],[(0,0),(1,0),(0,1),(1,1)]),
    'triangle x pentagon':lambda: prod([(0,0),(1,0),(0,1)],pent),
    'pentagon x pentagon':lambda: prod(pent,pent),
    'cyclic C4(7)':lambda: cyclic(7),'cyclic C4(8)':lambda: cyclic(8),'cyclic C4(9)':lambda: cyclic(9),
    'prism(bipyr(triangle))':lambda: prism([(0,0,0),(1,0,0),(0,1,0),(F(1,3),F(1,3),1),(F(1,3),F(1,3),-1)]),
    '24-cell':lambda: c24,
    'free sum triangle+square':lambda: [(1,0,0,0),(0,1,0,0),(-1,-1,0,0),(0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1)],
    'free sum square+square':lambda: [(1,0,0,0),(-1,0,0,0),(0,1,0,0),(0,-1,0,0),(0,0,1,0),(0,0,-1,0),(0,0,0,1),(0,0,0,-1)],
    'free sum pentagon+pentagon':lambda: [tuple(F(a)-1 for a in p)+(0,0) for p in pent]+[(0,0)+tuple(F(a)-1 for a in p) for p in pent],
}
names = sys.argv[1:] or list(EX)
allok = True; g2max = 0
for name in names:
    t=time.time()
    C=Cone(cone_from_points(EX[name]()))
    A=C.lk_matrix()
    print(name,'f',C.fvec,'g2',C.g2,'rank',rank(A,C.g2) if C.g2 else 0,'det',matdet(A) if C.g2 else None,'time %.1f'%(time.time()-t),flush=True)
    allok &= C.g2 >= 1 and rank(A,C.g2) == C.g2; g2max = max(g2max, C.g2)
print('symmetric_examples: %d examples, largest g2 %d, rank of lk = g2 in all: %s' % (len(names), g2max, allok))
sys.exit(0 if allok else 1)
