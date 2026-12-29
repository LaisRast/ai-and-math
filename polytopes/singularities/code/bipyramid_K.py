# Section 3.5: the three polyhedra K, G, T_4 with 8 vertices (each in generic and in symmetric
# coordinates); bipyramids over them, flat and bent realizations, ranks of J (exact).
# usage: python3 bipyramid_K.py
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sage.all import QQ, matrix, vector
from bipyramid_lib import *

GENERIC = {
 'K':  [(0,0,0),(0,1,0),(QQ(19)/65,QQ(19)/65,0),(QQ(5)/13,QQ(5)/13,QQ(2)/65),(QQ(44)/195,QQ(109)/195,0),
          (1,0,QQ(19)/65),(QQ(6)/13,QQ(6)/13,QQ(16)/195),(QQ(109)/195,QQ(44)/195,QQ(19)/195)],
 'G': [tuple(QQ(c)/209 for c in p) for p in [(0,0,0),(0,209,0),(57,57,0),(209,0,57),(58,113,0),(62,128,6),(113,58,15),(128,62,24)]],
 'T_4': [tuple(QQ(c)/95 for c in p) for p in [(0,0,0),(0,95,25),(95,0,0),(25,25,0),(28,47,5),(40,40,4),(45,45,8),(47,28,0)]],
}
EXPECTED = {
 'K':  [(2,3,4),(0,1,5),(1,5,6),(2,3,7),(3,5,6,7),(0,2,5,7),(1,3,4,6),(0,1,2,4)],
 'G': [(1,4,5),(0,1,3),(2,4,6),(3,6,7),(1,3,5,7),(4,5,6,7),(0,1,2,4),(0,2,3,6)],
 'T_4': [(1,2,6),(0,1,2),(3,4,7),(4,5,7),(0,2,3,7),(2,5,6,7),(1,4,5,6),(0,1,3,4)],
}
# symmetric coordinates
SYMMETRIC = {
 'K':  [(0,1,2),(0,-1,2),(1,0,1),(-1,0,1),(0,1,-1),(0,-1,-1),(1,0,-2),(-1,0,-2)],
 'K, other coordinates': [(-1,-1,0),(-1,1,0),(0,-1,0),(0,1,0),(0,0,-1),(0,0,1),(1,0,-1),(1,0,1)],
 'G': [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(-1,0,1),(0,1,-1),(0,-1,-1)],  # gyrobifastigium
 'T_4': [(1,0,1),(-1,0,1),(1,0,-1),(-1,0,-1),(0,1,2),(0,-1,2),(0,1,-2),(0,-1,-2)],
}

def canon(faces):
    return sorted(tuple(sorted(F)) for F in faces)

def study(name, pts, seedbase=1):
    faces = hull_faces(pts)
    n = len(pts)
    e = sum(len(F) for F in faces) // 2
    print(f"== {name}: n={n}, faces={len(faces)}, e={e}")
    print("   faces:", faces)
    dl = dim_Lambda(pts, faces)
    print("   dim Lambda at this point:", dl)
    c = tuple(sum(p[k] for p in pts) / n for k in range(3))
    facets = bipyr_facets(faces, n)
    # flat realization over this point
    W0 = bipyramid(pts, [0] * n, c)
    ok, P = check_polytope(W0, facets)
    print("   flat bipyramid is bipyr(T):", ok, " f-vector:", P.f_vector())
    print("   flat over this point: (dim ker J, #eq, rank) =", kerdim(W0, facets))
    # nearby flat
    for s in range(2):
        sc = QQ(1) / 200
        while True:
            q = perturb(pts, faces, sc, seedbase + s)
            try:
                fq = hull_faces(q)
            except AssertionError:
                fq = None
            if fq == faces:
                break
            sc = sc / 4
        print("   (perturbation scale", sc, ")")
        Wq = bipyramid(q, [0] * n, c)
        okq, _ = check_polytope(Wq, facets)
        print(f"   nearby flat #{s}: same faces, bipyr ok={okq}, dim Lambda={dim_Lambda(q, faces)}, (ker,eq,rank)={kerdim(Wq, facets)}")
    # bent
    z = nonflat_lifting(pts, faces)
    if z is not None:
        zmax = max(abs(t) for t in z)
        for eps in [QQ(1) / 20, QQ(1) / 100]:
            zz = [eps * t / zmax for t in z]
            Wb = bipyramid(pts, zz, c)
            okb, Pb = check_polytope(Wb, facets)
            # is the base in a hyperplane?
            A = matrix(QQ, [list(p) + [zi, 1] for p, zi in zip(pts, zz)])
            print(f"   bent eps={eps}: bipyr ok={okb}, base affine rank={A.rank()-1} (4 = not in a hyperplane), (ker,eq,rank)={kerdim(Wb, facets) if okb else None}")
    return faces

if __name__ == '__main__':
    res = {}
    for name in ['K', 'G', 'T_4']:
        f = study(name + ' (generic)', GENERIC[name])
        res[name] = f
        m = iso(f, EXPECTED[name], 8)
        print("   hull faces == expected list:", canon(f) == canon(EXPECTED[name]), "; isomorphic:", m is not None)
    for name in ['K', 'K, other coordinates', 'G', 'T_4']:
        f = study(name + ' (symmetric)', SYMMETRIC[name], seedbase=11)
        for other in ['K', 'G', 'T_4']:
            m = iso(f, res[other], 8)
            if m is not None:
                print(f"   symmetric {name} is combinatorially the generic {other}; vertex map: {m}")
    # pairwise non-isomorphic
    for a in ['K', 'G', 'T_4']:
        for b in ['K', 'G', 'T_4']:
            if a < b:
                print(a, b, "isomorphic:", iso(res[a], res[b], 8) is not None)
