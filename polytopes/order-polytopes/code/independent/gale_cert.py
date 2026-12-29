"""
Independent program: exact (QQ) certificates that O(P) is not projectively unique, for the posets left
undecided by census.py: a second realization of O(P), not projectively equivalent even after relabelling by
a combinatorial automorphism, obtained by moving one vector g_i of the Gale diagram of the facet vectors
inside the intersection W_i of the spans of C - {i}, C a cofacet of size <= k containing i.  Exactly:
(1) the moved configuration is the Gale diagram of a polytope with the same cofacets (computed from
scratch); (2) for every automorphism p of the vertex-cofacet incidences there is no T in GL_k and no
positive e_i with e_i G2[p(i)] = G[i] T (linear algebra and one feasibility problem).

Usage: python3 independent/gale_cert.py 5      (the posets with 5 elements undecided by census.py)
"""
import sys, pickle; import os; HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from lib import *
from sage.all import MixedIntegerLinearProgram, identity_matrix, Permutation, Graph, span, VectorSpace

def gale_and_cofacets(nn, cov):
    O = order_polytope_H(nn, cov); V, H, inc = hom_data(O)
    G = matrix(QQ, H).left_kernel().basis_matrix().transpose()
    cof = sorted({tuple(j for j in range(len(H)) if V[i]*H[j] != 0) for i in range(len(V))}, key=lambda c:(len(c),c))
    return G, cof

def cofacets_from_gale(G):
    """exact: positive dependence -> polytope with this Gale diagram -> its cofacets; None if G is not a Gale diagram of a polytope"""
    m, k = G.nrows(), G.ncols()
    # positive dependence lam >= 1 with lam^T G = 0
    C = Polyhedron(eqns=[[0]+list(c) for c in G.columns()], ieqs=[[-1]+[1 if j==i else 0 for j in range(m)] for i in range(m)], base_ring=QQ)
    if C.is_empty(): return None
    lam = sum(vector(QQ, v) for v in C.vertices()) / C.n_vertices() if C.n_vertices() else None
    lam = vector(QQ, C.vertices()[0])
    Gs = matrix(QQ, [lam[i]*G[i] for i in range(m)])
    K = Gs.left_kernel().basis_matrix()        # rows span {x : x Gs = 0}, contains all-ones
    assert vector(QQ,[1]*m) in K.row_space()
    # affine coordinates: choose a basis of the row space starting with ones
    B = matrix(QQ, [[1]*m] + [r for r in K.rows()])
    piv = B.pivot_rows(); B = B.matrix_from_rows(piv)
    assert piv[0] == 0
    pts = [tuple(B[r, i] for r in range(1, B.nrows())) for i in range(m)]
    if len(set(pts)) < m: return None
    Q = Polyhedron(vertices=pts, base_ring=QQ)
    if Q.n_vertices() != m: return None
    idx = {tuple(v): i for i, v in enumerate(pts)}
    cof = sorted({tuple(sorted(set(range(m)) - {idx[tuple(v)] for v in f.incident()})) for f in Q.inequalities()}, key=lambda c:(len(c),c))
    return cof, Q

def automorphisms(m, cof):
    g = Graph()
    for c in cof:
        for i in c: g.add_edge(('v', i), ('c', c))
    A = g.automorphism_group(partition=[[('v', i) for i in range(m)], [('c', c) for c in cof]])
    return [[a(('v', i))[1] for i in range(m)] for a in A]

def equivalent(G, G2, perm):
    """exists T in GL_k, e_i > 0 with e_i * G2[perm[i]] = G[i] T ?  (exact)"""
    m, k = G.nrows(), G.ncols()
    M = matrix(QQ, m*k, k*k+m)
    for i in range(m):
        for a in range(k):
            for b in range(k): M[i*k+a, b*k+a] = G[i][b]
            M[i*k+a, k*k+i] = -G2[perm[i]][a]
    K = M.right_kernel()
    if K.dimension() == 0: return False
    # need a kernel vector with all e_i > 0 (T then automatically invertible since G2 spans)
    Bm = K.basis_matrix()
    ieqs = [[0]+list(Bm.column(k*k+i)) for i in range(m)]
    cone = Polyhedron(ieqs=ieqs, base_ring=QQ)
    # strictly positive point exists iff cone has a point with all e_i >= 1
    cone1 = Polyhedron(ieqs=[[-1]+list(Bm.column(k*k+i)) for i in range(m)], base_ring=QQ)
    return not cone1.is_empty()

def certificate(nn, cov, eps=QQ(1)/7):
    G, cof = gale_and_cofacets(nn, cov)
    m, k = G.nrows(), G.ncols()
    r0 = cofacets_from_gale(G); assert r0 is not None and r0[0] == cof
    auts = automorphisms(m, cof)
    small = [c for c in cof if len(c) <= k]
    Vk = VectorSpace(QQ, k)
    tried = 0
    for i in range(m):
        W = Vk
        for c in small:
            if i in c: W = W.intersection(Vk.subspace([G[j] for j in c if j != i]))
        if W.dimension() < 2: continue
        for w in W.basis():
            for e in (eps, -eps, eps/8, -eps/8):
                G2 = matrix(QQ, G); G2.set_row(i, G[i] + e*w)
                if matrix(QQ,[G2[i],G[i]]).rank() < 2: continue
                tried += 1
                r = cofacets_from_gale(G2)
                if r is None or r[0] != cof: continue
                if any(equivalent(G, G2, p) for p in auts): continue
                return dict(m=m, k=k, moved=i, G=[tuple(x) for x in G.rows()], new_row=tuple(G2[i]), n_aut=len(auts), dimW=W.dimension())
    return dict(m=m, k=k, fail=True, tried=tried, n_aut=len(auts))

if __name__ == '__main__':
    und = [u for u in pickle.load(open(os.path.join(HERE, '..', 'data', 'independent_und.pkl'),'rb')) if u[0]==int(sys.argv[1])]
    lo, hi = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (0, len(und))
    nfail = 0
    for (nn, cov, r) in und[lo:hi]:
        c = certificate(nn, cov); nfail += bool(c.get('fail'))
        print(cov, {k:v for k,v in c.items() if k != 'G'}, flush=True)
    print("n = %s: undecided posets %d, exact certificates %d, no certificate %d" % (sys.argv[1], len(und[lo:hi]), len(und[lo:hi]) - nfail, nfail))
