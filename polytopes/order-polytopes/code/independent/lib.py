"""Library of the independent program (independent/); imports nothing from the other programs."""
import itertools
from sage.all import QQ, Polyhedron, Poset, Posets, matrix, vector, ZZ

def order_polytope_H(n, covers):
    """O(P) = {0<=t_i<=1, t_i<=t_j for i<j} from the definition (BGT Def 2.18); only cover relations needed."""
    ieqs = []
    for i in range(n):
        r = [0]*(n+1); r[1+i] = 1; ieqs.append(r)          # t_i >= 0
        r = [1]+[0]*n; r[1+i] = -1; ieqs.append(r)         # 1 - t_i >= 0
    for (i, j) in covers:
        r = [0]*(n+1); r[1+j] = 1; r[1+i] = -1; ieqs.append(r)
    return Polyhedron(ieqs=ieqs, base_ring=QQ)

def filters(n, covers):
    out = []
    for bits in itertools.product([0, 1], repeat=n):
        if all(bits[i] <= bits[j] for (i, j) in covers):
            out.append(tuple(bits))
    return out

def hom_data(O):
    V = [vector(QQ, [1]+list(v)) for v in O.vertices()]
    H = [vector(QQ, [h.b()]+list(h.A())) for h in O.inequalities()]
    inc = [(i, j) for i in range(len(V)) for j in range(len(H)) if V[i]*H[j] == 0]
    return V, H, inc

def jac(V, H, inc, ring=QQ):
    n, m, D = len(V), len(H), len(V[0])
    J = matrix(ring, len(inc), (n+m)*D, sparse=True)
    for r, (i, j) in enumerate(inc):
        for k in range(D):
            J[r, i*D+k] = H[j][k]
            J[r, (n+j)*D+k] = V[i][k]
    return J

def first_order(O):
    V, H, inc = hom_data(O)
    n, m, D = len(V), len(H), len(V[0])
    J = jac(V, H, inc)
    rk = J.rank()
    gauge = gauge_rank(V, H)
    return dict(f=tuple(O.f_vector()[1:-1]), n=n, m=m, ninc=len(inc), rank=rk,
                ker=(n+m)*D-rk, gauge=gauge, moduli=(n+m)*D-rk-gauge, corank=len(inc)-rk)

def gauge_rank(V, H):
    """rank of the tangent space of the orbit of GL_D x (scalings of each vertex and facet vector)"""
    n, m, D = len(V), len(H), len(V[0])
    rows = []
    for a in range(D):
        for b in range(D):
            r = [0]*((n+m)*D)
            for i in range(n): r[i*D+b] += V[i][a]            # V -> V(1+tE_ab)
            for j in range(m): r[(n+j)*D+a] -= H[j][b]        # H -> H(1-tE_ab)^T
            rows.append(r)
    for i in range(n):
        r = [0]*((n+m)*D); r[i*D:(i+1)*D] = list(V[i]); rows.append(r)
    for j in range(m):
        r = [0]*((n+m)*D); r[(n+j)*D:(n+j+1)*D] = list(H[j]); rows.append(r)
    M = matrix(QQ, rows)
    return M.rank()
