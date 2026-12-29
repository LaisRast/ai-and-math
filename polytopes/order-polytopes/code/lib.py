"""
Common library (posets, order polytopes, certificates).  Used by enumerate_posets.py,
census.py, certificate_2_3_2.py, unique_slack.py, subdivide.py.  Nothing is imported from outside this folder
except SageMath.

Posets are given as (n, covers) with elements 0..n-1 and covers a list of pairs (i, j), i covered by j.
Facets of O(P) are indexed by the edges of the Hasse diagram of P-hat = P + {bottom, top}:
   ('min', m): t_m >= 0,   ('max', M): t_M <= 1,   ('cov', i, j): t_i <= t_j.
Homogeneous facet vectors h with h . (1, t) >= 0; homogeneous vertices (1, indicator of a filter).
Generated data (list of posets, certificates) is kept in data/ (see DATA below).
"""
import itertools, os, glob, pickle
from sage.all import QQ, ZZ, matrix, vector, DiGraph, Polyhedron

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data')


def load_posets():
    """the list written by enumerate_posets.py: dict n -> list of (n, covers)"""
    return pickle.load(open(os.path.join(DATA, 'posets.pkl'), 'rb'))


def load_census(n):
    """results of census.py n (all chunks): dict index -> certificate or None (width >= 3 only)"""
    res = {}
    for f in sorted(glob.glob(os.path.join(DATA, 'census_%d.pkl' % n)) + glob.glob(os.path.join(DATA, 'census_%d_*.pkl' % n))):
        res.update(pickle.load(open(f, 'rb')))
    return res


# ---------------------------------------------------------------- posets
def closure(n, covers):
    lt = [[False] * n for _ in range(n)]
    for i, j in covers: lt[i][j] = True
    for k in range(n):
        for i in range(n):
            if lt[i][k]:
                for j in range(n):
                    if lt[k][j]: lt[i][j] = True
    return lt


def covers_of(n, lt):
    return [(i, j) for i in range(n) for j in range(n) if lt[i][j]
            and not any(lt[i][k] and lt[k][j] for k in range(n))]


def canon(n, lt):
    D = DiGraph([list(range(n)), [(i, j) for i in range(n) for j in range(n) if lt[i][j]]],
                format='vertices_and_edges')
    C = D.canonical_label()
    return tuple(sorted((a, b) for a, b, _ in C.edges()))


def all_posets(nmax):
    """dict n -> list of (n, covers); built by adding a new maximal element above a down-set."""
    res = {0: [(0, [])]}
    for n in range(1, nmax + 1):
        seen = {}
        for (m, cov) in res[n - 1]:
            lt = closure(m, cov)
            for mask in range(1 << m):
                S = [i for i in range(m) if mask >> i & 1]
                if any(lt[i][j] and (j in S) and (i not in S) for i in range(m) for j in range(m)): continue
                lt2 = [row[:] + [False] for row in lt] + [[False] * (m + 1)]
                for i in S: lt2[i][m] = True
                key = canon(n, lt2)
                if key not in seen: seen[key] = (n, covers_of(n, lt2))
        res[n] = [seen[k] for k in sorted(seen)]
    return res


def width(n, covers):
    lt = closure(n, covers)
    best = 0
    for mask in range(1 << n):
        S = [i for i in range(n) if mask >> i & 1]
        if len(S) > best and all(not lt[i][j] and not lt[j][i] for i in S for j in S if i != j):
            best = len(S)
    return best


def dual(n, covers): return (n, [(j, i) for i, j in covers])


def same_poset(P, Q):
    return P[0] == Q[0] and canon(P[0], closure(*P)) == canon(Q[0], closure(*Q))


# ---------------------------------------------------------------- order polytope
def order_polytope(n, covers):
    """returns facets (labels), H (m x (n+1)), V (N x (n+1)), filters; S = V H^T is the 0/1 slack matrix"""
    lt = closure(n, covers)
    cov = covers_of(n, lt)
    assert sorted(cov) == sorted(covers), "covers are not the cover relations"
    mins = [i for i in range(n) if not any(lt[j][i] for j in range(n))]
    maxs = [i for i in range(n) if not any(lt[i][j] for j in range(n))]
    facets = [('min', m) for m in mins] + [('max', M) for M in maxs] + [('cov', i, j) for i, j in cov]
    rows = []
    for F in facets:
        h = [0] * (n + 1)
        if F[0] == 'min': h[1 + F[1]] = 1
        elif F[0] == 'max': h[0] = 1; h[1 + F[1]] = -1
        else: h[1 + F[2]] = 1; h[1 + F[1]] = -1
        rows.append(h)
    H = matrix(QQ, rows)
    filters = []
    for mask in range(1 << n):
        if all(not (lt[i][j] and (mask >> i & 1) and not (mask >> j & 1)) for i in range(n) for j in range(n)):
            filters.append(mask)
    V = matrix(QQ, [[1] + [mask >> i & 1 for i in range(n)] for mask in filters])
    return facets, H, V, filters


def check_against_definition(n, covers):
    """Build O(P) from the inequalities of the definition (all relations, 0 <= t <= 1) with Sage and compare
    vertices and facets with order_polytope()."""
    lt = closure(n, covers)
    ieqs = []
    for i in range(n):
        e = [0] * (n + 1); e[1 + i] = 1; ieqs.append(e)
        e = [0] * (n + 1); e[0] = 1; e[1 + i] = -1; ieqs.append(e)
        for j in range(n):
            if lt[i][j]:
                e = [0] * (n + 1); e[1 + j] = 1; e[1 + i] = -1; ieqs.append(e)
    P = Polyhedron(ieqs=ieqs, base_ring=QQ)
    facets, H, V, filters = order_polytope(n, covers)
    assert P.dim() == n
    assert sorted(tuple(v) for v in P.vertices_list()) == sorted(tuple(r[1:]) for r in V.rows())
    def norm(h):
        h = vector(QQ, h); g = [x for x in h if x != 0][0]; return tuple(h / abs(g))
    assert sorted(norm(list(q)) for q in P.inequalities_list()) == sorted(norm(r) for r in H.rows())
    return True


def cofacets(H, V):
    S = V * H.transpose()
    assert all(x in (0, 1) for x in S.list())
    return [frozenset(j for j in range(S.ncols()) if S[i, j] != 0) for i in range(S.nrows())]


def gale(H):
    """m x k matrix G with G^T H = 0, k = m - rank H"""
    K = H.left_kernel().basis_matrix()
    return K.transpose()


# ---------------------------------------------------------------- realizations in cone form
def realization_from_H(H2, cof):
    """H2: m x (d+1) rational.  Compute the cone {x : H2 x >= 0} exactly; return V2 (rows = rays ordered as cof)
    if it is a pointed full-dimensional cone whose rays have exactly the non-incidence sets cof (labelled
    facets) and all m inequalities are facets; else None."""
    m, D = H2.nrows(), H2.ncols()
    C = Polyhedron(ieqs=[[0] + list(r) for r in H2.rows()], base_ring=QQ)
    if C.dim() != D or C.n_lines() != 0 or C.n_equations() != 0: return None
    if C.n_inequalities() != m: return None
    rays = [vector(QQ, r) for r in C.rays_list()]
    if len(rays) != len(cof): return None
    byset = {}
    for r in rays:
        s = H2 * r
        if any(x < 0 for x in s): return None
        byset[frozenset(j for j in range(m) if s[j] != 0)] = r
    if set(byset) != set(cof) or len(byset) != len(cof): return None
    return matrix(QQ, [byset[c] for c in cof])


def realization_from_V(V2, cof, m):
    """V2: N x (d+1) rational rows = rays in the order of cof.  Returns H2 (labelled like the original facets)
    or None."""
    N, D = V2.nrows(), V2.ncols()
    C = Polyhedron(rays=[list(r) for r in V2.rows()], base_ring=QQ)
    if C.dim() != D or C.n_lines() != 0: return None
    if C.n_inequalities() != m or C.n_rays() != N: return None
    facet_sets = {}
    for j in range(m):
        facet_sets[frozenset(i for i in range(N) if j not in cof[i])] = j
    H2 = [None] * m
    for q in C.inequalities_list():
        h = vector(QQ, q[1:]); assert q[0] == 0
        s = V2 * h
        key = frozenset(i for i in range(N) if s[i] == 0)
        if key not in facet_sets: return None
        H2[facet_sets[key]] = h
    if any(h is None for h in H2): return None
    return matrix(QQ, H2)


def verify_realization(H2, V2, cof):
    """Independent final check of a certificate (H2, V2): (1) the cone of H2 is a realization with rays V2 and
    non-incidences cof; (2) slack matrix V2 H2^T has support cof and is nonnegative."""
    W = realization_from_H(H2, cof)
    if W is None: return False
    S = V2 * H2.transpose()
    for i, c in enumerate(cof):
        for j in range(S.ncols()):
            if (j in c) != (S[i, j] > 0): return False
            if S[i, j] < 0: return False
        # same ray up to positive scale
        if matrix(QQ, [W.row(i), V2.row(i)]).rank() != 1: return False
    return True


def nonunit_minor(S):
    """S: slack matrix (exact).  Return (i1, i2, j1, j2) with all four entries nonzero and nonzero 2x2 minor,
    or None.  For a realization projectively equivalent to a 2-level one (slack matrix D1 * 0/1 * D2), under ANY
    relabelling by a combinatorial automorphism, no such minor exists."""
    N, m = S.nrows(), S.ncols()
    for j1 in range(m):
        for j2 in range(j1 + 1, m):
            rows = [i for i in range(N) if S[i, j1] != 0 and S[i, j2] != 0]
            for i in rows[1:]:
                if S[rows[0], j1] * S[i, j2] != S[rows[0], j2] * S[i, j1]:
                    return (rows[0], i, j1, j2)
    return None


# ---------------------------------------------------------------- cycle posets
def cycle_poset(runs):
    """Z(l_0, ..., l_{2k-1}): extremal elements z_i = i (even = minimal, odd = maximal); run e (l_e cover
    relations) joins z_e and z_{e+1} and ascends from the end with even index."""
    k2 = len(runs); assert k2 % 2 == 0
    covers = []; nxt = k2
    for i, l in enumerate(runs):
        a, b = i, (i + 1) % k2
        lo, hi = (a, b) if i % 2 == 0 else (b, a)
        ch = [lo] + list(range(nxt, nxt + l - 1)) + [hi]; nxt += l - 1
        covers += list(zip(ch, ch[1:]))
    return (nxt, covers)


def C(p, q, r, s):       # minima a=0, b=2, maxima c=1, d=3; chains a->c: p, b->c: r, b->d: s, a->d: q
    return cycle_poset((p + 1, r + 1, s + 1, q + 1))


# ---------------------------------------------------------------- structure
def pieces(n, covers):
    """elements comparable to all others (cut elements) split P as an ordinal sum; returns
    (number of cut elements, list of the pieces between them as (m, covers))"""
    lt = closure(n, covers)
    cut = [x for x in range(n) if all(y == x or lt[x][y] or lt[y][x] for y in range(n))]
    rest = [x for x in range(n) if x not in cut]
    blocks = {}
    for x in rest: blocks.setdefault(sum(1 for c in cut if lt[c][x]), []).append(x)
    out = []
    for key in sorted(blocks):
        B = blocks[key]
        ltB = [[lt[x][y] for y in B] for x in B]
        out.append((len(B), covers_of(len(B), ltB)))
    return len(cut), out


def reduced_hat(n, covers):
    """multigraph: extended Hasse diagram with the elements with one lower and one upper cover in P-hat
    suppressed; returns (vertices, edges)"""
    E = [('b', j) for j in range(n) if not any(c[1] == j for c in covers)] + \
        [(i, 't') for i in range(n) if not any(c[0] == i for c in covers)] + list(covers)
    changed = True
    while changed:
        changed = False
        for x in range(n):
            ins = [e for e in E if e[1] == x]; outs = [e for e in E if e[0] == x]
            if len(ins) == 1 and len(outs) == 1:
                E.remove(ins[0]); E.remove(outs[0]); E.append((ins[0][0], outs[0][1])); changed = True; break
    verts = sorted(set(v for e in E for v in e), key=str)
    return verts, E


def crown_hat(k):
    E = [('b', 2 * i) for i in range(k)] + [(2 * i + 1, 't') for i in range(k)]
    for i in range(k): E += [(2 * i, 2 * i + 1), (2 * i, (2 * i - 1) % (2 * k))]
    return E


def crown_subdivision(n, covers):
    """k if P-hat is a subdivision of the extended Hasse diagram of the crown with 2k elements (compared as
    directed graphs, so bottom and top correspond), i.e. P is a cycle poset Z(l) with chains attached below
    minimal and above maximal elements; else None"""
    verts, E = reduced_hat(n, covers)
    if len(set(E)) != len(E): return None
    G = DiGraph([(str(a), str(b)) for a, b in E], format='list_of_edges') if E else DiGraph()
    for k in range(2, n // 2 + 1):
        if len(E) == 4 * k and G.is_isomorphic(DiGraph([(str(a), str(b)) for a, b in crown_hat(k)], format='list_of_edges')):
            return k
    return None


def is_cycle_poset(n, covers):
    """the Hasse diagram (as a graph) is a cycle and P has at least two minimal elements"""
    from sage.all import Graph
    if len(covers) != n or n < 4: return False
    G = Graph([list(range(n)), [tuple(c) for c in covers]], format='vertices_and_edges')
    lt = closure(n, covers)
    mins = [i for i in range(n) if not any(lt[j][i] for j in range(n))]
    return G.is_connected() and all(G.degree(v) == 2 for v in range(n)) and len(mins) >= 2


def is_pyramid(n, covers):
    """P has a global minimum or maximum (then O(P) is a pyramid over O(P minus that element))"""
    lt = closure(n, covers)
    return any(all(y == x or lt[x][y] for y in range(n)) or all(y == x or lt[y][x] for y in range(n)) for x in range(n))


def subdivisions(n, covers):
    """all posets obtained by subdividing one edge of the Hasse diagram of P-hat (new element n)"""
    lt = closure(n, covers)
    mins = [i for i in range(n) if not any(lt[j][i] for j in range(n))]
    maxs = [i for i in range(n) if not any(lt[i][j] for j in range(n))]
    for m in mins: yield ('min', m), (n + 1, covers + [(n, m)])
    for M in maxs: yield ('max', M), (n + 1, covers + [(M, n)])
    for (i, j) in covers: yield ('cov', i, j), (n + 1, [c for c in covers if c != (i, j)] + [(i, n), (n, j)])


def delete(n, covers, z):
    """induced subposet on all elements but z, relabelled 0..n-2"""
    lt = closure(n, covers); keep = [x for x in range(n) if x != z]
    ltz = [[lt[x][y] for y in keep] for x in keep]
    return (n - 1, covers_of(n - 1, ltz))


def arises_from_smaller(n, covers):
    """('pyramid', z) if z is a global minimum/maximum, ('subdivision', z, e) if P arises from P - z by
    subdividing the edge e of the Hasse diagram of (P - z)-hat, else None (brute force)"""
    lt = closure(n, covers)
    for z in range(n):
        if all(y == z or lt[z][y] for y in range(n)) or all(y == z or lt[y][z] for y in range(n)):
            return ('pyramid', z)
    key = canon(n, lt)
    for z in range(n):
        Q = delete(n, covers, z)
        for e, R in subdivisions(*Q):
            if canon(R[0], closure(*R)) == key: return ('subdivision', z, e)
    return None
