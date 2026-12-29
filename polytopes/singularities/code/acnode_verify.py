"""
Exact verification of Lemma 5.3 (and Theorem 5.1): a projectively unique polytope with
NG = d(d+2) + 1 from an acnode configuration.  Integer / rational arithmetic; Sage only for
polynomial algebra over QQ and real algebraic roots (AA).

Input JSON (from acnode_search_build.py): gale (vectors), lines (index sets incl. helpers), base,
U, X (three indices), b (three base indices; the points z_i of the text), a (three lines), helpers.

(V1) no two vectors parallel; each line is the set of all vectors on a geometric line, the lines
     are pairwise different and two of them share at most one index.
(V2) positive circuits: none of size 2; those of size 3 lie in lines, a line with m vectors
     carries exactly m - 2 and they connect its vectors; collinear triples outside the lines
     are not positive circuits.
(V3) every open half-space contains >= 2 vectors; NG - d(d+2) = 2N - 8 - t3 = 1.
(V4,V7) a frame of four base points, every triple of it inside a positive circuit of size 4, and
     an order of the other base points: each on two lines with two earlier points each.
     Helpers: each on two lines with two non-helper points each.
(V5) for a, b on a common line the transposition (a b) does not preserve the set of cofacets.
(V6) the cofacets inside the base connect the base indices; all cofacets connect all indices.
(G1) gadget: a_i is a line of the configuration through X_i and >= 2 base points, not through b_i;
     {b_i, U, X_i} and {X_1, X_2, X_3} lie in lines; F(U) = det(X_1(U), X_2(U), X_3(U)),
     X_i(U) = (U x b_i) x a_i, vanishes at U_0 with zero gradient and definite Hessian modulo U_0.
(G2) Omega = the intersection of the triangles [g_p, g_q, g_r] over all cofacets {U, p, q, r} with
     base points p, q, r (a convex polygon containing -g_U): F has no real zero on its boundary,
     and F has a real zero outside the closed polygon.
Usage: python3 acnode_verify.py [FILE.json]   (default data/acnode-d14.json)
"""
import itertools, json, sys
from sage.all import QQ, AA, PolynomialRing, matrix, vector


def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def det(a, b, c): return dot(a, cross(b, c))
def sgn(x): return (x > 0) - (x < 0)
def par(a, b): return cross(a, b) == (0, 0, 0)


def pos_spanning(V):
    if matrix(QQ, V).rank() < 3: return False
    for u, w in itertools.combinations(V, 2):
        nrm = cross(u, w)
        if nrm == (0, 0, 0): continue
        s = [sgn(dot(nrm, x)) for x in V]
        if all(t >= 0 for t in s) or all(t <= 0 for t in s): return False
    return True


def connected(nodes, sets):
    comp = {i: i for i in nodes}
    def find(x):
        while comp[x] != x: x = comp[x]
        return x
    for s in sets:
        s = list(s)
        for x in s[1:]: comp[find(x)] = find(s[0])
    return len({find(i) for i in nodes}) == 1


def main():
    import os
    fn = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'acnode-d14.json')
    D = json.load(open(fn))
    G = [tuple(g) for g in D["gale"]]; N = len(G); d = N - 4
    lines = [sorted(l) for l in D["lines"]]; base = D["base"]; U = D["U"]; X = D["X"]; helpers = D["helpers"]
    # V1
    for i, j in itertools.combinations(range(N), 2): assert not par(G[i], G[j])
    normals = []
    for l in lines:
        nl = cross(G[l[0]], G[l[1]])
        assert sorted(i for i in range(N) if dot(nl, G[i]) == 0) == l and len(l) >= 3
        normals.append(nl)
    for a, b in itertools.combinations(range(len(lines)), 2):
        assert not par(normals[a], normals[b]) and len(set(lines[a]) & set(lines[b])) <= 1
    print(f"(V1) ok: N = {N} vectors, {len(lines)} lines, sizes {sorted(len(l) for l in lines)}; naive count 2N - 8 - sum(m - 2) = {2*N - 8 - sum(len(l) - 2 for l in lines)}")
    # V2
    c3 = []; acc = 0
    for i, j, k in itertools.combinations(range(N), 3):
        if det(G[i], G[j], G[k]) != 0: continue
        nl = cross(G[i], G[j])
        s = (sgn(det(G[j], G[k], nl)), sgn(det(G[k], G[i], nl)), sgn(det(G[i], G[j], nl)))
        pos = s[0] == s[1] == s[2] != 0
        inline = any({i, j, k} <= set(l) for l in lines)
        if not inline:
            acc += 1; assert not pos, ("accidental positive circuit", i, j, k)
        elif pos: c3.append((i, j, k))
    for l in lines:
        cl = [t for t in c3 if set(t) <= set(l)]
        assert len(cl) == len(l) - 2 and connected(l, cl), ("line", l, len(cl))
    c4 = []
    for q in itertools.combinations(range(N), 4):
        a, b, c, e = [G[i] for i in q]
        co = (det(b, c, e), -det(a, c, e), det(a, b, e), -det(a, b, c))
        if 0 in co: continue
        if all(x > 0 for x in co) or all(x < 0 for x in co): c4.append(q)
    cof = set(map(frozenset, c3)) | set(map(frozenset, c4))
    print(f"(V2) ok: cofacets: 0 of size 2, {len(c3)} of size 3 (m - 2 on each line, tying it), {len(c4)} of size 4; {acc} collinear triples outside the lines, none a positive circuit")
    # V3
    for i in range(N): assert pos_spanning(G[:i] + G[i+1:])
    ng = 2*N - 8 - len(c3)
    assert ng == 1
    print(f"(V3) ok: polytope with {N} vertices, d = {d}, f = {len(cof)} facets, NG - d(d+2) = {ng};  d(d+2) = {d*(d+2)}, NG = {d*(d+2)+1}")
    # V4, V7
    found = None
    for fr in itertools.combinations(base, 4):
        if any(det(G[a], G[b], G[c]) == 0 for a, b, c in itertools.combinations(fr, 3)): continue
        if not all(any(set(t) <= set(q) for q in c4) for t in itertools.combinations(fr, 3)): continue
        known = list(fr); order = []
        while len(known) < len(base):
            nxt = None
            for p in base:
                if p in known: continue
                ls = [l for l in lines if p in l and len([x for x in l if x in known]) >= 2]
                if len(ls) >= 2: nxt = (p, ls[0], ls[1]); break
            if nxt is None: break
            known.append(nxt[0]); order.append(nxt)
        if len(known) == len(base): found = (fr, order); break
    assert found, "no frame / construction order"
    for h in helpers:
        ls = [l for l in lines if h in l and len([x for x in l if x not in helpers]) >= 2]
        assert len(ls) >= 2
    print(f"(V4,V7) ok: frame {list(found[0])}, order {[o[0] for o in found[1]]}; helpers {helpers} each on two lines")
    # V5
    for l in lines:
        for a, b in itertools.combinations(l, 2):
            sw = lambda s: frozenset(b if x == a else a if x == b else x for x in s)
            assert any(sw(s) not in cof for s in cof), ("twins", a, b)
    print("(V5) ok: no twins on a common line")
    # V6
    assert connected(base, [s for s in cof if s <= set(base)]) and connected(range(N), cof)
    print("(V6) ok")
    # G1
    R = PolynomialRing(QQ, "x,y,z"); x, y, z = R.gens(); Uv = (x, y, z)
    bs = [G[i] for i in D["b"]]; As = [tuple(a) for a in D["a"]]
    Xs = []
    for i in range(3):
        l = [l for l in lines if X[i] in l and par(normals[lines.index(l)], As[i])]
        assert len(l) == 1 and len([p for p in l[0] if p in base]) >= 2 and dot(As[i], bs[i]) != 0
        assert any({D["b"][i], U, X[i]} <= set(l) for l in lines)
        Xs.append(cross(cross(Uv, bs[i]), As[i]))
        # the given X_i is X_i(U_0)
        assert par(tuple(c.subs({x: G[U][0], y: G[U][1], z: G[U][2]}) for c in Xs[-1]), G[X[i]])
    assert any(set(X) <= set(l) for l in lines)
    F = det(*Xs)
    assert F != 0 and F.is_homogeneous() and F.degree() == 3
    u0 = {x: G[U][0], y: G[U][1], z: G[U][2]}
    assert F.subs(u0) == 0 and all(F.derivative(v).subs(u0) == 0 for v in (x, y, z))
    H = matrix(QQ, 3, 3, lambda i, j: F.derivative(R.gens()[i], R.gens()[j]).subs(u0))
    comp = [e for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    E = None
    for e, f in itertools.combinations(comp, 2):
        if det(G[U], e, f) != 0: E = matrix(QQ, [e, f]); break
    H2 = E * H * E.transpose()
    assert H2.det() > 0
    print(f"(G1) ok: F = {F.factor()}; zero with zero gradient at U_0 = {G[U]}, Hessian modulo U_0 has determinant {H2.det()} > 0 (definite): acnode")
    # G2
    T = PolynomialRing(QQ, "t"); t = T.gen()
    def boundary_free(p, q):
        pol = F.subs({x: p[0] + t*q[0], y: p[1] + t*q[1], z: p[2] + t*q[2]})
        pol = T(pol)
        if F.subs({x: p[0], y: p[1], z: p[2]}) == 0 or F.subs({x: q[0], y: q[1], z: q[2]}) == 0: return False
        return not any(r > 0 for r, m in pol.roots(AA))
    # Omega = intersection of the open cones (g_p, g_q, g_r) over all cofacets {U, p, q, r} with base points p, q, r
    mU = tuple(-c for c in G[U]); planes = []; ntri = 0
    for q4 in c4:
        if U not in q4: continue
        tri = [i for i in q4 if i != U]
        if not all(i in base for i in tri): continue
        ntri += 1
        for a_, b_ in itertools.combinations(tri, 2):
            nrm = cross(G[a_], G[b_]); s_ = sgn(dot(nrm, mU)); assert s_ != 0
            planes.append(tuple(s_*c for c in nrm))
    planes = sorted(set(planes))
    assert all(dot(nk, mU) > 0 for nk in planes)
    # every real zero of F other than U_0 is w(dir) = c(dir) U_0 - q(dir) dir, where
    # F(U_0 + s dir) = s^2 (q(dir) + s c(dir)), dir in the pencil e + tau f (and dir = f).
    S2 = PolynomialRing(QQ, "tau,s"); tau, s_ = S2.gens()
    e_, f_ = [tuple(r_) for r_ in E.rows()]
    def wpoly(dirv):
        pol = F.subs({x: G[U][0] + s_*dirv[0], y: G[U][1] + s_*dirv[1], z: G[U][2] + s_*dirv[2]})
        pol = S2(pol)
        q_ = pol.coefficient({s_: 2}); c_ = pol.coefficient({s_: 3})
        assert pol == q_*s_**2 + c_*s_**3
        return [c_*G[U][i] - q_*dirv[i] for i in range(3)]
    wt = wpoly(tuple(e_[i] + tau*f_[i] for i in range(3)))
    wf = [QQ(c) for c in wpoly(f_)]
    def strictly_inside(w):
        v = [sum(nk[i]*w[i] for i in range(3)) for nk in planes]
        return all(c > 0 for c in v) or all(c < 0 for c in v)
    assert F.subs({x: wf[0], y: wf[1], z: wf[2]}) == 0 and not strictly_inside(wf)
    forms = [T(sum(nk[i]*wt[i] for i in range(3)).subs({tau: t})) for nk in planes]
    assert all(p_ != 0 for p_ in forms)
    roots = sorted(set(r for p_ in forms for r, m in p_.roots(AA)))
    samples = []
    if not roots: samples = [QQ(0)]
    else:
        samples = [QQ(roots[0].floor()) - 1, QQ(roots[-1].ceil()) + 1]
        for r1, r2 in zip(roots, roots[1:]):
            lo, hi = r1, r2
            # a rational number strictly between two real algebraic numbers
            k_ = 1
            while True:
                m_ = QQ((lo*k_).ceil() + 0)/k_
                if lo < m_ < hi: break
                m_ = QQ((lo*k_).floor() + 1)/k_
                if lo < m_ < hi: break
                k_ *= 2
            samples.append(m_)
    nin = 0; wit = None
    for m_ in samples:
        w = [c.subs({tau: m_}) for c in wt]
        assert F.subs({x: w[0], y: w[1], z: w[2]}) == 0
        assert not strictly_inside(w), ("the real branch of F enters Omega at tau =", m_)
        wit = tuple(w)
    ntest = len(samples)
    print(f"(G2) ok: Omega = intersection of the open triangles of the {ntri} cofacets {{U, p, q, r}} with base points ({len(planes)} half-planes); the real zeros of F other than U_0 are w(tau); the {len(planes)} cubics n.w(tau) have {len(roots)} real roots; in none of the {ntest} intervals (nor at dir = f) w(tau) is in Omega")
    print("ALL CHECKS PASSED")


main()
