"""
Verification of the hypotheses for the 22-polytope with 26 vertices of Remark 5.5
(data/tangency-d22.json).  The text states no theorem about this polytope.

Input: a JSON file with
  points        homogeneous integer coordinates of the gadget points in the plane
  names         roles: A1..A5 (on the conic C1), B1..B5 (on C2), c, P, P', and the six
                moving points f, g, Q, R, Q', R' (given at their unique position)
  frame         four points in general position
  construction  the other base points, in an order in which each is the intersection of two lines
  lines         the lines of the incidence structure (index sets, >= 3 points each)
  gale          the vectors of the Gale diagram: the gadget points (with signs), helpers on some or
                all lines (helper_of_line), and optionally extra points
Checks (all exact, integer or rational arithmetic):
  1. the points on each line are collinear and pairwise distinct; no further gadget point lies on it;
  2. the frame is in general position; every other base point lies on at least two lines that
     contain two earlier points each (construction order); the same for the "late" points
     (rigid helpers), after the six moving points;
  3. Pascal: det(P, (A2xA3)x(A5xX), (A3xA4)x(XxA1)) is a non-zero multiple of the conic C1
     through A1..A5 (same for C2), the conics are non-degenerate;
  4. the only line through c that meets both conics in real points is the line c f g, and it is
     tangent to both;
  5. the Gale diagram defines a polytope with n vertices (every vertex is a vertex);
  6. the cofacets: none of size 2; every cofacet of size 3 consists of vectors of one line (its
     points and its helper, if it has one), each line carries exactly (number of its vectors) - 2
     of them, and they tie all vectors of the line together; two lines share at most one point;
     NG - d(d+2) = 2n - 8 - t3;
  7. every triple of frame points is contained in a cofacet of size 4, or two of its points lie on
     a line of the configuration that does not contain the third;
  9. (for projective uniqueness) the cofacets of size 3 connect all vectors;
  8. no two gadget points on a common line are twins (some cofacet contains one, not the other,
     and exchanging them does not give a cofacet).
Output: n, d, number of facets, NG - d(d+2), and the bound L + 2e for the number of moduli.
"""
import itertools, json, sys
from fractions import Fraction as Fr

def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def dot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def det(a, b, c): return dot(a, cross(b, c))
def parallel(a, b): return cross(a, b) == (0, 0, 0)

def main(fn):
    D = json.load(open(fn))
    pts = [tuple(p) for p in D["points"]]; N = len(pts)
    name = {v: int(k) for k, v in D["names"].items()}
    lines = D["lines"]; frame = D["frame"]; order = D["construction"]
    G = [tuple(g) for g in D["gale"]]; n = len(G); d = n - 4
    assert all(cross(G[i], pts[i]) == (0, 0, 0) for i in range(N))          # the Gale vectors of the gadget points are the points, up to sign
    L = len(lines); e = len(D["extra_triangles"])
    # 1
    for l in lines:
        assert len(l) >= 3
        for a, b in itertools.combinations(l, 2): assert not parallel(pts[a], pts[b])
        nl = cross(pts[l[0]], pts[l[1]])
        assert sorted(i for i in range(N) if dot(nl, pts[i]) == 0) == sorted(l)
    for a, b in itertools.combinations(range(N), 2): assert not parallel(pts[a], pts[b])
    print("1. lines: ok;", L, "lines,", N, "gadget points, sum (k - 2) =", sum(len(l) - 2 for l in lines), ", naive count 2N - 8 - sum =", 2*N - 8 - sum(len(l) - 2 for l in lines))
    # 2
    for t in itertools.combinations(frame, 3): assert det(*[pts[i] for i in t]) != 0
    design = D.get("design", 1)
    moving = [name[x] for x in {1: ("f", "g", "Q", "R", "Q'", "R'"), 2: ("f", "g", "Q", "R", "Q'", "R'", "M", "g'"), 3: ("f", "g", "Q", "R", "Q'", "R'", "h")}[design]]
    known = set(frame); late = D.get("late", [])
    for X in order:
        through = [l for l in lines if X in l and len(known & set(l)) >= 2]
        assert len(through) >= 2, (X, len(through))
        known.add(X)
    assert known == set(range(N)) - set(moving) - set(late)
    known |= set(moving)                      # determined in step 5 of the proof
    for X in late:                            # rigid helper points: intersections of two lines through determined points
        through = [l for l in lines if X in l and len(known & set(l)) >= 2]
        assert len(through) >= 2, (X, len(through))
        known.add(X)
    assert all(sum(1 for l in lines if X in l) >= 2 for X in range(N))
    print("2. construction order: ok;", len(order), "constructed base points")
    # 3, 4 with Sage
    from sage.all import QQ, PolynomialRing, vector, matrix, AA
    Rg = PolynomialRing(QQ, "x,y,z"); x, y, z = Rg.gens(); X = vector(Rg, [x, y, z])
    def conic_through(P5):
        M = matrix(QQ, [[p[0]**2, p[0]*p[1], p[1]**2, p[0]*p[2], p[1]*p[2], p[2]**2] for p in P5])
        K = M.right_kernel().basis(); assert len(K) == 1
        c = K[0]; return c[0]*x**2 + c[1]*x*y + c[2]*y**2 + c[3]*x*z + c[4]*y*z + c[5]*z**2
    conics = []
    for pre, Pn, qn, rn, mv in ((("A", "P", "Q", "R", "f"), ("B", "P'", "Q'", "R'", "g")) if design == 1 else (("A", "P", "Q", "R", "f"), ("A", "P", "Q'", "R'", "g"))):
        A = [vector(QQ, pts[name[f"{pre}{k}"]]) for k in range(1, 6)]
        P = vector(QQ, pts[name[Pn]])
        assert matrix(QQ, [A[0], A[1], P]).det() == 0 and matrix(QQ, [A[3], A[4], P]).det() == 0
        for t in itertools.combinations(A, 3): assert matrix(QQ, t).det() != 0
        cr = lambda a, b: vector(Rg, cross(a, b))
        Qx = cr(cross(A[1], A[2]), cr(A[4], X)); Rx = cr(cross(A[2], A[3]), cr(X, A[0]))
        pas = matrix(Rg, [list(P), list(Qx), list(Rx)]).det()
        C = conic_through(A)
        assert pas != 0 and pas.degree() == 2 and (pas * C.lc() - C * pas.lc()) == 0
        Hm = matrix(QQ, 3, 3, lambda i, j: C.derivative(Rg.gens()[i]).derivative(Rg.gens()[j])); assert Hm.det() != 0
        # the named incidences of the moving points
        f = pts[name[mv]]; assert C(*f) == 0
        assert any({name[f"{pre}5"], name[mv], name[qn]} <= set(l) for l in lines)
        assert any({name[mv], name[f"{pre}1"], name[rn]} <= set(l) for l in lines)
        assert any({name[f"{pre}2"], name[f"{pre}3"], name[qn]} <= set(l) for l in lines)
        assert any({name[f"{pre}3"], name[f"{pre}4"], name[rn]} <= set(l) for l in lines)
        assert any({name[Pn], name[qn], name[rn]} <= set(l) for l in lines)
        conics.append(C)
    if design == 1:
        assert any({name["c"], name["f"], name["g"]} <= set(l) for l in lines)
        target = "g"
    elif design == 3:
        # one conic; h on a line l; c, f, h collinear and c', g, h collinear.
        # 4'. the only point X of l for which both lines cX and c'X meet the conic in real points is h
        hI, cI, c2I = name["h"], name["c"], name["c'"]
        assert any({cI, name["f"], hI} <= set(l) for l in lines) and any({c2I, name["g"], hI} <= set(l) for l in lines)
        isbase = lambda i: i not in moving and i not in D.get("late", [])
        ell = [l for l in lines if hI in l and cI not in l and c2I not in l and sum(1 for i in l if isbase(i)) >= 2]
        assert len(ell) == 1
        bp = [i for i in ell[0] if isbase(i)]
        Lp, Lq = vector(QQ, pts[bp[0]]), vector(QQ, pts[bp[1]])
        C1 = conics[0]; Bm = matrix(QQ, 3, 3, lambda i, j: C1.derivative(Rg.gens()[i]).derivative(Rg.gens()[j])) / 2
        cc, cc2, hh = [vector(QQ, pts[i]) for i in (cI, c2I, hI)]
        St = PolynomialRing(QQ, "t"); t = St.gen()
        def disc_on_l(cv):          # X = t*Lp + Lq ; discriminant of the conic on the line through cv and X
            Xv = [t * Lp[i] + Lq[i] for i in range(3)]
            bcx = sum(cv[i] * Bm[i, j] * Xv[j] for i in range(3) for j in range(3))
            bxx = sum(Xv[i] * Bm[i, j] * Xv[j] for i in range(3) for j in range(3))
            return St(bcx ** 2 - (cv * Bm * cv) * bxx)
        E1, E2 = disc_on_l(cc), disc_on_l(cc2)
        assert C1(*cc) != 0 and C1(*cc2) != 0
        assert matrix(QQ, [Lp, Lq, cc]).det() != 0 and matrix(QQ, [Lp, Lq, cc2]).det() != 0
        roots = sorted(set(St(E1).roots(AA, multiplicities=False) + St(E2).roots(AA, multiplicities=False)))
        tests = [roots[0] - 1] + [(a_ + b_) / 2 for a_, b_ in zip(roots, roots[1:])] + [roots[-1] + 1]
        assert not any(E1(u) >= 0 and E2(u) >= 0 for u in tests), "an interval of solutions on l"
        good = [r for r in roots if E1(r) >= 0 and E2(r) >= 0]
        # the point X = Lp (t = infinity): leading coefficients
        inf_ok = (E1.degree() == 2 and E2.degree() == 2 and not (E1.leading_coefficient() >= 0 and E2.leading_coefficient() >= 0)) or matrix(QQ, [Lp, hh]).rank() == 1
        assert inf_ok, "the point Lp of l"
        if matrix(QQ, [Lp, hh]).rank() == 1:
            assert not good
        else:
            assert len(good) == 1 and E1(good[0]) == 0 and E2(good[0]) == 0
            assert matrix(QQ, [list(QQ(str(good[0])) * Lp + Lq), list(hh)]).rank() == 1
        fI, gI = vector(QQ, pts[name["f"]]), vector(QQ, pts[name["g"]])
        assert C1(*fI) == 0 and C1(*gI) == 0 and matrix(QQ, [cc, fI, hh]).det() == 0 and matrix(QQ, [cc2, gI, hh]).det() == 0
        target = None
        print("4'. the only point of l seen through the conic from both c and c' is h: ok")
    else:
        # the homology tau: centre O, axis UW, a -> a'; the construction g -> M = ag ∩ axis -> g' = Ma' ∩ Og
        O_, U_, W_, a_, a2_ = [vector(QQ, pts[i]) for i in (name["O"], name["U"], name["W"], D["a"], name["a'"])]
        axis = vector(QQ, cross(U_, W_))
        assert matrix(QQ, [O_, a_, a2_]).det() == 0 and axis * O_ != 0 and axis * a_ != 0 and axis * a2_ != 0
        cr = lambda u, v: vector(Rg, cross(u, v))
        Mx = cr(cr(a_, X), axis); Tx = cr(cr(Mx, a2_), cr(O_, X))
        sfac = Tx[0].gcd(Tx[1]).gcd(Tx[2]); Lx = [t // sfac for t in Tx]
        assert all(t.degree() == 1 for t in Lx) and all(Lx[i] * sfac == Tx[i] for i in range(3))
        Lm = matrix(QQ, 3, 3, lambda i, j: Lx[i].coefficient(Rg.gens()[j])); assert Lm.det() != 0
        Li = Lm.inverse(); C1 = conics[0]
        C2 = C1(*list(Li * X)); conics = [C1, C2 * C2.denominator() if hasattr(C2, "denominator") else C2]
        g = vector(QQ, pts[name["g"]]); g2 = vector(QQ, pts[name["g'"]])
        assert matrix(QQ, [list(Lm * g), list(g2)]).rank() == 1 and conics[1](*g2) == 0
        M_ = name["M"]
        assert any({D["a"], name["g"], M_} <= set(l) for l in lines) and any({name["U"], name["W"], M_} <= set(l) for l in lines)
        assert any({M_, name["a'"], name["g'"]} <= set(l) for l in lines) and any({name["O"], name["g"], name["g'"]} <= set(l) for l in lines)
        assert any({name["c"], name["f"], name["g'"]} <= set(l) for l in lines)
        target = "g'"
    print("3. Pascal: ok; conics", conics[0], " and ", conics[1])
    if design != 3:
        c = vector(QQ, pts[name["c"]]); f = vector(QQ, pts[name["f"]])
        # lines through c: points c + s*w, w = (1, t, 0) or (0, 1, 0); discriminant of the conic restricted to the line
        St = PolynomialRing(QQ, "t"); t = St.gen(); Ss = PolynomialRing(St, "s"); s = Ss.gen()
        def disc(C, w):
            q = C(*[c[i] + s * w[i] for i in range(3)])
            co = q.coefficients(sparse=False) + [0, 0, 0]
            return co[1]**2 - 4*co[0]*co[2]
        D1, D2 = disc(conics[0], [1, t, 0]), disc(conics[1], [1, t, 0])
        assert conics[0](*c) != 0 and conics[1](*c) != 0
        # real t with D1 >= 0 and D2 >= 0
        roots = sorted(set(St(D1).roots(AA, multiplicities=False) + St(D2).roots(AA, multiplicities=False)))
        good = [r for r in roots if D1(r) >= 0 and D2(r) >= 0]
        tests = [roots[0] - 1] + [(a + b) / 2 for a, b in zip(roots, roots[1:])] + [roots[-1] + 1]
        assert not any(D1(u) >= 0 and D2(u) >= 0 for u in tests), "an interval of common secants"
        v1, v2 = disc(conics[0], [0, 1, 0]), disc(conics[1], [0, 1, 0])
        assert not (v1 >= 0 and v2 >= 0), "vertical line"
        assert len(good) == 1 and D1(good[0]) == 0 and D2(good[0]) == 0
        gt = vector(QQ, pts[name[target]]); assert conics[1](*gt) == 0 and matrix(QQ, [c, f, gt]).det() == 0
        w = f * c[2] - c * f[2]          # direction of the line c f
        assert w[0] != 0 and Fr(int(w[1]), int(w[0])) == Fr(str(good[0]))
        print("4. unique common secant through c: ok (slope", good[0], ", tangent to both conics)")
    # 5
    from sage.all import MixedIntegerLinearProgram
    def spans(idx):
        if matrix(QQ, [G[i] for i in idx]).rank() < 3: return False
        p = MixedIntegerLinearProgram(solver="PPL", maximization=False); cv = p.new_variable(real=True)
        for a in range(3): p.add_constraint(sum(cv[i] * G[i][a] for i in idx) == 0)
        for i in idx: p.add_constraint(cv[i] >= 1)
        p.set_objective(sum(cv[i] for i in idx))
        try: p.solve(); return True
        except Exception: return False
    assert all(spans([i for i in range(n) if i != j]) for j in range(n))
    print("5. Gale diagram of a polytope with", n, "vertices in dimension", d, ": ok")
    # 6
    co2 = [(i, j) for i, j in itertools.combinations(range(n), 2) if parallel(G[i], G[j]) and dot(G[i], G[j]) < 0]
    assert not co2 and not any(parallel(G[i], G[j]) for i, j in itertools.combinations(range(n), 2))
    co3 = set()
    for i, j, k in itertools.combinations(range(n), 3):
        if det(G[i], G[j], G[k]) == 0:
            nrm = cross(G[i], G[j])
            a, b = dot(cross(G[j], G[k]), nrm), dot(cross(G[k], G[i]), nrm)
            if a > 0 and b > 0: co3.add((i, j, k))
    # every cofacet of size 3 lies on one line of the configuration (with its helper, if it has one);
    # on each line there are exactly (number of vectors on the line) - 2 of them, and they tie all its vectors together
    nhelp = 0; covered = set()
    for l, h in zip(lines, D["helper_of_line"]):
        members = list(l) + ([h] if h is not None else [])
        if h is not None:
            assert D["kind"][h] == "helper"; nhelp += 1
        own = [q for q in co3 if set(q) <= set(members)]
        assert len(own) == len(members) - 2, (len(own), len(members))
        comp = set(own[0]); changed = True
        while changed:
            changed = False
            for q in own:
                if len(comp & set(q)) >= 2 and not set(q) <= comp: comp |= set(q); changed = True
        assert comp == set(members)
        covered |= set(own)
    assert covered == co3
    for a_, b_ in itertools.combinations(range(len(lines)), 2): assert len(set(lines[a_]) & set(lines[b_])) <= 1
    assert nhelp + N + e == n
    import numpy as np
    Go = np.array([[int(x) for x in g] for g in G], dtype=object)       # exact integer arithmetic
    def crs(a, b): return np.array([a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0]], dtype=object)
    co4 = []
    for i, j, k in itertools.combinations(range(n), 3):
        d0 = det(G[i], G[j], G[k])
        if d0 == 0 or k == n - 1: continue
        Xs = Go[k+1:]
        ci = Xs.dot(crs(Go[j], Go[k])); cj = Xs.dot(crs(Go[k], Go[i])); ck = Xs.dot(crs(Go[i], Go[j]))
        if d0 > 0: good = (ci < 0) & (cj < 0) & (ck < 0)
        else: good = (ci > 0) & (cj > 0) & (ck > 0)
        for l in np.nonzero(good)[0]:
            co4.append((i, j, k, int(k + 1 + l)))
    t3 = len(co3); facets = t3 + len(co4)
    NGm = 2*n - 8 - t3
    print("6. cofacets: ok;", t3, "of size 3,", len(co4), "of size 4;", facets, "facets; NG - d(d+2) =", NGm)
    # 7
    S4 = set(co4)
    for tr in itertools.combinations(frame, 3):
        in4 = any(set(tr) <= set(q) for q in co4)
        # or: two of the three lie on a line of the configuration that does not contain the third
        # (then the third can never lie on that line, by check 6)
        online = any(len(set(tr) & set(l)) == 2 for l in lines)
        assert in4 or online, tr
    print("7. frame triples: ok")
    # 8
    byv = {}
    for q in list(co3) + co4:
        for v in q: byv.setdefault(v, []).append(q)
    allco = set(co3) | S4
    def twins(a, b):
        for q in byv[a]:
            if b in q: continue
            if tuple(sorted(set(q) - {a} | {b})) not in allco: return False
        return True
    for l in lines:
        for a, b in itertools.combinations(l, 2): assert not twins(a, b) and not twins(b, a)
    print("8. no twins on a line: ok")
    # 9. signs: the cofacets of size 3 connect all vectors (each fixes the relative signs of its three vectors)
    par = list(range(n))
    def find(a):
        while par[a] != a: par[a] = par[par[a]]; a = par[a]
        return a
    for q in co3:
        for v in q[1:]: par[find(v)] = find(q[0])
    comps = len({find(a) for a in range(n)})
    print("9. sign components of the cofacets of size 3:", comps, "(1 means: all signs are determined up to a global sign)")
    if nhelp == 0 and e == 0: assert comps == 1          # needed for projective uniqueness
    print(f"RESULT: d = {d}, f_0 = {n}, f_(d-1) = {facets}, NG - d(d+2) = {NGm}, moduli <= helpers + 2 extras = {nhelp} + 2*{e} = {nhelp + 2*e}")
    assert NGm == nhelp + 2*e + 1

if __name__ == "__main__":
    import os
    here = os.path.dirname(os.path.abspath(__file__))
    main(sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "data", "tangency-d22.json"))
