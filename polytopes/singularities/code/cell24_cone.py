"""
The quadratic cone C of the regular 24-cell (Proposition 4.6 and Lemma 4.7). Exact, over Q.

At the regular realization x_0: M = 28 infinitesimal moduli, S = 4 stresses, forms
Q_omega on M (cell24_lib.py).  This script

 1. computes the action of W(F_4) (order 1152) on M and S: equivariance of the forms,
    the norms <chi, chi>, the kernel N of the action on S, the decomposition
    M = M_+ + M_- under -1;
 2. block-diagonalises all four forms simultaneously (six 2 x 2 blocks on M_+, four
    4 x 4 blocks on M_-) and factors det A(omega);
 3. builds rational coordinates (X, Y, v), X, Y in Q^{4 x 2}, v = (v_1, ..., v_6) in
    (Q^2)^6, and an isomorphism S -> Mat_2(Q), omega -> W(omega), such that

        Q_omega(X, Y, v) = < W(omega),  2 X^t Y + sum_chi P_chi(v_chi) >

    (< , > the entrywise inner product of 2 x 2 matrices), and checks this identity for
    the 28 x 28 matrices;
 4. signatures of A(omega) at sample points; a nondegenerate form of signature (14, 14),
    which bounds the dimension of linear subspaces of C by 14;
 5. the subspaces "16 cube vertices fixed" / "16 facets fixed" (E-construction, three
    splittings each): dimension, restricted forms, the cone inside.

Usage: python3 cell24_cone.py        (about 15 s, single thread)
"""
import itertools
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cell24_lib as L  # noqa: E402
from sage.all import QQ, PolynomialRing, matrix, vector, identity_matrix, libgap  # noqa: E402


def joint_eigenspaces(basis, mats):
    """Split the row space of `basis` into joint (+-1)-eigenspaces of commuting involutions."""
    comps = [basis]
    for m in mats:
        new = []
        for C in comps:
            X = C.solve_left(C * m)
            for ev in (1, -1):
                Kk = (X - ev).left_kernel().basis_matrix()
                if Kk.nrows():
                    new.append(Kk * C)
        comps = new
    return comps


def normal_form(d, rep, verbose=True):
    """Returns (T, W1, P): rows of T = new basis of M (in coordinates of the basis d['M']),
    ordered X (8: x_1, ..., x_4 in Q^2), Y (8), v (12);  W1 = list of the four 2 x 2
    matrices W(omega_k);  P = list of six triples of 2 x 2 matrices (coefficients of
    v1^2, v1 v2, v2^2 of P_chi)."""
    A = d["A"]
    I4 = identity_matrix(QQ, 4)
    N = [g for g, r in rep.items() if r[1] == 1]
    mI = -I4
    mI.set_immutable()
    Z = rep[mI][0]
    Mp = (Z - 1).left_kernel().basis_matrix()
    Mm = (Z + 1).left_kernel().basis_matrix()
    compsP = joint_eigenspaces(Mp, [rep[g][0] for g in N])
    E = [g for g in N if g.is_diagonal()]
    compsM = joint_eigenspaces(Mm, [rep[g][0] for g in E])
    if verbose:
        print("  kernel N of the action on S: order", len(N), "; -1 acts on M with trace", Z.trace(),
              "-> dim M_+ =", Mp.nrows(), ", dim M_- =", Mm.nrows())
        print("  N-isotypic blocks of M_+:", [c.nrows() for c in compsP],
              "; eigenspaces of the diagonal subgroup (order %d) on M_-:" % len(E), [c.nrows() for c in compsM])
    blocks = compsP + compsM
    for a, b in itertools.combinations(range(len(blocks)), 2):
        assert all((blocks[a] * Ak * blocks[b].transpose()).is_zero() for Ak in A)
    assert sum(c.nrows() for c in blocks) == 28 and matrix(QQ, sum((c.rows() for c in blocks), [])).rank() == 28
    # M_-: the two common isotropic planes of each 4 x 4 block
    R = PolynomialRing(QQ, 4, "y")
    y = vector(R, R.gens())
    planes = []
    for C in compsM:
        fs = [C * a * C.transpose() for a in A]
        pd = R.ideal([y * f.change_ring(R) * y for f in fs]).radical().primary_decomposition()
        assert len(pd) == 2 and all(p.dimension() == 2 for p in pd)
        pl = []
        for p in pd:
            lin = matrix(QQ, [[g.coefficient(v) for v in R.gens()] for g in p.gens()])
            assert all(g.degree() == 1 for g in p.gens()) and lin.rank() == 2
            pl.append(lin.right_kernel().basis_matrix() * C)
        assert all((P * a * P.transpose()).is_zero() for P in pl for a in A)
        planes.append(pl)
    W1 = [planes[0][0] * a * planes[0][1].transpose() for a in A]
    assert matrix(QQ, [w.list() for w in W1]).rank() == 4          # S -> Mat_2 is an isomorphism
    Xrows, Yrows = [planes[0][0]], [planes[0][1]]
    for pl in planes[1:]:
        done = False
        for P1, P2 in ((pl[0], pl[1]), (pl[1], pl[0])):
            Wt = [P1 * a * P2.transpose() for a in A]
            # g * Wt_k = W1_k * h  for all k, unknowns g, h (2 x 2 each)
            rows = []
            for k in range(4):
                for r in range(2):
                    for c in range(2):
                        row = [0] * 8
                        for s in range(2):
                            row[2 * r + s] += Wt[k][s, c]            # g[r, s] * Wt[s, c]
                            row[4 + 2 * s + c] -= W1[k][r, s]        # W1[r, s] * h[s, c]
                        rows.append(row)
            ker = matrix(QQ, rows).right_kernel().basis_matrix()
            if ker.nrows() == 0:
                continue
            assert ker.nrows() == 1
            g = matrix(QQ, 2, 2, ker[0][:4].list())
            h = matrix(QQ, 2, 2, ker[0][4:].list())
            assert g.det() != 0 and h.det() != 0
            # new bases g * P1 and h^{-t} * P2 : pairing g Wt h^{-1} = W1
            Xrows.append(g * P1)
            Yrows.append(h.inverse().transpose() * P2)
            done = True
            break
        assert done
    # M_+: Q_omega(v_chi) = <W(omega), P_chi(v_chi)>
    Gram = matrix(QQ, [w.list() for w in W1])        # rows: W(omega_k) as vectors
    P = []
    for C in compsP:
        fs = [C * a * C.transpose() for a in A]
        coeffs = []
        for (r, c, mult) in ((0, 0, 1), (0, 1, 2), (1, 1, 1)):
            rhs = vector(QQ, [mult * f[r, c] for f in fs])
            coeffs.append(matrix(QQ, 2, 2, Gram.solve_right(rhs).list()))
        P.append(coeffs)
    T = matrix(QQ, sum((c.rows() for c in Xrows + Yrows + compsP), []))
    assert T.rank() == 28
    # check the identity for the full matrices
    for k in range(4):
        Ak = T * A[k] * T.transpose()
        N0 = matrix(QQ, 28, 28)
        for th in range(4):
            for a in range(2):
                for b in range(2):
                    N0[2 * th + a, 8 + 2 * th + b] += W1[k][a, b]
                    N0[8 + 2 * th + b, 2 * th + a] += W1[k][a, b]
        for c in range(6):
            o = 16 + 2 * c
            pr = lambda Mx: sum(W1[k][a, b] * Mx[a, b] for a in range(2) for b in range(2))
            N0[o, o] = pr(P[c][0])
            N0[o, o + 1] = N0[o + 1, o] = pr(P[c][1]) / 2
            N0[o + 1, o + 1] = pr(P[c][2])
        assert Ak == N0
    return T, W1, P


def main():
    d = L.data()
    A = d["A"]
    print("1. Regular 24-cell: rank J =", d["J"].rank(), ", dim ker J =", d["K"].nrows(), ", moduli", d["M"].nrows(),
          ", stresses", d["S"].nrows(), flush=True)
    rep = L.full_representation(d)
    n = len(rep)
    for g, (RM, RS) in itertools.islice(rep.items(), 0, 1152, 97):
        assert all(RM * sum(RS[k, l] * A[l] for l in range(4)) * RM.transpose() == A[k] for k in range(4))
    print("   forms are equivariant (checked on a sample of 12 group elements)")
    print("   <chi_S, chi_S> =", sum(r[1].trace() ** 2 for r in rep.values()) / n,
          "  <chi_M, chi_M> =", sum(r[0].trace() ** 2 for r in rep.values()) / n,
          "  <chi_M, 1> =", sum(r[0].trace() for r in rep.values()) / n,
          "  <chi_S, reflection rep> =", sum(g.trace() * r[1].trace() for g, r in rep.items()) / n, flush=True)

    # the quotient by the kernel N of the action on S, and S as a tensor product
    Nk = [g for g, r in rep.items() if r[1] == 1]
    Gp = libgap.Group([libgap(g) for g in rep.keys() if (g - 1).rank() == 1])
    Np = libgap.Subgroup(Gp, [libgap(g) for g in Nk])
    Qt = Gp.FactorGroup(Np)
    print("   kernel N of the action on S: order", len(Nk), ", structure", Np.StructureDescription(),
          "; W(F_4)/N =", Qt.StructureDescription())
    # a normal subgroup H1 > N of index 6 with quotient S_3, and its commuting partner
    imgs = sorted(set(tuple(r[1].list()) for r in rep.values()))
    mats = [matrix(QQ, 4, 4, m) for m in imgs]
    assert len(mats) == 36
    tr = sorted(m.trace() for m in mats)
    print("   traces of the 36 matrices on S:", {v: tr.count(v) for v in sorted(set(tr))},
          " (2 (x) 2 of S_3 x S_3: products of the values 2, 0, -1 with multiplicities 1, 3, 2)")

    print("2. Blocks and normal form")
    T, W1, P = normal_form(d, rep)
    R = PolynomialRing(QQ, 4, "t")
    t = R.gens()
    Wt = sum(t[k] * W1[k].change_ring(R) for k in range(4))
    print("   W(omega) =", Wt.rows(), "  det W(omega) =", Wt.det().factor())
    At = sum(t[k] * (T * A[k] * T.transpose()).change_ring(R) for k in range(4))
    detm = At[:16, :16].det()
    print("   det of the M_- part =", detm.factor())
    S2 = PolynomialRing(QQ, ["m11", "m12", "m21", "m22"])
    # express in matrix coordinates m = W(omega)
    Gram = matrix(QQ, [w.list() for w in W1])        # t -> m = t * Gram
    tm = vector(S2, S2.gens()) * Gram.inverse().change_ring(S2)
    V2 = PolynomialRing(QQ, ["v1", "v2"])
    v1, v2 = V2.gens()
    tot = 1
    for c in range(6):
        o = 16 + 2 * c
        blk = At[o:o + 2, o:o + 2]
        dc = blk.det()
        tot *= dc
        Pc = P[c][0] * v1 ** 2 + P[c][1] * v1 * v2 + P[c][2] * v2 ** 2
        print("   block %d: P(v) =" % (c + 1), Pc.rows(), "; det of the block in the coordinates m = W(omega):",
              dc(*tm).factor())
    print("   => det A(omega) = const * det(W(omega))^8 * product of the six block determinants (degree 16 + 12 = 28)")

    # points of the cone: u = (X, 0, 0)
    for name, Xc in (("X = (e_1, e_2) (rank 2)", [1, 0, 0, 1, 0, 0, 0, 0]), ("X = (e_1, 0) (rank 1)", [1, 0, 0, 0, 0, 0, 0, 0])):
        u = vector(QQ, Xc + [0] * 20) * T
        assert all(u * a * u == 0 for a in A)
        print("   u = (X, 0, 0) with", name, ": q(u) = 0, rank of dq(u) =", matrix(QQ, [a * u for a in A]).rank())
    assert all((T[:8] * a * T[:8].transpose()).is_zero() and (T[8:16] * a * T[8:16].transpose()).is_zero() for a in A)
    print("   the 8-dimensional subspaces {Y = 0, v = 0} and {X = 0, v = 0} lie in the cone")
    for c in range(6):          # P_chi(v) has rank <= 1 identically, and the block determinant has rank 3
        Pc = P[c][0] * v1 ** 2 + P[c][1] * v1 * v2 + P[c][2] * v2 ** 2
        assert Pc.det() == 0
        o = 16 + 2 * c
        dc = At[o:o + 2, o:o + 2].det()
        Hs = matrix(QQ, 4, 4, [dc.derivative(a).derivative(b) for a in t for b in t])
        assert Hs.rank() == 3
    print("   each P_chi(v) is a 2 x 2 matrix of rank <= 1; each block determinant is a quadratic form of rank 3")
    assert all(any(not P[c][i].is_zero() for i in range(3)) for c in range(6))

    print("3. Signatures of A(omega), exact")
    seen = {}
    for tt in itertools.product((-2, -1, 0, 1, 2, 3), repeat=4):
        if tt == (0, 0, 0, 0):
            continue
        sg = L.signature(sum(tt[k] * A[k] for k in range(4)))
        seen.setdefault(sg, tt)
    for sg in sorted(seen):
        print("   signature (+, -, 0) =", sg, "  e.g. omega =", seen[sg])
    w14 = [tt for sg, tt in seen.items() if sg == (14, 14, 0)][0]
    print("   A(omega) for omega =", w14, "is nondegenerate of signature (14, 14):",
          "every linear subspace of M on which this form vanishes has dimension <= 14.")

    print("4. E-construction subspaces at x_0")
    Wv, Bn, inc, K, Gau, M = d["W"], d["B"], d["inc"], d["K"], d["Gau"], d["M"]
    GM = Gau.stack(M)
    cross = []
    for (a, b), (c, e) in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        cross.append([i for i, w in enumerate(Wv) if (w[a] != 0 and w[b] != 0) or (w[c] != 0 and w[e] != 0)])
    fcl = [list(range(8)), [j for j in range(8, 24) if sum(1 for x in Bn[j] if x < 0) % 2 == 0],
           [j for j in range(8, 24) if sum(1 for x in Bn[j] if x < 0) % 2 == 1]]
    Z = PolynomialRing(QQ, 10, "z")
    z = vector(Z, Z.gens())
    subs = []
    for kind, classes, off in (("16 vertices fixed, 8 apexes move", cross, 0), ("16 facets fixed, 8 facets move", fcl, 96)):
        for k in range(3):
            fixed = [i for i in range(24) if i not in classes[k]]
            cols = [off + 4 * i + s for i in fixed for s in range(4)]
            Vk = K.matrix_from_columns(cols).left_kernel().basis_matrix() * K
            cm = GM.solve_left(Vk)[:, 24:]
            forms = [cm * a * cm.transpose() for a in A]
            sp = matrix(QQ, [f.list() for f in forms]).rank()
            I = Z.ideal([z * f.change_ring(Z) * z for f in forms])
            pd = I.primary_decomposition()
            subs.append(cm.row_space())
            print("   %s, splitting %d: dim %d (mod gauge %d); restricted forms span a space of dim %d;"
                  % (kind, k, Vk.nrows(), cm.rank(), sp),
                  "cone: dim", I.dimension(), ", components", [(p.dimension(), max(g.degree() for g in p.gens())) for p in pd])
    tot = subs[0]
    for s in subs[1:]:
        tot = tot + s
    print("   sum of the six subspaces: dim", tot.dimension(), "; of the three vertex ones:",
          (subs[0] + subs[1] + subs[2]).dimension(), "; of the three facet ones:", (subs[3] + subs[4] + subs[5]).dimension())


if __name__ == "__main__":
    main()
