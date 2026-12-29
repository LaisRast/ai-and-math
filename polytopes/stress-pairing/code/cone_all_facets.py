"""
The cone formula with every facet in turn as the facet F_infinity of the Schlegel diagram.
 (1) for four polytopes, 42 charts: the right side computed by cone_formula.py equals the matrix of lk;
 (2) for four polytopes, 36 charts: the sign factor sigma of cone_formula.py is the sign that compares
     the orientation of its coordinates with the orientation of the chart in the text.  (This is an
     identity of linear algebra; the script computes both sides separately.)

  python3 cone_all_facets.py              (3 seconds; needs gmpy2)
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lk_random import Cone, Q, det, dot, nullspace, solve  # noqa: E402
import cone_formula  # noqa: E402
from examples import EXAMPLES, ex_D22, ex_bip_first, ex_bip_generic, ex_cross_pert  # noqa: E402


def neg(A):
    return [[-x for x in r] for r in A]


# ---- part (1)
signs = ""
for name, f in (("D2xD2", ex_D22), ("bipyr(prism) first", ex_bip_first),
                ("bipyr(prism) generic", ex_bip_generic), ("crosspolytope perturbed", ex_cross_pert)):
    C = Cone(f(), seedT=7, seedTs=8, seedside=9)
    Ls, Ms = C.stresses(), C.dual_stresses()
    A0 = C.lk_matrix(Ls, Ms)
    res = ""
    for j0 in range(C.m):
        B = cone_formula.cone_lk(C, Ls, Ms, seed=100 + j0, j0=j0)
        res += "+" if B == A0 else ("-" if B == neg(A0) else "X")
    nz = any(x != 0 for r in A0 for x in r)
    print("(1)", name, "g2", C.g2, "facets", C.m, "nonzero lk", nz, res, flush=True)
    signs += res
    if not nz:
        signs += "0"
ok1 = len(signs) == 42 and set(signs) == {"+"}

# ---- part (2)
I5 = [[Q(int(a == b)) for b in range(5)] for a in range(5)]
tot = good = 0
for name, f in EXAMPLES[:4]:
    C = Cone(f(), seedT=7, seedTs=8, seedside=9)
    res = ""
    for j0 in range(C.m):
        cone_formula.chart(C, j0, None)
        U = [list(u) for u in cone_formula.U_of[0]]            # U_1, U_2, U_3, lam
        Bm = U + [list(C.H[j0])]
        d = det(Bm)
        sigma = 1 if d > 0 else -1
        X = solve(Bm, I5, 5)                              # Bm X = 1; column a of X is the dual vector t_a
        t = [[X[c][a] for c in range(5)] for a in range(5)]
        assert all(dot(Bm[a], t[b]) == (1 if a == b else 0) for a in range(5) for b in range(5))
        ker = nullspace(U, 5)
        assert len(ker) == 1
        e = ker[0]
        if dot(C.H[j0], e) > 0:
            e = [-x for x in e]
        assert dot(C.H[j0], e) < 0 and all(dot(u, e) == 0 for u in U)
        d2 = det([t[0], t[1], t[2], t[3], [-x for x in e]])
        assert d2 != 0
        same = (1 if d2 > 0 else -1) == sigma
        tot += 1
        good += same
        res += "=" if same else "!"
    print("(2)", name, "facets", C.m, res, flush=True)
ok2 = tot == 36 and good == tot

ok = ok1 and ok2
print("cone_all_facets: (1) %d charts, sign + in %d; (2) sigma = orientation o_E in %d of %d charts: %s"
      % (len(signs), signs.count("+"), good, tot, ok))
sys.exit(0 if ok else 1)
