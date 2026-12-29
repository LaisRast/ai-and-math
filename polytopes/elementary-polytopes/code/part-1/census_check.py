"""
census_check.py -- independent of census_g2.py (pure Python, own convex hull from recheck_lib.py,
no Sage).  The elementary types with at most 9 vertices are read from Firsching's files (g_2 = 0
by the f_03 of the file, then recomputed from the own hull).

  * Theorem 1.4, case (f0, f3) = (7, 7): the only elementary type that is not a pyramid is P_7;
  * the remark after the proof of Theorem 1.4: there are exactly four elementary types with
    f0 + f3 = 15 that are not pyramids, two with (f0, f3) = (7, 8) and two with (8, 7);
  * all these types are flag-peelable (Section 2.4), and all except the simplex have a simple
    vertex or a simplex facet.  Part II proves this for all elementary 4-polytopes.

Run:  python3 census_check.py
Expected output:
  elementary types with 5, ..., 9 vertices: 1, 3, 16, 240, 5953 of 1, 4, 31, 1294, 274148
  (f0, f3) of the non-pyramids with f0 + f3 = 14: (6, 8), (7, 7), (8, 6), one of each
  (f0, f3) of the non-pyramids with f0 + f3 = 15: (7, 8) twice, (8, 7) twice
  not flag-peelable: 0;  without simple vertex and simplex facet: 0
Runtime: about 20 seconds (single thread).
"""
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from recheck_lib import Comb, hull, homog, parse_points, read_firsching  # noqa: E402
from paths import firsching_file  # noqa: E402

P7 = ["12456", "12356", "02346", "01345", "3456", "0124", "0123"]     # facets, Section 7


def isomorphic(n, A, B):
    from itertools import permutations
    A, B = {frozenset(F) for F in A}, {frozenset(F) for F in B}
    return len(A) == len(B) and any({frozenset(p[i] for i in F) for F in A} == B
                                    for p in permutations(range(n)))


def main():
    small, notflag, nostart, seven = Counter(), 0, 0, []
    for n in range(5, 10):
        total = elem = 0
        for ln, f, f03, pts in read_firsching(firsching_file(n)):
            total += 1
            if f03 - 3 * (f[0] + f[3]) + 10 != 0:
                continue
            elem += 1
            P = homog(parse_points(pts))
            fac, _ = hull(P)
            C = Comb(len(P), fac)
            assert C.f == tuple(f) and C.f03 == f03 and C.g2 == 0 and C.sane(), (n, ln)
            notflag += bool(C.flag_peel())
            nostart += not C.simple_vertices() and not C.simplex_facets()
            if not C.is_pyramid() and C.n + C.m <= 15:
                small[(C.n, C.m)] += 1
                if (C.n, C.m) == (7, 7):
                    seven.append(fac)
        print(f"{n} vertices: {total} types, {elem} elementary", flush=True)
    for s in (14, 15):
        print(f"non-pyramids with f0 + f3 = {s}:", sorted((k, v) for k, v in small.items() if sum(k) == s))
    print("the one with (7, 7) is P_7:",
          len(seven) == 1 and isomorphic(7, seven[0], [[int(x) for x in F] for F in P7]))
    print("not flag-peelable:", notflag)
    print("without simple vertex and simplex facet:", nostart)


if __name__ == "__main__":
    main()
