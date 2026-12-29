"""
census_g2.py -- g_2 from the face lattices of Firsching's classification [Fir20] of the
4-polytopes with <= 9 vertices (data/firsching/, fetch with ./fetch_data.sh).

  python3 census_g2.py seven [MAXN]
      Theorem 1.4 (proof, case (f0, f3) = (7, 7)): g_2 of all types with <= MAXN (default 7)
      vertices (g_2 = f03 - 3(f0 + f3) + 10, and again from the face lattice by the class Poly of
      dpolytope.py, asserted equal), the elementary types with f0 + f3 <= 15 (pyramid?, c), and the
      non-pyramids with f0 + f3 = 14: identification, duals, Gale diagram of the one with 7
      vertices, and an enumeration of the labelled Gale diagrams on <= 3 diameters with its face
      lattice.
      Expected: "counts: [((5, 'all'), 1), ((5, 'elem'), 1), ((6, 'all'), 4), ((6, 'elem'), 3),
      ((7, 'all'), 31), ((7, 'elem'), 16)]"; exactly two lines "non-pyramid with f0+f3=14":
        (6, 3) f=[6, 14, 16, 8]: named=['bipyramid over D3 (= D3 (+) D1)'] self-dual=False
        (7, 4) f=[7, 17, 17, 7]: named=[] self-dual=True
      The second is P_7, the only elementary non-pyramid with (f0, f3) = (7, 7); its Gale
      diagram has 3 diameters and "classes modulo the reflection fixing ray 0: 1".
      Runtime: about 1 second (MAXN = 7).
"""
import itertools
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import firsching_file  # noqa: E402


def seven(maxn=7):
    """g_2 of all types with <= maxn vertices; the elementary types with f0 + f3 <= 15."""
    import re, itertools, collections
    from sage.all import QQ, matrix, vector, Polyhedron, sage_eval
    from dpolytope import Poly

    pat = re.compile(r"^\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])\s*$")
    tab = collections.Counter(); cands = []
    for n in range(5, maxn + 1):
        with open(firsching_file(n)) as fh:
            for idx, line in enumerate(fh, 1):
                mt = pat.match(line)
                assert mt, line[:60]
                f0, f1, f2, f3, f03 = (int(mt.group(t)) for t in range(1, 6))
                assert f0 - f1 + f2 - f3 == 0
                g2 = f03 - 3 * (f0 + f3) + 10
                assert g2 >= 0
                tab[(n, 'all')] += 1
                if g2 == 0:
                    tab[(n, 'elem')] += 1
                    if f0 + f3 <= 15:
                        cands.append((n, idx, (f0, f1, f2, f3), f03, mt.group(6)))
    print("counts:", sorted(tab.items()))

    def parse(s):
        return [tuple(QQ(x.strip()) for x in row.split(',')) for row in s[2:-2].split('], [')]

    polys = {}
    print("elementary types with f0 + f3 <= 15:")
    for (n, idx, f, f03, s) in cands:
        P = Poly(parse(s))
        assert tuple(P.fvec) == f and len(P.inc) == f03
        assert P.g2_formula() == 0 and f03 - 3 * (f[0] + f[3]) + 10 == 0      # both formulas for g_2
        pyrm = any(len(F) == P.n - 1 for F in P.fac)
        simplicial = all(len(F) == 4 for F in P.fac)
        simple = all(sum(1 for F in P.fac if i in F) == 4 for i in range(P.n))
        c = len(P.C_basis())
        print(f"  {n}-{idx}: f={f} f03={f03} f0+f3={f[0]+f[3]} pyramid={pyrm} simplicial={simplicial} simple={simple} c={c} facet sizes={sorted(len(F) for F in P.fac)}")
        polys[(n, idx)] = (P, pyrm)

    def sagepoly(P):
        return Polyhedron(vertices=[list(w) for w in P.w], base_ring=QQ)

    # identification of the non-pyramids with f0 + f3 = 14
    from d5_examples import simplex, prod, bipyr, pyr
    named = {'bipyramid over D3 (= D3 (+) D1)': Polyhedron(vertices=bipyr(simplex(3)), base_ring=QQ),
             'D3 x D1': Polyhedron(vertices=prod(simplex(3), simplex(1)), base_ring=QQ)}
    for key, (P, pyrm) in sorted(polys.items()):
        if pyrm or P.n + P.m != 14: continue
        Q = sagepoly(P)
        ids = [nm for nm, R in named.items() if Q.is_combinatorially_isomorphic(R)]
        sd = Q.is_combinatorially_isomorphic((Q - Q.center()).polar())
        print(f"non-pyramid with f0+f3=14: {key} f={P.fvec}: named={ids} self-dual={sd}")
        for key2, (P2, _) in sorted(polys.items()):
            if key2 != key and P2.n == P.m and P2.m == P.n:
                Q2 = sagepoly(P2)
                if Q2.is_combinatorially_isomorphic((Q - Q.center()).polar()):
                    print(f"    dual of {key} is {key2}")
        if P.n == 7:
            # Gale diagram
            G = matrix(QQ, [P.V[i] for i in range(7)]).left_kernel().basis_matrix().transpose()   # 7 x 2
            lines = set()
            for r in G.rows():
                assert r != 0
                t = r / [x for x in r if x != 0][0]
                lines.add(tuple(t))
            print(f"    Gale diagram: {[tuple(r) for r in G.rows()]}; number of diameters = {len(lines)}")
            # brute force: all labelled Gale diagrams on <= 3 lines (6 rays in hexagonal position) with the
            # labelled face lattice of P; label 0 on ray 0.
            ok = [False] * 64
            for mask in range(1, 64):
                R = [k for k in range(6) if mask >> k & 1]
                if len(R) == 1: continue
                if len(R) == 2 and (R[1] - R[0]) == 3: ok[mask] = True; continue
                gaps = [((R[(t + 1) % len(R)] - R[t]) % 6) or 6 for t in range(len(R))]
                ok[mask] = max(gaps) < 3
            faces = set(P.faces)
            full = frozenset(range(7))
            subsets = [frozenset(S) for r in range(1, 7) for S in itertools.combinations(range(7), r)]
            want = [(sorted(S), (full - S) in faces) for S in subsets]
            # order tests so that small subsets come first (fast rejection)
            sols = []
            for asg in itertools.product(range(6), repeat=6):
                a = (0,) + asg
                good = True
                for S, w in want:
                    mask = 0
                    for i in S: mask |= 1 << a[i]
                    if ok[mask] != w: good = False; break
                if good: sols.append(a)
            print(f"    labelled 3-diameter Gale diagrams with this face lattice, vertex 0 on ray 0: {len(sols)}")
            for a in sols: print("     ", a, " mirror:", tuple((-x) % 6 for x in a))
            orb = set(min(a, tuple((-x) % 6 for x in a)) for a in sols)
            print(f"    classes modulo the reflection fixing ray 0: {len(orb)}")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "seven"
    if mode == "seven":
        seven(int(sys.argv[2]) if len(sys.argv) > 2 else 7)
    else:
        raise SystemExit("usage: python3 census_g2.py seven [MAXN]")
