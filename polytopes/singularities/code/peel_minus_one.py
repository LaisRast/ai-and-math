"""
Class C_1 (Theorem 3.2 (2)): for each of the 126 types with at most 9 vertices that are
not flag-peelable, is there an incidence e such that the incidence structure P - e is
flag-peelable (with the face lattice of P for the independence tests)?  If so, the type is of
class C_1: corank J <= 1 at every realization (Lemma 3.11).

The 126 types are the labels n/line of data/vertex-orders.tsv.  If flag_peeling.py has
been run for n = 5, ..., 9 (files generated/not-flag-peelable-<n>.txt), the script checks that these
are exactly the types that are not flag-peelable.  Also checks that each of the 126 is not
flag-peelable itself.

Usage: python3 peel_minus_one.py
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, Polyhedron  # noqa: E402
from polytope_lib import homogeneous_data  # noqa: E402
import firsching  # noqa: E402


def peel_minus(nV, nH, inc, removed):
    full_vf = [set() for _ in range(nV)]
    full_fv = [set() for _ in range(nH)]
    for i, j in inc:
        full_vf[i].add(j)
        full_fv[j].add(i)
    full_vf = [frozenset(s) for s in full_vf]
    full_fv = [frozenset(s) for s in full_fv]
    rem = set(removed)

    def flag_independent_vertices(N):
        if len(N) <= 3:
            return True
        if len(N) > 4:
            return False
        for u in N:
            rest = [x for x in N if x != u]
            common = frozenset.intersection(*[full_vf[x] for x in rest])
            join = frozenset.intersection(*[full_fv[j] for j in common])
            if u not in join:
                return True
        return False

    def flag_independent_facets(M):
        if len(M) <= 3:
            return True
        if len(M) > 4:
            return False
        for F in M:
            rest = [x for x in M if x != F]
            meet = frozenset.intersection(*[full_fv[x] for x in rest])
            if not meet <= full_fv[F]:
                return True
        return False

    aliveV, aliveH = set(range(nV)), set(range(nH))
    changed = True
    while changed:
        changed = False
        for i in list(aliveV):
            if flag_independent_facets([j for j in full_vf[i] if j in aliveH and (i, j) not in rem]):
                aliveV.discard(i)
                changed = True
        for j in list(aliveH):
            if flag_independent_vertices([i for i in full_fv[j] if i in aliveV and (i, j) not in rem]):
                aliveH.discard(j)
                changed = True
    return not aliveV and not aliveH


if __name__ == "__main__":
    labels = [r[0] for r in firsching.orders()]
    print("types in data/vertex-orders.tsv:", len(labels), "distinct:", len(set(labels)))
    files = [os.path.join(HERE, "generated", f"not-flag-peelable-{n}.txt") for n in range(5, 10)]
    if all(os.path.exists(f) for f in files):
        nf = [l.strip() for f in files for l in open(f) if l.strip()]
        print("not flag-peelable according to flag_peeling.py:", len(nf), "; same set as data/vertex-orders.tsv:",
              sorted(nf) == sorted(labels))
    else:
        print("(flag_peeling.py output for n = 5..9 not found; comparison skipped)")
    good = bad = 0
    nremovable = []
    for lab in labels:
        f, f03, pts = firsching.realization(lab)
        P = Polyhedron(vertices=[[QQ(x) for x in p] for p in pts], base_ring=QQ)
        V, H, inc = homogeneous_data(P)
        assert not peel_minus(len(V), len(H), inc, [])
        es = [e for e in inc if peel_minus(len(V), len(H), inc, [e])]
        nremovable.append(len(es))
        if es:
            good += 1
        else:
            bad += 1
            print("no single incidence works:", lab, f, flush=True)
    print("none of the", len(labels), "types is flag-peelable")
    print("incidences e with P - e flag-peelable: min", min(nremovable), "max", max(nremovable))
    print(f"{good} of {good + bad} types: P - e is flag-peelable for some incidence e")
