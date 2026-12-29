"""
peelable_classes.py -- the computations in the proof of p7-thm-everywhere.

(2) For each of the 43 prime classes with g_2 = 2 that are reached from polytopes with at most
    nine vertices, other than E = C_1: a member with at most nine vertices that is flag-peelable.
    The peeling order is printed with the option -v, and it is checked again from the definition
    (p1-def-flag).  The remaining five classes of p7-tab-classes are polar to classes among
    these 43 (field "polar" of data/28-classes.json).
(1) The polytope 8-102, a member of E: it is not flag-peelable; it has a prism tube, three
    quadrilateral 2-faces A_r A_(r+1) B_(r+1) B_r that do not lie in a common facet
    (p1-prop-elem-tube); and after the deletion of one incidence its incidence graph has an
    ordering as in p7-lem-minus-one.

The members with at most nine vertices are read from data/28-classes.json by their names n-line;
their facets are computed from the coordinates of [Fir20] by exact hulls (independent_lib.py).

Run:  python3 peelable_classes.py [-v]
Expected output: `43 classes with a flag-peelable member with at most 9 vertices: True`,
`of the 809 members with at most 9 vertices flag-peelable: 809`, `the five other classes are
polar to classes among the 43: True`, `8-102: flag-peelable False; prism tubes ...; incidences whose
deletion gives an ordering: ...`, `all checks: True`.  Plain Python, about 5 seconds.
"""
import itertools
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import data_file, firsching_file  # noqa: E402
import independent_lib as il  # noqa: E402

VERBOSE = "-v" in sys.argv


def flag_independent(N, sets, cosets):
    """N: indices; sets[x] = the nodes of the other kind incident to x; cosets = the converse.
    N is flag-independent iff its elements have an ordering x_1, x_2, ... such that every x_k with
    k >= 4 does not lie in the smallest face that contains the previous ones (for facets: does not
    contain their intersection)."""
    N = frozenset(N)
    if len(N) <= 3:
        return True
    for x in N:
        rest = N - {x}
        common = frozenset.intersection(*[sets[y] for y in rest])
        closure = frozenset.intersection(*[cosets[j] for j in common]) if common else None
        if closure is not None and x not in closure and flag_independent(rest, sets, cosets):
            return True
    return False


def order(n, facets, deleted=None):
    """a peeling order of the incidence graph without the edge `deleted`, or None"""
    fv = [frozenset(F) for F in facets]
    vf = [frozenset(j for j, F in enumerate(fv) if i in F) for i in range(n)]
    nb = {("v", i): set(("f", j) for j in vf[i]) for i in range(n)}
    nb.update({("f", j): set(("v", i) for i in fv[j]) for j in range(len(fv))})
    if deleted:
        i, j = deleted
        nb[("v", i)].discard(("f", j))
        nb[("f", j)].discard(("v", i))
    left, seq = set(nb), []

    def ok(z):
        N = [y[1] for y in nb[z] & left]
        return flag_independent(N, fv, vf) if z[0] == "v" else flag_independent(N, vf, fv)

    while left:
        z = next((z for z in sorted(left) if ok(z)), None)
        if z is None:
            return None
        left.discard(z)
        seq.append(z)
    seq.reverse()
    # check from the definition: earlier neighbours form a flag-independent set
    for l, z in enumerate(seq):
        N = [y[1] for y in nb[z] if y in seq[:l]]
        assert flag_independent(N, fv, vf) if z[0] == "v" else flag_independent(N, vf, fv)
    return seq


def read_facets(line):
    """the facets, by an exact hull, compared with the f-vector of the file"""
    f, f03, pts = il.parse_line(line)
    S = frozenset(il.hull_facets(pts).keys())
    assert il.fvector(S) == tuple(f) and sum(map(len, S)) == f03
    return sorted(sorted(F) for F in S)


def prism_tubes(n, facets):
    fv = [frozenset(F) for F in facets]
    vf = [frozenset(j for j, F in enumerate(fv) if i in F) for i in range(n)]
    two = {A & B for A, B in itertools.combinations(fv, 2) if len(A & B) >= 3}

    def edge(a, b):
        return frozenset.intersection(*[fv[j] for j in vf[a] & vf[b]] or [frozenset()]) == {a, b}

    quads = [G for G in two if len(G) == 4]
    out = []
    for t in itertools.combinations(quads, 3):
        if any(set().union(*t) <= F for F in fv):
            continue
        e = [t[0] & t[1], t[1] & t[2], t[2] & t[0]]          # the pairs {A_r, B_r}
        if all(len(x) == 2 for x in e) and len(set().union(*e)) == 6 and all(edge(*x) for x in e):
            out.append(tuple(sorted(map(sorted, t))))
    return out


def main():
    classes = json.load(open(data_file("28-classes.json")))
    from names import name
    want = {}
    for k, c in classes.items():
        if c["from_census"] and k in name:
            for m in c["census_members"]:
                want[m] = k
    facets = {}
    for n in range(6, 10):
        lines = {int(m.split("-")[1]) for m in want if m.startswith(f"{n}-")}
        with open(firsching_file(n)) as fh:
            for ln, line in enumerate(fh, 1):
                if ln in lines:
                    facets[f"{n}-{ln}"] = (n, read_facets(line))
    done, total, good = {}, 0, 0
    for m, k in sorted(want.items()):
        if name[k] == 1:
            continue
        total += 1
        s = order(*facets[m])
        if s:
            good += 1
            if k not in done:
                done[k] = m
                if VERBOSE:
                    print(f"C_{name[k]}: {m}", [list(F) for F in facets[m][1]], "order", s)
    ok = len(done) == 43
    print("43 classes with a flag-peelable member with at most 9 vertices:", ok)
    print(f"of the {total} members with at most 9 vertices flag-peelable: {good}")
    rest = [k for k in name if k not in done and name[k] != 1]
    ok2 = len(rest) == 5 and all(str(classes[k]["polar"]) in done for k in rest)
    print("the five other classes are polar to classes among the 43:", ok2)
    n, F = facets["8-102"]
    inc = [(i, j) for j, G in enumerate(F) for i in G]
    tubes = prism_tubes(n, F)
    minus = [e for e in inc if order(n, F, e)]
    print(f"8-102: flag-peelable {order(n, F) is not None}; prism tubes {tubes}; "
          f"incidences whose deletion gives an ordering: {len(minus)} of {len(inc)}")
    if VERBOSE:
        print("8-102 facets", [list(G) for G in F], "without", minus[0], "order", order(n, F, minus[0]))
    ok3 = want["8-102"] and name[want["8-102"]] == 1 and order(n, F) is None and tubes and minus
    print("all checks:", bool(ok and ok2 and ok3))


if __name__ == "__main__":
    main()
