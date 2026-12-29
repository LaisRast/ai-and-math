"""
primes_decompose.py -- p7-thm-one-census (first implementation) and p7-thm-obstructed: reduce 4-polytopes to
prime classes by reducing steps (Definition 2.4): the splitting of a connected sum along a simplex,
for the polytope or its polar, and removal moves with q >= 1.  Library of the other primes_*.py.

A structure is PRIME here if it is not the simplex, has no move with q >= 1, and neither it nor
its dual is a connected sum along a simplex.  Moves with q = 0 (flips) do not make the structure
smaller; when only flips are available the flip class is searched breadth-first for a structure
with a reducing step, and if there is none the class is reported as one prime class (represented
by its smallest canonical form).  A flip class with more than LIMIT = 400 members is not
searched to the end and is reported as `unresolved` (flip-class size=-1).

Everything is combinatorial (vertex-facet incidences from Sage; removal_moves.py).  The reduction
is greedy: a splitting, else a polar splitting, else a move with maximal q.

  python3 primes_decompose.py census G [STEP]   the types with <= 9 vertices of [Fir20] with
                                                g_2 = G (every STEP-th)
  python3 primes_decompose.py obstructed        the 126 obstructed types (data/02b-leftovers.tsv)

Output: one line `# name number-of-primes` per type, then the summary.
Expected output of `census 1` (last lines): `20299 types; reductions through a flip class: 29266`,
`prime classes found: 1`, `prime #0: f0=6 f3=9 g2=1 flip-class size=4 ...`, `[0] : 20299 6-4`.
Expected output of `obstructed`: `126 types; ...`, `prime classes found: 62`, and each
decomposition is a single class.
`census 2 250` (every 250th type with g_2 = 2, 177 types): `prime
classes found: 16`, ten of them unresolved (flip-class size=-1, more than LIMIT members).
Runtime: `census 1` 7 minutes; `census 2 250` 2 minutes; `obstructed` 11 seconds.
"""
import itertools
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
CODE = HERE
sys.path.insert(0, CODE)
from removal_moves import dual, g2, moves, canon, structure_of  # noqa: E402
from firsching import parse  # noqa: E402
from paths import firsching_file, data_file  # noqa: E402


LIMIT = 400


def relabel(S):
    verts, facets = S
    m = {v: i for i, v in enumerate(sorted(verts))}
    return tuple(range(len(verts))), tuple(frozenset(m[v] for v in F) for F in facets)


def conn_sum(S):
    """A set T of four vertices whose four triangles are 2-faces and which is not a facet."""
    verts, facets = S
    fs = set(facets)
    tri = set()
    for a, b in itertools.combinations(facets, 2):
        c = a & b
        if len(c) == 3:
            tri.add(c)
    tl = sorted(tri, key=sorted)
    for x, y in itertools.combinations(tl, 2):
        T = x | y
        if len(T) != 4 or T in fs:
            continue
        if all(frozenset(t) in tri for t in itertools.combinations(sorted(T), 3)):
            return T
    return None


def split(S, T):
    verts, facets = S
    cut = {frozenset(t) for t in itertools.combinations(sorted(T), 3)}
    n = len(facets)
    adj = {i: [] for i in range(n)}
    for i, j in itertools.combinations(range(n), 2):
        c = facets[i] & facets[j]
        if len(c) >= 3 and c not in cut:
            adj[i].append(j)
            adj[j].append(i)
    comp = {}
    k = 0
    for s in range(n):
        if s in comp:
            continue
        st = [s]
        comp[s] = k
        while st:
            u = st.pop()
            for w in adj[u]:
                if w not in comp:
                    comp[w] = k
                    st.append(w)
        k += 1
    assert k == 2, ("connected sum does not split into two parts", k)
    out = []
    for c in (0, 1):
        fc = [facets[i] for i in range(n) if comp[i] == c] + [T]
        vs = frozenset().union(*fc)
        out.append(relabel((tuple(sorted(vs)), tuple(fc))))
    assert g2(out[0]) + g2(out[1]) == g2(S)
    return out


def is_simplex(S):
    return len(S[0]) == 5 and len(S[1]) == 5


def reducible_step(S):
    """One reducing step, or None.  Returns a list of structures replacing S."""
    T = conn_sum(S)
    if T is not None:
        return split(S, T)
    D = relabel(dual(S))
    T = conn_sum(D)
    if T is not None:
        return [relabel(dual(X)) for X in split(D, T)]
    dec = [m for m in moves(S) if m[3] >= 1]
    if dec:
        return [relabel(max(dec, key=lambda m: m[3])[2])]
    return None


def decompose(S, info):
    """List of canonical forms of the prime classes of S."""
    todo = [relabel(S)]
    primes = []
    while todo:
        X = todo.pop()
        if is_simplex(X):
            continue
        r = reducible_step(X)
        if r is not None:
            todo.extend(r)
            continue
        # only flips (or nothing): search the flip class
        seen = {canon(X): X}
        frontier = [X]
        found = None
        while frontier and found is None:
            nxt = []
            for Y in frontier:
                for m in moves(Y):
                    Z = relabel(m[2])
                    k = canon(Z)
                    if k in seen:
                        continue
                    seen[k] = Z
                    r = reducible_step(Z)
                    if r is not None:
                        found = r
                        break
                    nxt.append(Z)
                if found:
                    break
            frontier = nxt
            if len(seen) > LIMIT:
                break
        if found is not None:
            info["flips"] += 1
            todo.extend(found)
        elif len(seen) > LIMIT:
            key = ("unresolved", len(X[0]), len(X[1]), g2(X))
            primes.append(key)
            info["reps"].setdefault(key, dict(f0=len(X[0]), f3=len(X[1]), g2=g2(X), cls=-1,
                                              facets=sorted(sorted(F) for F in X[1])))
        else:
            key = min(seen)
            rep = seen[key]
            primes.append(key)
            if key not in info["reps"]:
                info["reps"][key] = dict(f0=len(rep[0]), f3=len(rep[1]), g2=g2(rep), cls=len(seen),
                                         facets=sorted(sorted(F) for F in rep[1]))
    return tuple(sorted(primes))


def describe(rep):
    facets = [frozenset(F) for F in rep["facets"]]
    n = rep["f0"]
    deg = Counter(v for F in facets for v in F)
    return dict(simplicial=all(len(F) == 4 for F in facets), simple=all(deg[v] == 4 for v in range(n)),
                facet_sizes=sorted(Counter(len(F) for F in facets).items()),
                vertex_degrees=sorted(Counter(deg.values()).items()))


if __name__ == "__main__":
    mode = sys.argv[1]
    items = []
    if mode == "census":
        G = int(sys.argv[2])
        step = int(sys.argv[3]) if len(sys.argv) > 3 else 1
        k = 0
        for n in (6, 7, 8, 9):
            for ln, l in enumerate(open(firsching_file(n))):
                if l.strip():
                    f, f03_, pts = parse(l)
                    if f03_ - 3 * (f[0] + f[3]) + 10 == G:
                        if k % step == 0:
                            items.append((f"{n}-{ln + 1}", pts))
                        k += 1
    elif mode == "obstructed":
        left = [l.rstrip("\n").split("\t") for l in open(data_file("02b-leftovers.tsv"))][1:]
        lines = {n: open(firsching_file(n)).read().split("\n") for n in (8, 9)}
        for c in left:
            if int(c[6]) > 0:
                items.append((f"{c[0]}-{c[1]}", parse(lines[int(c[0])][int(c[1]) - 1])[2]))
    info = dict(flips=0, reps={})
    tab = Counter()
    first = {}
    for name, pts in items:
        S, _ = structure_of(pts)
        pr = decompose(S, info)
        tab[pr] += 1
        first.setdefault(pr, name)
        print("#", name, len(pr), flush=True)
    ids = {k: i for i, k in enumerate(sorted(info["reps"], key=lambda k: (info["reps"][k]["g2"], str(k))))}
    print(len(items), "types;", "reductions through a flip class:", info["flips"])
    print("prime classes found:", len(ids))
    for k, i in sorted(ids.items(), key=lambda t: t[1]):
        r = info["reps"][k]
        print(f"  prime #{i}: f0={r['f0']} f3={r['f3']} g2={r['g2']} flip-class size={r['cls']} "
              f"{describe(r)} facets={r['facets']}")
    print("decompositions (multiset of prime ids): count, first example")
    for pr, cnt in sorted(tab.items(), key=lambda t: -t[1]):
        print("  ", sorted(ids[k] for k in pr), ":", cnt, first[pr])
