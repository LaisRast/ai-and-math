"""
invariants.py -- library: invariants of a structure (n, facet bitmasks) of fast_primes.py:
order of the automorphism group, 2-faces, number of edges, the incidence structure of the
non-simple vertices and the facets that are not tetrahedra, the 5-core of the incidence graph
(p7-prop-core), and stats(S), which collects them.

Not run directly.  Used by classes_analysis.py, linear_invariants.py, gyrobifastigium_class.py.
"""
import itertools
import fast_primes as fp
PC = int.bit_count


def aut_order(S):
    """|Aut| of the vertex-facet incidence structure = number of leaves of the search with the minimal form."""
    n, facets = S
    m = len(facets); N = n + m
    adj = [[] for _ in range(N)]
    for j, F in enumerate(facets):
        for v in range(n):
            if F >> v & 1:
                adj[v].append(n + j); adj[n + j].append(v)
    col0 = [(0, len(adj[i])) if i < n else (1, len(adj[i])) for i in range(N)]
    rk = {s: i for i, s in enumerate(sorted(set(col0)))}
    col0 = [rk[s] for s in col0]
    best = [None, 0]

    def refine(col, k):
        while True:
            sig = [(col[i], tuple(sorted([col[j] for j in adj[i]]))) for i in range(N)]
            ss = sorted(set(sig))
            if len(ss) == k:
                return col, k
            r = {s: i for i, s in enumerate(ss)}
            col = [r[s] for s in sig]; k = len(ss)

    def search(col, k):
        col, k = refine(col, k)
        if k == N:
            form = sorted([sum([1 << col[v] for v in adj[n + j]]) for j in range(m)])
            if best[0] is None or form < best[0]:
                best[0] = form; best[1] = 1
            elif form == best[0]:
                best[1] += 1
            return
        cells = {}
        for i in range(N):
            cells.setdefault(col[i], []).append(i)
        c = min(((len(x), c) for c, x in cells.items() if len(x) > 1))[1]
        cell = cells[c]
        for u in cell:
            col2 = [2 * x for x in col]
            for i in cell:
                if i != u:
                    col2[i] += 1
            ss = sorted(set(col2)); r = {s: i for i, s in enumerate(ss)}
            search([r[x] for x in col2], len(ss))
    search(col0, len(rk))
    return best[1]


def two_faces(S):
    n, facets = S
    out = set()
    for a, b in itertools.combinations(facets, 2):
        c = a & b
        if PC(c) >= 3:
            out.add(c)
    return out


def edges(S):
    n, facets = S
    cnt = 0
    for u in range(n):
        for w in range(u + 1, n):
            bb = 1 << u | 1 << w
            x = -1; k = 0
            for F in facets:
                if F & bb == bb:
                    x &= F; k += 1
            if k and x == bb:
                cnt += 1
    return cnt


def sub_incidence(S, vs, fs):
    """Canonical form of the incidence structure restricted to the vertices vs and facets fs (index lists)."""
    n, facets = S
    pos = {v: i for i, v in enumerate(vs)}
    masks = tuple(sum(1 << pos[v] for v in vs if facets[j] >> v & 1) for j in fs)
    return fp.canon((len(vs), masks))


def core5(S, k=5):
    """The k-core (k = 5) of the vertex-facet incidence graph: delete repeatedly vertices in < k remaining
    facets and facets with < k remaining vertices.  Returns (vertex list, facet index list)."""
    n, facets = S
    vs = set(range(n)); fs = set(range(len(facets)))
    while True:
        ch = False
        for j in list(fs):
            if sum(1 for v in vs if facets[j] >> v & 1) < k:
                fs.discard(j); ch = True
        for v in list(vs):
            if sum(1 for j in fs if facets[j] >> v & 1) < k:
                vs.discard(v); ch = True
        if not ch:
            return sorted(vs), sorted(fs)


def stats(S):
    n, facets = S
    m = len(facets)
    deg = [sum(1 for F in facets if F >> v & 1) for v in range(n)]
    tf = two_faces(S)
    f2 = len(tf)
    f1 = edges(S)
    assert n - f1 + f2 - m == 0
    ns = [v for v in range(n) if deg[v] > 4]
    nt = [j for j in range(m) if PC(facets[j]) > 4]
    cv, cf = core5(S)
    return dict(
        f0=n, f3=m, f1=f1, f2=f2,
        f1_plus_f2=f1 + f2,
        nontri=sum(1 for c in tf if PC(c) > 3),
        nontri_sizes=tuple(sorted(PC(c) for c in tf if PC(c) > 3)),
        n_nonsimple=len(ns), n_nontetra=len(nt), n_ns_plus_nt=len(ns) + len(nt),
        big_facets=tuple(sorted(PC(facets[j]) for j in nt)),
        big_degrees=tuple(sorted(deg[v] for v in ns)),
        max_size=max(max(deg), max(PC(F) for F in facets)),
        core1=sub_incidence(S, ns, nt),
        core5=sub_incidence(S, cv, cf),
        core5_size=(len(cv), len(cf)),
        aut=aut_order(S),
    )
