"""
fast_primes.py -- library: prime decomposition of 4-polytopes, second implementation (p7-sec-two,
after p7-thm-two).  Combinatorial, pure Python, no Sage.

A structure is (n, facets): n = number of vertices (labels 0..n-1), facets = tuple of int bitmasks.
Same operations as removal_moves.py and primes_decompose.py (the first implementation), written
independently of them:
  move I (remove a simple vertex), move II (the polar operation), q = number of tetrahedra at the
  vertex; flip = move with q = 0; connected sum along a missing tetrahedron (structure or polar).
Canonical form: own colour refinement + individualization (exact; minimum over all leaves).
Decomposer.outcome(S) = the sorted tuple of the prime classes to which S reduces (greedy: first
splitting, else first polar splitting, else a move with maximal q; if there is none, the flip
class is searched breadth-first, and it is a prime class if it is exhausted without a reducing
step).

Not run directly.  Used by census_classes.py, classes_analysis.py, classes_tables.py,
linear_invariants.py, random_order.py, all_outcomes.py,
gyrobifastigium_class.py, validate_unit.py, validate_e2e.py.  The comparison with the first
implementation is in validate_unit.py and validate_e2e.py.
"""
import itertools
import random
import sys

sys.setrecursionlimit(100000)
PC = int.bit_count


# ----------------------------------------------------------------------------- basics
def dual(S):
    n, facets = S
    return (len(facets), tuple(sum(1 << j for j, F in enumerate(facets) if F >> v & 1) for v in range(n)))


def f03(S):
    return sum(PC(F) for F in S[1])


def g2(S):
    return f03(S) - 3 * (S[0] + len(S[1])) + 10


def is_simplex(S):
    return S[0] == 5 and len(S[1]) == 5


def compress(facets):
    """Relabel the vertices that occur to 0..k-1 (order preserving)."""
    used = 0
    for F in facets:
        used |= F
    vs = [i for i in range(used.bit_length()) if used >> i & 1]
    if len(vs) == used.bit_length():
        return len(vs), tuple(facets)
    pos = {v: i for i, v in enumerate(vs)}
    out = []
    for F in facets:
        G = 0
        for v in vs:
            if F >> v & 1:
                G |= 1 << pos[v]
        out.append(G)
    return len(vs), tuple(out)


def move_I(S, v):
    """Remove the simple vertex v. Returns (structure, q)."""
    n, facets = S
    b = 1 << v
    at = [F for F in facets if F & b]
    assert len(at) == 4
    T = 0
    for i in range(4):
        e = (at[(i + 1) & 3] & at[(i + 2) & 3] & at[(i + 3) & 3]) & ~b
        assert PC(e) == 1, "not an edge"
        T |= e
    assert PC(T) == 4
    new = [F for F in facets if not F & b]
    q = 0
    for F in at:
        if PC(F) >= 5:
            new.append(F ^ b)
        else:
            q += 1
    assert T not in new
    new.append(T)
    # relabel: vertex n-1 takes the label v
    if v != n - 1:
        top = 1 << (n - 1)
        new = [(F ^ top) | b if F & top else F for F in new]
    return (n - 1, tuple(new)), q


def moves(S):
    """All moves: list of (kind, node, new structure, q)."""
    n, facets = S
    out = []
    if n == 5:
        return out
    deg = [0] * n
    for F in facets:
        v = 0
        while F:
            if F & 1:
                deg[v] += 1
            F >>= 1
            v += 1
    for v in range(n):
        if deg[v] == 4:
            r = move_I(S, v)
            out.append(("I", v, r[0], r[1]))
    if any(PC(F) == 4 for F in facets) and len(facets) > 5:
        D = dual(S)
        for t, F in enumerate(facets):
            if PC(F) == 4:
                r = move_I(D, t)
                X = dual(r[0])
                # vertices of S that lay in exactly four facets, one of them t, have disappeared:
                X = (X[0], tuple(X[1]))
                out.append(("II", t, compress_dual(X), r[1]))
    return out


def compress_dual(X):
    """dual() of a structure keeps all labels; nothing to compress (every facet of the dual
    structure is a vertex of the original with >= 4 facets)."""
    assert all(F for F in X[1])
    return X


def conn_sums(S):
    """All sets T (bitmask) of four vertices whose four triangles are 2-faces and that are not a facet."""
    n, facets = S
    fs = set(facets)
    tri = set()
    for a, b in itertools.combinations(facets, 2):
        c = a & b
        if PC(c) == 3:
            tri.add(c)
    out = set()
    for x in tri:
        for w in range(n):
            if x >> w & 1:
                continue
            T = x | 1 << w
            if T in fs or T in out:
                continue
            ok = True
            y = x
            while y:
                low = y & -y
                if (T ^ low) not in tri:
                    ok = False
                    break
                y ^= low
            if ok:
                out.add(T)
    return sorted(out)


def split(S, T):
    n, facets = S
    cut = set()
    y = T
    while y:
        low = y & -y
        cut.add(T ^ low)
        y ^= low
    m = len(facets)
    adj = [[] for _ in range(m)]
    for i in range(m):
        Fi = facets[i]
        for j in range(i + 1, m):
            c = Fi & facets[j]
            if PC(c) >= 3 and c not in cut:
                adj[i].append(j)
                adj[j].append(i)
    comp = [-1] * m
    k = 0
    for s in range(m):
        if comp[s] >= 0:
            continue
        st = [s]
        comp[s] = k
        while st:
            u = st.pop()
            for w in adj[u]:
                if comp[w] < 0:
                    comp[w] = k
                    st.append(w)
        k += 1
    assert k == 2, ("connected sum does not split into two parts", k)
    out = []
    for c in (0, 1):
        out.append(compress([facets[i] for i in range(m) if comp[i] == c] + [T]))
    assert g2(out[0]) + g2(out[1]) == g2(S)
    return out


def reducing_steps(S, first_only=False):
    """All reducing steps (each a list of structures replacing S): splittings of S, of the polar,
    moves with q >= 1.  With first_only: the first in the order of primes_decompose.py
    (splitting, polar splitting, a move with maximal q)."""
    out = []
    for T in conn_sums(S):
        out.append(split(S, T))
        if first_only:
            return out
    D = dual(S)
    for T in conn_sums(D):
        out.append([dual(X) for X in split(D, T)])
        if first_only:
            return out
    dec = [m for m in moves(S) if m[3] >= 1]
    if first_only:
        if dec:
            out.append([max(dec, key=lambda m: m[3])[2]])
        return out
    out.extend([m[2]] for m in dec)
    return out


def has_reducing_step(S):
    if any(m[3] >= 1 for m in moves(S)):
        return True
    return bool(conn_sums(S)) or bool(conn_sums(dual(S)))


# ----------------------------------------------------------------------------- canonical form
def canon(S):
    """Canonical form (n, m, sorted tuple of facet bitmasks in a canonical vertex labelling)."""
    n, facets = S
    m = len(facets)
    N = n + m
    adj = [[] for _ in range(N)]
    for j, F in enumerate(facets):
        v = 0
        G = F
        while G:
            if G & 1:
                adj[v].append(n + j)
                adj[n + j].append(v)
            G >>= 1
            v += 1
    col0 = [(0, len(adj[i])) if i < n else (1, len(adj[i])) for i in range(N)]
    rk = {s: i for i, s in enumerate(sorted(set(col0)))}
    col0 = [rk[s] for s in col0]
    best = [None]
    rng = range(N)

    def refine(col, k):
        while True:
            sig = [(col[i], tuple(sorted([col[j] for j in adj[i]]))) for i in rng]
            ss = sorted(set(sig))
            if len(ss) == k:
                return col, k
            rk = {s: i for i, s in enumerate(ss)}
            col = [rk[s] for s in sig]
            k = len(ss)
            if k == N:
                return col, k

    def search(col, k):
        col, k = refine(col, k)
        if k == N:
            form = sorted([sum([1 << col[v] for v in adj[n + j]]) for j in range(m)])
            if best[0] is None or form < best[0]:
                best[0] = form
            return
        cells = {}
        for i in rng:
            cells.setdefault(col[i], []).append(i)
        c, cell = min(((len(x), c) for c, x in cells.items() if len(x) > 1))[1], None
        cell = cells[c]
        for u in cell:
            col2 = [2 * x for x in col]
            for i in cell:
                if i != u:
                    col2[i] += 1
            # renumber to consecutive colours
            ss = sorted(set(col2))
            rk = {s: i for i, s in enumerate(ss)}
            search([rk[x] for x in col2], len(ss))

    search(col0, len(rk))
    return (n, m, tuple(best[0]))


def from_canon(k):
    return (k[0], k[2])


def facet_lists(S):
    return sorted(sorted(v for v in range(S[0]) if F >> v & 1) for F in S[1])


def from_lists(n, fl):
    return (n, tuple(sum(1 << v for v in F) for F in fl))


# ----------------------------------------------------------------------------- decomposition
class Decomposer:
    """Memoized decomposition.  memo: canonical form -> outcome (sorted tuple of class ids).
    classes: id -> dict(g2, members (canon -> None) or partial).  A class id >= 0 is a fully
    explored flip class without reducible member (prime class); an 'undecided' class has
    complete=False (search stopped at cap)."""

    def __init__(self, cap=10**9, verbose=False):
        self.memo = {}
        self.member = {}      # canon -> class id (prime or partial classes only)
        self.classes = []     # dict(g2, size, complete, members=list of canon)
        self.cap = cap
        self.stats = dict(canon=0, bfs=0, bfs_nodes=0)
        self.verbose = verbose

    def canon(self, S):
        self.stats["canon"] += 1
        return canon(S)

    def outcome(self, S, k=None):
        if is_simplex(S):
            return ()
        if k is None:
            k = self.canon(S)
        r = self.memo.get(k)
        if r is not None:
            return r
        steps = reducing_steps(S, first_only=True)
        if steps:
            r = self._sum(steps[0])
            self.memo[k] = r
            return r
        # flip class search
        self.stats["bfs"] += 1
        seen = {k: None}
        frontier = [S]
        res = None
        capped = False
        while frontier and res is None and not capped:
            nxt = []
            for Y in frontier:
                for mv in moves(Y):
                    Z = mv[2]
                    kz = self.canon(Z)
                    if kz in seen:
                        continue
                    r = self.memo.get(kz)
                    if r is not None:
                        res = r
                        break
                    seen[kz] = None
                    steps = reducing_steps(Z, first_only=True)
                    if steps:
                        res = self._sum(steps[0])
                        break
                    nxt.append(Z)
                if res is not None:
                    break
                if len(seen) > self.cap:
                    capped = True
                    break
            frontier = nxt
        self.stats["bfs_nodes"] += len(seen)
        if res is None:
            cid = len(self.classes)
            self.classes.append(dict(g2=g2(S), size=len(seen), complete=not capped, members=list(seen)))
            for kk in seen:
                self.member[kk] = cid
            res = (cid,)
            if self.verbose:
                print(f"   class {cid}: g2={g2(S)} size={len(seen)} complete={not capped} "
                      f"f0+f3={S[0] + len(S[1])}", flush=True)
        for kk in seen:
            self.memo[kk] = res
        return res

    def _sum(self, parts):
        out = []
        for X in parts:
            out.extend(self.outcome(X))
        return tuple(sorted(out))


PROD33 = None


def product_of_triangles():
    """Delta_2 x Delta_2: vertices (i,j), facets = {i != a} and {j != a}."""
    fl = []
    for a in range(3):
        fl.append([3 * i + j for i in range(3) for j in range(3) if i != a])
        fl.append([3 * i + j for i in range(3) for j in range(3) if j != a])
    return from_lists(9, fl)
