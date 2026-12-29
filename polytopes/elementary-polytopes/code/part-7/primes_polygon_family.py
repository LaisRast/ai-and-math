"""
primes_polygon_family.py -- p7-prop-polygon and p7-tab-eleven: S_k = (k-gon) (+) triangle is taken to
S_{k-1} by a sequence of 11 removal moves that does not depend on k >= 7.

S_k has the vertices p_i (i mod k) and t0, t1, t2 and the 3k facets {p_i, p_{i+1}, t_a, t_b}.
Labels are kept through the moves (the vertex created in step s is called w<s>); the indices of
the p_i are written in the symmetric range, so that the same list of moves makes sense for all k.

  python3 primes_polygon_family.py check     replays the fixed sequence SEQ (p7-tab-eleven) for
                k = 7..16 and compares the result with S_{k-1} (canonical forms); then, for
                k = 12, the checks used in the proof for all k >= 7: which facets of S_k are read
                or changed, and an isomorphism to S_{k-1} that fixes the vertices of the other
                facets
  python3 primes_polygon_family.py find K    breadth-first search (up to isomorphism) for a
                shortest sequence from S_K to S_{K-1}; prints the moves with labels

The moves are implemented here directly on labelled facet lists (not through removal_moves.py).
In `find` every set of moves is compared with removal_moves.moves up to isomorphism; in `check`
the final structure is compared (canonical forms).

Expected output of `check`: ten lines `k = ..: result isomorphic to S_..: True; touched facets
15, over the polygon edges [...]` (five edges), the eleven steps for k = 12 with q = 0, 0, 0, 0,
1, 0, 1, 0, 0, 1, 1, `window of polygon edges: [(-4, -3), (-3, -2), (-2, -1), (-1, 0), (0, 1)]`,
`isomorphism fixing the vertices of the untouched facets: {'w1': 'q1', 'w6': 'q0', 'w9': 'q2'}`,
`all checks passed`.
Expected output of `find 7`: the eleven moves of SEQ.
Runtime: `check` about 1 second; `find 7` 66 seconds (the search ends at depth 10, 5042 types).
No data needed.
"""
import itertools
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from removal_moves import canon, moves as ref_moves  # noqa: E402


def sym(i, k):
    i %= k
    return i if i <= k // 2 else i - k


def S(k):
    t = ["t0", "t1", "t2"]
    return frozenset(frozenset({f"p{sym(i, k)}", f"p{sym(i + 1, k)}", a, b})
                     for i in range(k) for a, b in itertools.combinations(t, 2))


def ints(fs):
    vs = sorted({v for F in fs for v in F})
    m = {v: i for i, v in enumerate(vs)}
    return tuple(range(len(vs))), tuple(frozenset(m[v] for v in F) for F in sorted(fs, key=sorted))


def can(fs):
    return canon(ints(fs))


def deg(fs):
    return Counter(v for F in fs for v in F)


def move_I(fs, v):
    """Remove the simple vertex v.  Returns (new facets, q, touched facets)."""
    at = [F for F in fs if v in F]
    assert len(at) == 4, "not simple"
    nb = set()
    for tr in itertools.combinations(at, 3):
        e = frozenset.intersection(*tr)
        assert len(e) == 2
        nb |= e - {v}
    assert len(nb) == 4
    new = set(F for F in fs if v not in F)
    q = 0
    for F in at:
        if len(F) >= 5:
            new.add(F - {v})
        else:
            q += 1
    new.add(frozenset(nb))
    return frozenset(new), q, set(at)


def move_II(fs, F, w):
    """Remove the tetrahedral facet F; the new vertex is called w."""
    assert F in fs and len(F) == 4
    adj = [G for G in fs if G != F and len(G & F) >= 3]
    assert len(adj) == 4 and all(len(G & F) == 3 for G in adj)
    d = deg(fs)
    gone = {x for x in F if d[x] == 4}
    new = set(G for G in fs if G != F and G not in adj)
    for G in adj:
        new.add(frozenset((G - gone) | {w}))
    assert all(x not in G for G in new for x in gone)
    return frozenset(new), len(gone), set(adj) | {F}


def all_moves(fs, step):
    d = deg(fs)
    for v in sorted(d):
        if d[v] == 4:
            n, q, _ = move_I(fs, v)
            yield ("I", v, q), n
    for F in sorted(fs, key=sorted):
        if len(F) == 4:
            n, q, _ = move_II(fs, F, f"w{step}")
            yield ("II", tuple(sorted(F)), q), n


def find(k):
    start, goal = S(k), can(S(k - 1))
    # cross-check of the move implementation on the start structure
    par = {can(start): None}
    store = {can(start): start}
    fr = [can(start)]
    d = 0
    while fr:
        d += 1
        nx = []
        for c in fr:
            X = store[c]
            mine = sorted(can(n) for _, n in all_moves(X, d))
            ref = sorted(canon(m[2]) for m in ref_moves(ints(X)))
            assert mine == ref, "move implementations disagree"
            for lab, Y in all_moves(X, d):
                cy = can(Y)
                if cy in par:
                    continue
                par[cy] = (c, lab)
                store[cy] = Y
                nx.append(cy)
                if cy == goal:
                    path = []
                    while par[cy] is not None:
                        path.append(par[cy][1])
                        cy = par[cy][0]
                    for lab in reversed(path):
                        print(lab)
                    return
        fr = nx
        print("depth", d, "states", len(par), flush=True)


# the sequence found by `find 7` (labels in the symmetric range)
SEQ = [
    ("II", ("p-1", "p-2", "t0", "t1"), 0),
    ("II", ("p-1", "p0", "t0", "t2"), 0),
    ("I", "p-1", 0),
    ("II", ("p-2", "p-3", "t0", "t2"), 0),
    ("I", "p-2", 1),
    ("II", ("p-3", "t1", "t2", "w4"), 0),
    ("I", "p-3", 1),
    ("I", "w4", 0),
    ("II", ("p0", "t1", "t2", "w2"), 0),
    ("I", "p0", 1),
    ("I", "w2", 1),
]


def replay(k, verbose=False):
    fs = S(k)
    touched = set()
    orig = set(fs)
    for step, (kind, x, q) in enumerate(SEQ, 1):
        if kind == "I":
            fs, qq, t = move_I(fs, x)
        else:
            fs, qq, t = move_II(fs, frozenset(x), f"w{step}")
        assert qq == q, (step, qq, q)
        touched |= t & orig
        if verbose:
            print(f"  step {step:2d}: move {kind:2s} at {x}, q = {q}; now f0 = {len(deg(fs))}, f3 = {len(fs)}")
    return fs, touched


def check():
    for k in range(7, 17):
        fs, touched = replay(k)
        ok = can(fs) == can(S(k - 1))
        edges = sorted({tuple(sorted(int(v[1:]) for v in F if v[0] == "p")) for F in touched})
        print(f"k = {k:2d}: result isomorphic to S_{k - 1}: {ok}; touched facets {len(touched)}, over the polygon edges {edges}")
        assert ok
    k = 12
    print(f"\nlocality, k = {k}")
    fs, touched = replay(k, verbose=True)
    R = S(k) - touched
    assert R <= fs
    L = fs - R
    vR = {v for F in R for v in F}
    vL = {v for F in L for v in F}
    print("vertices of the changed part:", sorted(vL))
    print("of these in untouched facets:", sorted(vL & vR))
    # target: S_{k-1} with the labels of R kept.  The untouched facets are those over the polygon
    # edges outside the window; contract the window by one edge.
    pe = sorted({tuple(sorted(int(v[1:]) for v in F if v[0] == "p")) for F in touched})
    lo, hi = min(a for a, b in pe), max(b for a, b in pe)
    assert pe == [(i, i + 1) for i in range(lo, hi)], pe
    print("window of polygon edges:", pe)
    inner_new = [f"q{i}" for i in range(hi - lo - 2)]          # one inner vertex fewer
    chain = [f"p{lo}"] + inner_new + [f"p{hi}"]
    t = ["t0", "t1", "t2"]
    target = frozenset(frozenset({chain[i], chain[i + 1], a, b})
                       for i in range(len(chain) - 1) for a, b in itertools.combinations(t, 2))
    free = sorted(vL - vR)
    assert len(free) == len(inner_new), (free, inner_new)
    for perm in itertools.permutations(inner_new):
        m = dict(zip(free, perm))
        if frozenset(frozenset(m.get(v, v) for v in F) for F in L) == target:
            print("isomorphism fixing the vertices of the untouched facets:", m)
            break
    else:
        raise SystemExit("no isomorphism of the required form")
    d = deg(S(k))
    print("degrees in the untouched part R: boundary vertices",
          {v: sum(v in F for F in R) for v in sorted(vL & vR)})
    print("all checks passed")


if __name__ == "__main__":
    if sys.argv[1] == "find":
        find(int(sys.argv[2]))
    else:
        check()
