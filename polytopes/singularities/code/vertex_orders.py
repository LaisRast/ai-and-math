"""
Lower bounds for dim R_0(P) from beneath-beyond orders (Theorem 3.2 (3) and the
argument after it).

For an order v_1, ..., v_n of the vertices with v_1..v_5 affinely independent, let k_i be
the number of facets of P_{i-1} = conv(v_1..v_{i-1}) whose hyperplane contains v_i, and
require their normals to be linearly independent. Then
    dim R_0(P) >= 20 + sum_{i > 5} (4 - k_i) = 4n - sum_{i > 5} k_i.
Search: random orders plus greedy improvement; if the vertex orders do not reach
NG + corank, the polar is tried (facet orders).

Usage: python3 vertex_orders.py verify                  (checks the orders stored in
                                                     data/vertex-orders.tsv exactly)
       python3 vertex_orders.py search [tries] [first] [last]   (searches again for the rows
                                                     first..last of that file; default 80 1 126;
                                                     output generated/vertex-orders.tsv)
"""
import itertools
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, Polyhedron, matrix, vector  # noqa: E402
from polytope_lib import analyze  # noqa: E402
import firsching  # noqa: E402

_cache = {}


def facet_eqs(pts):
    key = frozenset(pts)
    if key not in _cache:
        P = Polyhedron(vertices=[list(p) for p in pts], base_ring=QQ)
        if P.dim() < 4:
            _cache[key] = None
        else:
            _cache[key] = [vector(QQ, list(i.vector())) for i in P.inequality_generator()]      # (b, a): b + a.x >= 0
    return _cache[key]


def bound(order):
    """20 + sum (4 - k_i), or None if a step is not allowed."""
    if matrix(QQ, [list(p) + [1] for p in order[:5]]).rank() < 5:
        return None
    total = 20
    for i in range(5, len(order)):
        eqs = facet_eqs(order[:i])
        x = vector(QQ, [1] + list(order[i]))
        on = [e for e in eqs if e * x == 0]
        if on and matrix(QQ, on).rank() < len(on):
            return None
        total += 4 - len(on)
    return total


def best_order(pts, tries=300, seed=0, target=None):
    rng = random.Random(seed)
    pts = [tuple(p) for p in pts]
    best = (None, None)
    for _ in range(tries):
        o = pts[:]
        rng.shuffle(o)
        b = bound(o)
        if b is None:
            continue
        improved = True
        while improved and b != target:      # greedy: transpositions
            improved = False
            for a, c in itertools.combinations(range(len(o)), 2):
                o2 = o[:]
                o2[a], o2[c] = o2[c], o2[a]
                b2 = bound(o2)
                if b2 is not None and b2 > b:
                    o, b, improved = o2, b2, True
        if best[0] is None or b > best[0]:
            best = (b, o)
        if b == target:
            break
    return best


def polar_points(pts):
    """Vertices of the polar of conv(pts) with respect to the barycentre."""
    c = sum(vector(QQ, p) for p in pts) / len(pts)
    P = Polyhedron(vertices=[list(vector(QQ, p) - c) for p in pts], base_ring=QQ)
    return [tuple(v) for v in P.polar().vertices_list()]


def certify(pts, tries=80):
    """Best bound from vertex orders of P and of its polar. Returns (bound, 'primal'|'dual', order, analysis)."""
    pts = [tuple(QQ(x) for x in p) for p in pts]
    a = analyze(Polyhedron(vertices=[list(p) for p in pts], base_ring=QQ))
    target = a["NG"] + a["corank"]
    _cache.clear()
    b, o = best_order(pts, tries, target=target)
    res = (b, "primal", o, a)
    if b != target:
        _cache.clear()
        b2, o2 = best_order(polar_points(pts), tries, target=target)
        if b2 is not None and (b is None or b2 > b):
            res = (b2, "dual", o2, a)
    return res


def search(tries, first, last):
    os.makedirs(os.path.join(HERE, "generated"), exist_ok=True)
    stats = {}
    with open(os.path.join(HERE, "generated", "vertex-orders.tsv"), "w") as fh:
        fh.write("label\tside\tNG\torder\n")
        for label, _, _, _ in firsching.orders()[first - 1:last]:
            pts = [tuple(QQ(x) for x in p) for p in firsching.realization(label)[2]]
            b, side, o, a = certify(pts, tries)
            key = "none" if b is None else ("exact" if b == a["NG"] + a["corank"] else "smaller")
            stats[key] = stats.get(key, 0) + 1
            ref = pts if side == "primal" else sorted(polar_points(pts))
            fh.write(f"{label}\t{side}\t{a['NG']}\t{' '.join(str(ref.index(p)) for p in o)}\n")
            fh.flush()
            print(label, a["f"], "NG", a["NG"], "bound", b, side, stats, flush=True)


def verify():
    """For every row: NG of the file is the one of the type, the corank of J at the realization
    of the list is 1, and the order (of the vertices, or for side 'dual' of the vertices of the
    polar) gives the bound NG + 1."""
    rows = firsching.orders()
    ok = 0
    sides = {}
    for label, side, NG, order in rows:
        pts = [tuple(QQ(x) for x in p) for p in firsching.realization(label)[2]]
        if side == "dual":
            pts = sorted(polar_points(pts))
        assert sorted(order) == list(range(len(pts)))
        a = analyze(Polyhedron(vertices=[list(p) for p in pts], base_ring=QQ))
        _cache.clear()
        b = bound([pts[k] for k in order])
        good = a["NG"] == NG and a["corank"] == 1 and b == NG + 1
        ok += good
        sides[side] = sides.get(side, 0) + 1
        if not good:
            print("FAIL", label, a["f"], a["NG"], NG, a["corank"], b, flush=True)
    print("rows:", len(rows), "sides:", sides, "verified (corank 1, bound = NG + 1):", ok, "failures:", len(rows) - ok)


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "verify"
    if mode == "verify":
        verify()
    elif mode == "search":
        nums = list(map(int, sys.argv[2:]))
        search(*(nums + [80, 1, 126][len(nums):]))
