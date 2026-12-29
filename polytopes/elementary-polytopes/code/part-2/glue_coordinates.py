"""Test of the gluing theorem (Part II) with exact rational coordinates.

  python3 glue_coordinates.py [seed number]      default: 1 600, about 15 seconds

Pieces: the simplex, the hypersimplex and convex hulls of five to eight random points with small integer coordinates;
g_2 is arbitrary.  For random pieces Q1, Q2 with tetrahedral facets T1, T2, a random bijection and a random set M of
triangles the program builds the union of the proof: Q1 in tent form above {t = 0}, Q2 in tent form below, then the
map psi of the proof if |M| <= 3 (with h = 3); if one piece is a simplex, the apex of the proof.  It computes all
facets of the convex hull by brute force and compares:
  - if the vertex condition holds, all points are vertices and the vertex sets of the facets are those of the formal
    gluing, with the labels;
  - if it fails, a point of T is not a vertex of the union (or both pieces are simplices and |M| >= 3; then there is
    nothing to build).
"""
import itertools
import random
import sys
from collections import Counter
from fractions import Fraction as Q
from math import lcm

from polytopes import PC, bits, glue, g2, mask, tetrahedra, vertex_condition

E = [tuple(Q(i == j) for j in range(4)) for i in range(4)]


def det(m):
    if len(m) == 1:
        return m[0][0]
    return sum((-1) ** j * m[0][j] * det([r[:j] + r[j + 1:] for r in m[1:]]) for j in range(len(m)) if m[0][j])


def hull(points):
    """{vertex mask: linear form (a_0, ..., a_4)} for all facets; a_0 + a . x > 0 for the points off the facet"""
    d = lcm(*[Q(c).denominator for p in points for c in p])
    pts = [[d] + [int(c * d) for c in p] for p in points]
    out, done = {}, set()
    for s in itertools.combinations(range(len(pts)), 4):
        if any(set(s) <= f for f in done):
            continue
        m = [pts[i] for i in s]
        a = [(-1) ** j * det([r[:j] + r[j + 1:] for r in m]) for j in range(5)]
        if not any(a):
            continue
        val = [sum(x * y for x, y in zip(a, p)) for p in pts]
        if min(val) < 0 < max(val):
            continue
        if max(val) <= 0:
            a = [-x for x in a]
        zero = [i for i, v in enumerate(val) if v == 0]
        if len(zero) < len(pts):
            out[mask(zero)] = a
            done.add(frozenset(zero))
    return out


def vertices(n, facets):
    """the points that are vertices: no other point lies in all facets through the point"""
    at = [{f for f in facets if f >> v & 1} for v in range(n)]
    return [v for v in range(n) if at[v] and not any(u != v and at[v] <= at[u] for u in range(n))]


def tent(points, forms, T, order):
    """tent form: coordinates (u, t), u = four barycentric coordinates; T is {t = 0} with vertices e_1, ..., e_4"""
    ev = lambda a, x: a[0] + sum(c * y for c, y in zip(a[1:], x))
    wall = [next(a for f, a in forms.items() if f != T and f & T == T ^ 1 << p) for p in order]
    wall = [[c / Q(ev(a, points[p])) for c in a] for a, p in zip(wall, order)]
    out = []
    for x in points:
        v = [ev(a, x) for a in wall]
        s = sum(v)
        assert s > 0
        out.append((tuple(c / s for c in v), ev(forms[T], x) / Q(s)))
    return out


def union(P1, T1, P2, T2, order1, order2, M, h=Q(3)):
    """points of the union: those of P1 with their labels, then those of P2 outside T2; None if not possible"""
    pts1, pts2 = P1[0], P2[0]
    simplex1, simplex2 = len(pts1) == 5, len(pts2) == 5
    centre = None
    if len(M) < 4:
        free = [i for i in range(4) if i not in M]        # triangle i is opposite to the i-th vertex
        centre = tuple(sum(E[i][j] for i in free) / len(free) for j in range(4))
    if simplex1 and simplex2 and len(M) > 2:
        return None
    apex_at_infinity = simplex1 and len(M) == 4
    A = [(centre, Q(1))] * 5 if simplex1 else tent(*P1, T1, order1)
    B = [(centre, Q(1))] * 5 if simplex2 else tent(*P2, T2, order2)
    if simplex1:
        A = [(E[order1.index(v)], Q(0)) if v in order1 else A[v] for v in range(5)]
    B = [(u, -t) for v, (u, t) in enumerate(B) if v not in order2]
    if not simplex1 and not simplex2 and len(M) < 4:
        B = [(tuple((a - t / h * c) / (1 - t / h) for a, c in zip(u, centre)), t / (1 - t / h)) for u, t in B]
    if apex_at_infinity:
        s = 1 + max(-t for _, t in B)
        image = lambda u, t: tuple(a / (s + t) for a in u)
        return [image(*A[v]) if v in order1 else (Q(0),) * 4 for v in range(5)] + [image(*b) for b in B]
    return [u[:3] + (t,) for u, t in A + B]


def pieces(rng, number):
    simplex = [(0, 0, 0, 0)] + [tuple(int(i == j) for j in range(4)) for i in range(4)]
    hyp = [tuple(int(i in e) for i in range(4)) for e in itertools.combinations(range(5), 2)]
    out = []
    for pts in [simplex, hyp]:
        out.append((pts, hull(pts)))
    while len(out) < number:
        pts = list({tuple(rng.randint(-1, 2) for _ in range(4)) for _ in range(rng.randint(6, 8))})
        F = hull(pts)
        if len(F) < 5 or len(vertices(len(pts), F)) < len(pts) or not any(PC(f) == 4 for f in F):
            continue
        out.append((pts, F))
    return out


def main(seed=1, number=600):
    rng = random.Random(seed)
    pool = pieces(rng, 60)
    comb = [(len(p), tuple(sorted(F))) for p, F in pool]
    print("pieces by g_2:", sorted(Counter(map(g2, comb)).items()))
    count = Counter()
    for _ in range(number):
        i, j = (0 if rng.random() < 0.25 else 1 if rng.random() < 0.1 else rng.randrange(60) for _ in range(2))
        if j == 0 and i:
            i, j = j, i
        T1, T2 = rng.choice(tetrahedra(comb[i])), rng.choice(tetrahedra(comb[j]))
        o1, o2 = bits(T1), bits(T2)
        rng.shuffle(o2)
        M = {k for k in range(4) if rng.random() < 0.6}
        data = comb[i], T1, comb[j], T2, dict(zip(o1, o2)), {T1 ^ 1 << o1[k] for k in M}
        pts = union(pool[i], T1, pool[j], T2, o1, o2, M)
        good = vertex_condition(*data)
        if pts is None:
            assert not good
            count["not possible, two simplices"] += 1
            continue
        F = hull(pts)
        lost = set(range(len(pts))) - set(vertices(len(pts), F))
        if good:
            assert not lost and tuple(sorted(F)) == glue(*data)[1]
            count["vertex condition holds, |M| = %d, %d simplices" % (len(M), (i == 0) + (j == 0))] += 1
        else:
            assert lost and lost <= set(o1)
            count["vertex condition fails, a vertex of T is lost"] += 1
    for k in sorted(count):
        print(k, count[k])
    print("gluings with the vertex condition that agree with the formal gluing:",
          sum(v for k, v in count.items() if "holds" in k))


if __name__ == "__main__":
    main(*map(int, sys.argv[1:]))
