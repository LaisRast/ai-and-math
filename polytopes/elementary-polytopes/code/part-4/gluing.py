"""The construction in the proof of the gluing theorem, in exact rational arithmetic.

usage: python3 gluing.py d seconds [seed]          (d = 3, 4, 5, 6)

Two random d-polytopes with rational coordinates, simplex facets, a bijection and a set M of ridges are
chosen. The points of P are computed as in the four cases of the proof, the convex hull is computed by
brute force, and its facets are compared, with the names of the vertices, with the gluing.
If the vertex condition fails, the hull must not be the gluing.
"""
import random
import sys
import time
from collections import Counter
from fractions import Fraction as Q
from polytope import bits, glue, hull, simplex_facets

d, seconds = int(sys.argv[1]), float(sys.argv[2])
rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)


def random_realization():
    while True:
        n = d + 1 if rnd.random() < 0.25 else rnd.randint(d + 2, d + 4)
        pts = sorted({tuple(rnd.randint(0, rnd.choice((1, 2, 3))) for _ in range(d)) for _ in range(n)})
        h = hull(pts) if len(pts) > d else None
        if h and simplex_facets(h[0]):
            return h[0], h[1], pts


def tent(p, forms, pts, t, order):
    """tent form over the facet t; order: the vertices of t, order[i] is mapped to the i-th unit vector.
    Returns for every vertex the pair (xi, height)."""
    hom = [list(x) + [1] for x in pts]
    side = []
    for v in order:                             # the facet other than t at the ridge t - v
        r = t & ~(1 << v)
        f = next(g for g in p.facets if g != t and g & r == r)
        side.append(forms[f])

    def value(h, x):
        return sum(a * b for a, b in zip(h, x))
    out = []
    for x in hom:
        z = [Q(value(h, x)) for h in side]
        ell = sum(z)
        assert ell > 0
        out.append(([a / ell for a in z], Q(value(forms[t], x)) / ell))
    for i, v in enumerate(order):
        assert out[v] == ([Q(int(i == j)) for j in range(d)], 0)
    return out


def psi(point, x0):
    xi, t = point                               # t <= 0
    return [(a - t * b) / (1 - t) for a, b in zip(xi, x0)], t / (1 - t)


def construct(a, t1, ord1, b, t2, ord2, m):
    """a, b: (polytope, forms, points); m: the set of the i for which the ridge without the i-th vertex is
    in M. Returns (positions of the vertices of a, positions of the vertices of b) in the space A."""
    unit = [([Q(int(i == j)) for j in range(d)], Q(0)) for i in range(d)]
    x0 = [Q(0)] * d
    if len(m) < d:
        free = [i for i in range(d) if i not in m]
        x0 = [Q(1, len(free)) if i in free else Q(0) for i in range(d)]
    s1, s2 = a[0].is_simplex(), b[0].is_simplex()

    def simplex_side(p, order, sign):
        pos = [None] * (d + 1)
        for i, v in enumerate(order):
            pos[v] = unit[i]
        pos[next(v for v in range(d + 1) if v not in order)] = (x0, Q(sign))
        return pos

    def below(q):
        return [(xi, -t) for xi, t in tent(q[0], q[1], q[2], t2, ord2)]

    def above(q):
        return tent(q[0], q[1], q[2], t1, ord1)
    if not s1 and not s2:                                               # case 1
        low = below(b)
        return above(a), low if len(m) == d else [psi(x, x0) for x in low]
    if len(m) < d:                                                      # cases 2 and 4
        return (simplex_side(a[0], ord1, 1) if s1 else above(a),
                simplex_side(b[0], ord2, -1) if s2 else below(b))
    if s1 and s2:
        return None                                                     # the vertex condition fails
    assert s1                                                           # case 3
    low = below(b)
    t0 = 1 - min(t for _, t in low)

    def phi(point):
        xi, t = point
        return [x / (t + t0) for x in xi], t / (t + t0)
    low = [phi(x) for x in low]
    pos = [None] * (d + 1)
    for i, v in enumerate(ord1):
        pos[v] = low[ord2[i]]
    pos[next(v for v in range(d + 1) if v not in ord1)] = ([Q(0)] * d, Q(1))
    return pos, low


count, end = Counter(), time.time() + seconds
while time.time() < end:
    a, b = random_realization(), random_realization()
    if b[0].is_simplex() and not a[0].is_simplex():
        a, b = b, a
    t1, t2 = rnd.choice(simplex_facets(a[0])), rnd.choice(simplex_facets(b[0]))
    ord1, ord2 = bits(t1), bits(t2)
    rnd.shuffle(ord2)
    m = set(rnd.sample(range(d), rnd.choice(range(d + 1))))
    want, ok, name = glue(a[0], t1, b[0], t2, dict(zip(ord1, ord2)), {t1 & ~(1 << ord1[i]) for i in m})
    pos = construct(a, t1, ord1, b, t2, ord2, m)
    got = None
    if pos:
        points = [None] * want.n
        for v, x in enumerate(pos[0]):
            points[v] = x
        for v, x in enumerate(pos[1]):
            assert points[name[v]] in (None, x)
            points[name[v]] = x
        got = hull([tuple(xi[:-1]) + (t,) for xi, t in points])         # omit one coordinate
    simplices = a[0].is_simplex() + b[0].is_simplex()
    if ok:
        assert got and set(got[0].facets) == set(want.facets)
        count["m = %d, %d simplices" % (len(m), simplices)] += 1
    else:
        assert not got or set(got[0].facets) != set(want.facets)
        count["the vertex condition fails"] += 1
print("d =", d, " in all cases the hull is the gluing if and only if the vertex condition holds")
for k in sorted(count):
    print("  %5d  %s" % (count[k], k))
