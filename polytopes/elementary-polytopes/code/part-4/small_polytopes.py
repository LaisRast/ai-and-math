"""All triangulations of the 2-faces of all elementary 4-polytopes with at most nine vertices.

usage: python3 small_polytopes.py DIRECTORY [part parts]

DIRECTORY contains the lists all4polytopes{5..9}vertices.txt of Firsching [Fir20]; they are third-party data
and are not included. code/part-1/fetch_data.sh downloads them. A line is
    (f0, f1, f2, f3) f03 [[x1, ..., x4], ...]
with rational coordinates. The elementary polytopes are those with f03 - 3 (f0 + f3) + 10 = 0. Their faces are
computed from the coordinates with integer arithmetic. For every triangulation of the 2-faces without new
vertices a 5-colouring of the graph of the bars is searched for.
With "part parts" only every parts-th polytope is treated, beginning with number part (0, 1, ...).
"""
import os
import re
import sys
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from polytope import Polytope, bits, mask_of

LINE = re.compile(r"^\((\d+), (\d+), (\d+), (\d+)\) (\d+) \[\[(.*)\]\]\s*$")
NUMBER = re.compile(r"-?\d+(?:/\d+)?")


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def facets(points):
    """points: homogeneous integer vectors with positive last coordinate"""
    out, n = [], len(points)
    for s in combinations(range(n), 4):
        if any(mask_of(s) & f == mask_of(s) for f in out):
            continue
        r = [points[i] for i in s]
        h = []
        for j in range(5):                      # the 4 x 4 minors
            keep = [k for k in range(5) if k != j]
            m = [[x[k] for k in keep] for x in r]
            h.append((-1) ** j * sum((-1) ** k * m[0][k] * det3(*[[x[c] for c in range(4) if c != k] for x in m[1:]])
                                     for k in range(4)))
        if not any(h):
            continue
        val = [sum(a * b for a, b in zip(h, x)) for x in points]
        if not min(val) < 0 < max(val):
            out.append(mask_of(i for i in range(n) if val[i] == 0))
    return out


def triangulations(cycle):
    """all triangulations of a polygon, as lists of diagonals"""
    if len(cycle) < 4:
        return [[]]
    out, a, b = [], cycle[0], cycle[-1]
    for k in range(1, len(cycle) - 1):
        own = [(a, cycle[k])] * (k > 1) + [(cycle[k], b)] * (k < len(cycle) - 2)
        out += [own + x + y for x in triangulations(cycle[:k + 1]) for y in triangulations(cycle[k:])]
    return out


def cyclic(x, adj):
    c = [bits(x)[0]]
    c.append(bits(adj[c[0]] & x)[0])
    while len(c) < bin(x).count("1"):
        c.append(next(v for v in bits(adj[c[-1]] & x) if v != c[-2]))
    return c


def colourable(adj, k):
    n, order = len(adj), []
    left = set(range(n))
    while left:
        v = max(left, key=lambda u: (sum(adj[u] >> w & 1 for w in order), bin(adj[u]).count("1")))
        order.append(v)
        left.discard(v)

    def rec(i, classes):
        if i == n:
            return True
        v = order[i]
        for j, c in enumerate(classes):
            if not adj[v] & c and rec(i + 1, classes[:j] + [c | 1 << v] + classes[j + 1:]):
                return True
        return len(classes) < k and rec(i + 1, classes + [1 << v])
    return rec(0, [])


def main():
    where = sys.argv[1]
    part, parts = map(int, sys.argv[2:4]) if len(sys.argv) > 3 else (0, 1)
    number = treated = total = 0
    for n in range(5, 10):
        with open(os.path.join(where, "all4polytopes%dvertices.txt" % n)) as f:
            for line in f:
                m = LINE.match(re.sub(r"QQ\((\d+)\)", r"\1", line))
                f0, f1, f2, f3, f03 = map(int, m.groups()[:5])
                if f03 - 3 * (f0 + f3) + 10:
                    continue
                number += 1
                if (number - 1) % parts != part:
                    continue
                pts = []
                for x in m.group(6).split("], ["):
                    q = [Fraction(z) for z in NUMBER.findall(x)]
                    e = lcm(*[z.denominator for z in q])
                    pts.append([int(z * e) for z in q] + [e])
                p = Polytope(4, len(pts), facets(pts))
                assert p.f_vector() == [f0, f1, f2, f3] and p.g2() == 0
                adj = p.graph()[0]
                polygons = [cyclic(x, adj) for x in p.faces(2) if bin(x).count("1") > 3]
                treated += 1
                for choice in product(*[triangulations(c) for c in polygons]):
                    a = list(adj)
                    for v, w in (e for t in choice for e in t):
                        a[v] |= 1 << w
                        a[w] |= 1 << v
                    total += 1
                    assert colourable(a, 5), (line, choice)
    print("elementary types: %d, treated: %d, triangulations: %d, all graphs 5-colourable"
          % (number, treated, total))


main()
