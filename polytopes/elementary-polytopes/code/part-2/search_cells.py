"""Exhaustive searches for elementary 4-polytopes without simple vertex and without tetrahedral facet, second
program.  Statement: Part II, the computations on the cases (f_0, f_3) = (10, 10), (11, 11), (12, 12), (12, 13).

  python3 search_cells.py control           positive controls, see below
  python3 search_cells.py 10                (10, 10), four variants
  python3 search_cells.py 11 [rule sb]      (11, 11), one facet with six vertices; default: rule 0, sb 1
  python3 search_cells.py 12a [i k]         (12, 12), one facet with seven vertices
  python3 search_cells.py 12b [i k]         (12, 12), two facets with six vertices; k a multiple of 7
  python3 search_cells.py 13 [i k]          (12, 13), all facets with five vertices
With i and k only the i-th of k parts is searched; the numbers of nodes of the k parts are to be added.

Method: all labelled 3-polytopes with the allowed numbers of vertices ("cells") on subsets of {0, ..., n-1} are
listed.  search_cells.c looks for sets of f_3 cells such that the vertex sets of two cells meet in a proper face
of both, the same face; every 2-face of a cell lies in exactly two cells; and the numbers of cells at the vertices
lie in given bounds.  The boundary complex of a polytope is such a set.  Neither polytopality nor g_2 = 0 is used,
except through the numbers of vertices and facets.  The first cell is fixed.  Needs a C compiler (cc).

Controls: (1) all closed complexes with at most n vertices and n facets with bounded sizes of facets and vertex
figures and with g_2 = 0 are compared with the list of census.py; (2) f_0 = f_3 = 10 with bipyramids only and at
most six facets at a vertex: the polar of the hypersimplex; (3) (10, 12) with square pyramids only and at most six facets at a vertex: the bipyramid
over the cube; (4) complexes with exactly two facets with six vertices, by the program for case 12b.
"""
import itertools
import os
import subprocess
import sys
import tempfile
from functools import lru_cache

from polytopes import HYP, PC, bits, canon, census, cycle, graph3, make, polar, three_polytopes

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = tempfile.TemporaryDirectory()
EXE = os.path.join(WORK.name, "search_cells")


def normal(c):
    """normal form of a cyclic sequence, up to rotation and reflection"""
    i = c.index(min(c))
    c = tuple(c[i:]) + tuple(c[:i])
    return c if c[1] < c[-1] else (c[0],) + c[:0:-1]


@lru_cache(None)
def types(k):
    """the 3-polytopes with k vertices as sets of cyclic sequences"""
    out = []
    for K in three_polytopes(k)[k]:
        adj = graph3(K)
        out.append(frozenset(normal(cycle(adj, f)) for f in K[1]))
    return sorted(out, key=lambda fs: sorted((len(f), f) for f in fs))


def move(fs, image):
    return frozenset(normal([image[v] for v in f]) for f in fs)


@lru_cache(None)
def labelled(k, j):
    """all labelled copies on {0, ..., k-1} of the j-th type"""
    fs = types(k)[j]
    return sorted({move(fs, p) for p in itertools.permutations(range(k))}, key=sorted)


def faces(fs):
    """{vertex mask of a proper non-empty face: key}; the key of a 2-face is its cyclic sequence"""
    out = {}
    for f in fs:
        for i, v in enumerate(f):
            out[1 << v] = 1 << v
            e = 1 << v | 1 << f[i - 1]
            out[e] = e
        out[sum(1 << v for v in f)] = f
    return out


def write(path, n, cells):
    key = {}
    lines = []
    for fs in cells:
        d = sorted((m, key.setdefault(x, len(key))) for m, x in faces(fs).items())
        two = [key[f] for f in fs]
        used = 0
        for m, _ in d:
            used |= m
        lines.append(" ".join(map(str, [used, PC(used), len(two), len(d)] + two + [x for p in d for x in p])))
    with open(path, "w") as out:
        out.write("%d %d %d\n%s\n" % (n, len(cells), len(key), "\n".join(lines)))


def cells_of(n, allowed, first):
    """first, and all labelled copies of the allowed types on subsets of {0, ..., n-1}"""
    out = [first]
    for k, j in allowed:
        for sub in itertools.combinations(range(n), k):
            for fs in labelled(k, j):
                g = move(fs, sub)
                if g != first:
                    out.append(g)
    return out


def search(n, f3, cells, dmin, dmax, rule=0, sb=1, split=0, part=(0, 1), k2=0):
    if not os.path.exists(EXE):
        subprocess.run(["cc", "-O2", "-o", EXE, os.path.join(HERE, "search_cells.c")], check=True)
    path = os.path.join(WORK.name, "cells.txt")
    write(path, n, cells)
    i, k = part
    args = [f3, dmin, dmax, rule, sb, split, k, i, k2]
    out = subprocess.run([EXE, path] + list(map(str, args)), capture_output=True, text=True, check=True).stdout
    lines = [x.split() for x in out.splitlines()]
    assert lines[-1][0] == "DONE"
    return [tuple(map(int, x[1:])) for x in lines[:-1]], int(lines[-1][1])


def all_complexes(n, f3, allowed, dmin, dmax, **kw):
    """search with every allowed type as first cell; the types that were first before are left out"""
    found, nodes = [], 0
    for a, (k, j) in enumerate(allowed):
        sols, no = search(n, f3, cells_of(n, allowed[a:], types(k)[j]), dmin, dmax, **kw)
        found += sols
        nodes += no
    return found, nodes


FIVE = sorted([(5, 0), (5, 1)], key=lambda t: -max(map(len, types(5)[t[1]])))     # square pyramid, bipyramid


def second_cells(n, j):
    """the second cells with six vertices, of type >= j, that meet the first one, of type j, in a common proper
    face, up to the automorphisms of the first cell and the permutations of the new vertices 6, 7, ..."""
    first = types(6)[j]
    faces0 = faces(first)
    auts = [p for p in itertools.permutations(range(6)) if move(first, p) == first]
    seen, out = set(), []
    for i in range(j, len(types(6))):
        for m in range(1, min(6, n - 6) + 1):
            new = list(range(6, 6 + m))
            for old in itertools.combinations(range(6), 6 - m):
                I = sum(1 << v for v in old)
                if I and I not in faces0:
                    continue
                for fs in labelled(6, i):
                    g = move(fs, list(old) + new)
                    if g in seen or I and faces(g).get(I) != faces0[I]:
                        continue
                    for p in auts:
                        for q in itertools.permutations(new):
                            seen.add(move(g, list(p) + list(q)))
                    out.append(g)
    return out


def two_big(n, f3, small, dmin, dmax, part=(0, 1)):
    """with k > 1 parts, k a multiple of 7, part i treats one of the seven types of the first cell"""
    found, nodes, roots = [], 0, 0
    first = range(7)
    if part[1] > 1:
        assert part[1] % 7 == 0
        first, part = [part[0] % 7], (part[0] // 7, part[1] // 7)
    for j in first:
        sec = second_cells(n, j)
        if not sec:
            continue
        roots += len(sec)
        cells = [types(6)[j]] + sec + cells_of(n, small, None)[1:]
        sols, no = search(n, f3, cells, dmin, dmax, part=part, k2=len(sec))
        found += sols
        nodes += no
    return found, nodes, roots


def as_types(sols):
    return {canon(make(s)) for s in sols}


def elementary(sols):
    return [s for s in sols if sum(map(PC, s)) == 3 * (len(bits(sum_masks(s))) + len(s)) - 10]


def sum_masks(s):
    u = 0
    for f in s:
        u |= f
    return u


def control():
    known = [P for P in census().values()]
    for n, size, dmax in ((7, 6, 6), (8, 5, 7), (9, 5, 6)):
        want = {canon(P) for P in known if P[0] <= n and len(P[1]) <= n and max(map(PC, P[1])) <= size
                and max(PC(f) for f in polar(P)[1]) <= dmax}
        allowed = [(k, j) for k in range(size, 3, -1) for j in range(len(types(k)))]
        got, nodes = set(), 0
        for a in range(5, n + 1):
            for b in range(5, n + 1):
                sols, no = all_complexes(a, b, allowed, 4, dmax)
                got |= as_types(elementary(sols))
                nodes += no
        print("f_0, f_3 <= %d, facets with <= %d vertices, vertices in <= %d facets: %d types, %d in the census, equal: %s, %d nodes"
              % (n, size, dmax, len(got), len(want), got == want, nodes), flush=True)
        assert got == want
    want = {canon(P) for P in known if P[0] <= 8 and len(P[1]) <= 8 and sorted(map(PC, P[1]))[-2:] == [6, 6]
            and sorted(map(PC, P[1]))[-3] <= 5 and max(PC(f) for f in polar(P)[1]) <= 6}
    got = set()
    for a in range(7, 9):
        for b in range(5, 9):
            got |= as_types(elementary(two_big(a, b, FIVE + [(4, 0)], 4, 6)[0]))
    print("exactly two facets with six vertices, f_0, f_3 <= 8: %d types, %d in the census, equal: %s"
          % (len(got), len(want), got == want), flush=True)
    assert got == want
    sols, _ = all_complexes(10, 10, FIVE[1:], 4, 6)
    assert as_types(sols) == {canon(polar(HYP))}
    print("(10, 10), bipyramids only: the polar of the hypersimplex")
    sols, _ = all_complexes(10, 12, FIVE[:1], 4, 6)
    cube = polar(make([[a, 2 + b, 4 + c] for a in (0, 1) for b in (0, 1) for c in (0, 1)]))
    bipyramid = make([list(bits(f)) + [x] for f in cube[1] for x in (8, 9)])
    assert as_types(sols) == {canon(bipyramid)}
    print("(10, 12), square pyramids only, at most six facets at a vertex: the bipyramid over the cube")


def main(a):
    if a[0] == "control":
        return control()
    x = [int(s) for s in a[1:]]
    if a[0] == "10":
        for rule, sb in ((0, 1), (1, 1), (0, 0), (1, 0)):
            sols, nodes = all_complexes(10, 10, FIVE, 5, 5, rule=rule, sb=sb)
            print("(10, 10), rule %d, sb %d: %d nodes, %d closed complexes" % (rule, sb, nodes, len(sols)), flush=True)
    elif a[0] in ("11", "12a"):
        n, k = (11, 6) if a[0] == "11" else (12, 7)
        opt = dict(rule=x[0], sb=x[1]) if n == 11 and x else {}
        part = tuple(x) if n == 12 and x else (0, 1)
        nodes, no = 0, 0
        for first in types(k)[part[0]::part[1]]:
            sols, m = search(n, n, cells_of(n, FIVE, first), 5, n - 5, **opt)
            nodes, no = nodes + m, no + len(sols)
        print("(%d, %d), one facet with %d vertices %s: %d nodes, %d closed complexes" % (n, n, k, opt or part, nodes, no))
    elif a[0] == "12b":
        sols, nodes, roots = two_big(12, 12, FIVE, 5, 7, part=tuple(x) or (0, 1))
        print("(12, 12), two facets with six vertices, %d pairs: %d nodes, %d closed complexes" % (roots, nodes, len(sols)))
    elif a[0] == "13":
        sols, nodes = all_complexes(12, 13, FIVE, 5, 10, split=4, part=tuple(x) or (0, 1))
        print("(12, 13): %d nodes, %d closed complexes" % (nodes, len(sols)))
    else:
        print(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:] or ["help"])
