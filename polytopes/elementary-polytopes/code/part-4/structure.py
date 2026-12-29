"""Tests of the statements on sections, cuts, the classification, facets and face numbers.

usage: python3 structure.py d seconds [seed]          (d = 4, 5, 6)

The polytopes are random elementary d-polytopes and their building blocks and polars (random_elementary.py),
which go through all tests, and hulls of random integer points, which go through the tests that do not
assume "elementary" (and through all tests if they are elementary). An assertion fails if a statement
is wrong for P. At the end the number of tests is printed.
"""
import random
import sys
import time
from collections import Counter
from itertools import combinations
from math import comb
from polytope import Types, bits, block_name, glue, hypersimplex, isomorphism, mask_of
from random_elementary import generate, random_hull, start

d, seconds = int(sys.argv[1]), float(sys.argv[2])
rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
count, blocks = Counter(), Counter()


def pairwise(masks, s):
    return all(s & ~(1 << v) & ~masks[v] == 0 for v in bits(s))


def any_polytope(p):
    """statements for all polytopes"""
    adj, rel = p.graph()
    secs = p.sections()
    sep = [s for s in map(mask_of, combinations(range(p.n), p.d)) if len(p.components(s)) > 1]
    assert sorted(sep) == sorted(secs)                                  # sections = separating sets
    count["sections = separating d-sets: polytopes"] += 1
    for s in secs:
        assert pairwise(rel, s)
        m = set(p.ridges_cut(s))
        (q1, n1), (q2, n2) = p.cut(s)
        q1.check(), q2.check()
        assert q1.g2() + q2.g2() == p.g2()                              # additivity
        cutf = [f for f in p.facets if all(f & ~s & mask_of(n) for n in (n1, n2))]
        assert len(cutf) == len(m) and {f & s for f in cutf} == m       # the cut facets
        t1, t2 = mask_of(n1.index(v) for v in bits(s)), mask_of(n2.index(v) for v in bits(s))
        beta = {n1.index(v): n2.index(v) for v in bits(s)}
        r, ok, _ = glue(q1, t1, q2, t2, beta, {mask_of(n1.index(v) for v in bits(t)) for t in m})
        assert ok and r.invariant() == p.invariant()                    # the gluing is the inverse
        for q, names in ((q1, n1), (q2, n2)):                           # sections of the pieces
            old = {mask_of(names[v] for v in bits(t)): t for t in q.sections()}
            assert set(old) == {t for t in secs if t != s and t & ~mask_of(names) == 0}
            for t, new in old.items():
                mt = {mask_of(names[v] for v in bits(x)) for x in q.ridges_cut(new)}
                assert mt == set(p.ridges_cut(t)) - m and len(set(p.ridges_cut(t)) & m) <= 1
        count["cuts"] += 1
        for t in secs:                                                  # crossing sections
            for a in (mask_of(n1) & ~s & t,):
                for b in (mask_of(n2) & ~s & t,):
                    for x in bits(a):
                        for y in bits(b):
                            face = p.closure(1 << x | 1 << y)
                            assert p.dims()[face] == 2 and p.degree(face) == p.d - 2
                            assert bin(face & s).count("1") == 2 and face & t == 1 << x | 1 << y
                            assert len(m) >= p.d - 2 and p.m(t) >= p.d - 2
                            assert all(any(t & ~(1 << c) == z for z in p.ridges_cut(t))
                                       for c in bits(t) if c not in (x, y))
                            count["pairs of vertices separated by a crossing section"] += 1


def final_pieces(p):
    s = p.sections()
    if not s:
        return [p]
    return [r for q, _ in p.cut(rnd.choice(s)) for r in final_pieces(q)]


def elementary(p):
    assert p.g2() == 0
    adj, rel = p.graph()
    secs = set(p.sections())
    cliques = []                                                        # pairwise related, in no facet

    def extend(s, cand, size):
        if size == p.d:
            if not p.degree(s):
                cliques.append(s)
            return
        for v in bits(cand):
            extend(s | 1 << v, cand & rel[v] & ~((2 << v) - 1), size + 1)
    extend(0, p.all, 0)
    assert set(cliques) == secs
    count["sections = cliques of related vertices: polytopes"] += 1
    for q in final_pieces(p):
        name = block_name(q)
        assert name, q.facets                                           # the classification
        blocks[name] += 1
    if not secs:
        count["polytopes without section"] += 1
    if not any(bin(f).count("1") == d for f in p.facets) and all(
            any(bin(c).count("1") == 1 for c in p.components(s)) for s in secs):
        b = p                                                           # the exceptional polytopes
        while b.d > 3 and b.apexes():
            b = b.face(b.all & ~(1 << b.apexes()[0]), b.d - 1)[0]
        assert b.d == 3 or isomorphism(b.polar(), hypersimplex(b.d + 1))
        count["exceptional polytopes"] += 1
    if not p.is_simplex():
        assert secs or p.polar().sections()                             # P or P* has a section
    assert p.polar().g2() == 0
    for f in p.facets:                                                  # faces, sections of facets
        q, names = p.face(f, d - 1)
        assert q.g2() == 0
        good = any(bin(x).count("1") == q.d for x in q.facets)
        for s in q.sections():
            old = mask_of(names[v] for v in bits(s))
            good = good or all(bin(c).count("1") >= 2 for c in q.components(s))
            if pairwise(adj, old):
                assert any(old | 1 << w in secs for w in range(p.n) if not f >> w & 1)
                count["sections of facets with adjacent elements"] += 1
        if p.n > q.n + 1:
            assert good                                                 # which polytopes are facets
            count["facets of polytopes that are not the pyramid over them"] += 1
    fv, g = p.f_vector(), [0] * (d + 1)
    for x, k in p.dims().items():
        if 1 <= k <= d - 1:
            g[k] += bin(x).count("1") - k - 1
    for k in range(1, d - 1):                                           # relations of the face numbers
        assert fv[k] + g[k] + g[k + 1] == comb(d, k) * p.n - k * comb(d + 1, k + 1)
    assert fv[d - 1] + g[d - 1] == (d - 1) * p.n - (d + 1) * (d - 2)
    assert fv[d - 1] <= (d - 1) * p.n - (d + 1) * (d - 2) and p.n <= (d - 1) * fv[d - 1] - (d + 1) * (d - 2)
    if d == 4:
        assert 4 * fv[1] >= 7 * fv[0] + 3 * fv[3] - 10 and fv[1] <= 4 * fv[0] - 10
    count["face numbers: polytopes"] += 1


end = time.time() + seconds
types, source, step = Types(), generate(d, rnd, {4: 13, 5: 13, 6: 12}[d]), 0
while time.time() < end:
    step += 1
    if step % 12 == 1:
        p = start(d, rnd)
        p = p if rnd.random() < 0.5 else p.polar()
    elif step % 3:
        p = next(source)
        if step % 60 == 1:
            p.check()
    else:
        p = random_hull(d, rnd.randint(d + 1, d + 5), rnd.choice((1, 1, 2)), rnd)
        if p is None:
            continue
    before = len(types.rep)
    if types.number(p) < before:
        continue
    any_polytope(p)
    if p.g2() == 0:
        elementary(p)
        count["elementary types" if step % 3 else "elementary types among the hulls of random points"] += 1
    else:
        count["types that are not elementary"] += 1
print("d =", d)
for k in sorted(count):
    print("  %7d  %s" % (count[k], k))
print("  final pieces:", ", ".join("%s: %d" % x for x in sorted(blocks.items())))
