"""Tests of the examples, operations and formulas of Part IV. No arguments; every test prints one line.
All statements are checked on the vertex-facet incidences, up to isomorphism."""
import random
from itertools import combinations, product as cartesian
from math import comb
from polytope import (Polytope, Types, bits, glue, hypersimplex, isomorphism, mask_of, polygon, product,
                      pyramid, rank, segment, simplex, simplex_facets)
from random_elementary import generate, random_hull, random_three

rnd = random.Random(5)
types = Types()


def same(p, q):
    return isomorphism(p, q) is not None


def cube():
    return product(product(segment(), segment()), segment())


def all_decompositions(p):
    """all decompositions of p as sorted tuples of type numbers"""
    s = p.sections()
    if not s:
        return {(types.number(p),)}
    out = set()
    for x in s:
        a, b = (all_decompositions(q) for q, _ in p.cut(x))
        out |= {tuple(sorted(u + v)) for u in a for v in b}
    return out


def without_simple(p, v):
    """the piece at the section N(v) that does not contain the simple vertex v, and the old names"""
    assert p.degree(1 << v) == p.d
    return next((q, names) for q, names in p.cut(p.graph()[0][v]) if v not in names)


def is_2_simplicial(p):
    return all(bin(x).count("1") == 3 for x in p.faces(2))


def is_2_simple(p):
    return all(p.degree(x) == 3 for x in p.faces(p.d - 3))


def merge(p, t, q, v, image):
    """gluing of p at the simplex facet t and of the piece of q at N(v) without v, along all ridges.
    image: vertex of t -> neighbour of v in q"""
    y, names = without_simple(q, v)
    new = {u: i for i, u in enumerate(names)}
    beta = {a: new[b] for a, b in image.items()}
    r, ok, _ = glue(p, t, y, mask_of(beta.values()), beta, {t & ~(1 << a) for a in bits(t)})
    assert ok
    return r


# ---- toric h and g ----
def toric(p):
    """(h, g) as lists of coefficients, from Stanley's recursion"""
    dim, g = p.dims(), {}
    for x in sorted(dim, key=lambda z: dim[z]):
        k = dim[x]
        if k == -1:
            g[x] = [1]
            continue
        h = [0] * (k + 1)
        for y, j in dim.items():
            if j < k and y & x == y:
                e = k - 1 - j
                for i, c in enumerate(g[y]):
                    for r in range(e + 1):
                        h[i + r] += c * comb(e, r) * (-1) ** (e - r)
        assert h == h[::-1]
        g[x] = [h[0]] + [h[i] - h[i - 1] for i in range(1, k // 2 + 1)]
    return h, g[p.all]


def test_products():
    n = elementary = 0
    small = {1: [segment()], 2: [polygon(r) for r in (3, 4, 5)],
             3: [simplex(3), cube(), hypersimplex(4), pyramid(polygon(4)), product(polygon(3), segment())],
             4: [simplex(4), hypersimplex(5), hypersimplex(5).polar(), product(polygon(3), polygon(3))]}
    for a, b in ((a, b) for a in small for b in small if a >= b and 3 <= a + b <= 6):
        for p, q in cartesian(small[a], small[b]):
            r = product(p, q)
            e = [comb(x.d + 1, 2) for x in (p, q)]
            edges = [len(x.faces(1)) for x in (p, q)]
            x, y = edges[0] - e[0], edges[1] - e[1]
            want = (q.n * p.g2() + p.n * q.g2() + comb(a, 2) * comb(b, 2)
                    + e[1] * (x - p.g1()) + e[0] * (y - q.g1()) + x * y)
            assert r.g2() == want
            if a + b >= 4:
                assert (r.g2() == 0) == (b == 1 and p.is_simplex()) == (r.polar().g2() == 0)
                elementary += r.g2() == 0
            n += 1
    print("products: the formula for g_2 holds for %d products; %d elementary ones, all prisms" % (n, elementary))


def wedge(p, f):
    o = bits(p.all & ~f)
    second = {v: p.n + i for i, v in enumerate(o)}
    fs = [p.all, f | mask_of(second.values())]
    fs += [g | mask_of(second[v] for v in bits(g & ~f)) for g in p.facets if g != f]
    return Polytope(p.d + 1, p.n + len(o), fs)


def test_wedges():
    n = trees = 0
    pool = [random_three(rnd) for _ in range(12)] + [q for q, _ in zip(generate(4, rnd, 10), range(12))]
    pool += [hypersimplex(5), product(polygon(3), polygon(3)), product(simplex(3), segment())]
    for p in pool:
        for f in p.facets:
            w = wedge(p, f)
            w.check()
            o = p.all & ~f
            e = sum(bin(p.graph()[0][v] & o).count("1") for v in bits(o)) // 2
            size = bin(o).count("1")
            assert w.g2() == 2 * p.g2() - p.face(f, p.d - 1)[0].g2() + e - size + 1
            assert (w.g2() == 0) == (p.g2() == 0 and e == size - 1)
            trees += w.g2() == 0
            n += 1
    print("wedges: the formula for g_2 holds for %d wedges, of which %d are elementary" % (n, trees))


def test_cube():
    for k in range(4):
        p = pyramid(cube(), k)
        s, o = types.number(simplex(3 + k)), types.number(pyramid(hypersimplex(4), k))
        assert all(p.m(x) == p.d for x in p.sections())
        assert {(s,) * 5, tuple(sorted((s, s, o)))} <= all_decompositions(p)
    print("pyramids over the cube, d = 3, ..., 6: decompositions into 5 and into 3 pieces, all m = d")


def test_exchange():
    for d in range(3, 7):
        names = ["w"] + list(combinations(range(1, d + 2), 2))
        o = [[v for v in names if (v == "w" and i != 1) or (v != "w" and i not in v)] for i in range(1, d + 2)]
        t = [[v for v in names if v != "w" and i in v] for i in range(2, d + 2)]
        p = Polytope(d, len(names), [mask_of(names.index(v) for v in x) for x in o + t])
        p.check()
        assert p.g2() == 0
        q = without_simple(p, 0)[0]
        assert same(q, hypersimplex(d + 1))
        for i in range(2, d + 2):                   # cut off the vertices 1i one after the other
            v = names.index((1, i))
            p, old = without_simple(p, v)
            names = [names[j] for j in old]
        assert same(p, pyramid(hypersimplex(d))) if d > 3 else p.is_simplex()
    print("exchange for hypersimplices: d = 3, ..., 6")


def test_prisms():
    n = 0
    for d in range(3, 7):
        pairs = list(combinations(range(d), 2))
        for choice in cartesian((0, 1), repeat=len(pairs)):
            arrow = {(i, j) if c else (j, i) for c, (i, j) in zip(choice, pairs)}   # i -> j: a_i b_j is a bar
            path = []
            for j in range(d):                      # the induction in the proof
                k = max((l for l in range(len(path)) if (path[l], j) in arrow), default=-1)
                path.insert(k + 1, j)
            assert all(x in arrow for x in zip(path, path[1:]))
            pos = {v: i for i, v in enumerate(path)}
            assert all(pos[i] != pos[j] + 1 for i, j in arrow)      # a_i and b_j have different colours
            n += 1
    print("prisms over simplices, d = 3, ..., 6: all %d triangulations are (d+1)-colourable" % n)


def self_dual_family(d, steps):
    """W_d, the polytopes Q_n and their merges with the polar"""
    dual = hypersimplex(d + 1).polar()              # its vertices are the facets T_i, O_i of Delta(d+1,2)
    h = hypersimplex(d + 1)
    v0 = next(v for v in range(dual.n) if dual.degree(1 << v) == d)
    t0 = simplex_facets(h)[0]
    w = merge(h, t0, dual, v0, dict(zip(bits(t0), bits(dual.graph()[0][v0]))))

    def good(p):
        p.check()
        return p.g2() == 0 and is_2_simplicial(p) and is_2_simple(p) and not p.apexes()
    assert good(w) and same(w, w.polar()) and w.n == len(w.facets) == comb(d + 2, 2)
    # a simple vertex v of w whose neighbours are not all of one kind (the vertex v_1 of the text)
    v1 = next(v for v in range(w.n) if w.degree(1 << v) == d
              and all(bin(f).count("1") > d for f in w.facets if f >> v & 1))
    q, out = h, []
    for n in range(steps + 1):
        assert good(q) and q.n == (n + 1) * comb(d + 1, 2) and len(q.facets) == n * comb(d + 1, 2) + 2 * (d + 1)
        t = next(f for f in simplex_facets(q) if all(q.degree(1 << v) > d for v in bits(f)))
        polar, star = q.polar(), q.facets.index(t)
        image = {v: next(j for j, f in enumerate(q.facets) if f != t and f & t == t & ~(1 << v)) for v in bits(t)}
        z = merge(q, t, polar, star, image)
        assert good(z) and z.n == q.n + len(q.facets) - d - 1 == (2 * n + 1) * comb(d + 1, 2) + d + 1
        assert same(z, z.polar())
        out.append(z.n)
        if n < steps:
            t = rnd.choice(simplex_facets(q))
            img = bits(w.graph()[0][v1])
            rnd.shuffle(img)
            q = merge(q, t, w, v1, dict(zip(bits(t), img)))
    print("d = %d: W_d and the self-dual polytopes with %s vertices: elementary, 2-simple, 2-simplicial, "
          "self-dual, not pyramids" % (d, ", ".join(map(str, out))))


def test_toric():
    for m in range(4, 8):
        assert toric(hypersimplex(m))[1] == [1, m * (m - 3) // 2] + [0] * ((m - 1) // 2 - 1)
    n = c = 0
    for d in (4, 5, 6):
        for p, _ in zip(generate(d, rnd, 10), range(15)):
            h, g = toric(p)
            assert g == [1, p.g1()] + [0] * (d // 2 - 1) and h == [1] + [1 + p.g1()] * (d - 1) + [1]
            n += 1
    for d in (4, 5):
        k = 0
        while k < 15:
            p = random_hull(d, d + 4, 1, rnd)
            if p and p.sections():
                s = p.sections()[0]
                g, a, b = toric(p)[1], *(toric(q)[1] for q, _ in p.cut(s))
                assert g == [x + y - (i == 0) + (i == 1) for i, (x, y) in enumerate(zip(a, b))]
                k, c = k + 1, c + 1
    print("toric g-polynomial: Delta(m,2) for m <= 7, %d elementary polytopes, %d cuts" % (n, c))


def test_pairs():
    n = 0
    for d in (3, 4, 5):
        level = {(d + 1, d + 1): simplex(d)}
        for _ in range(4):
            new = {}
            for (a, f), p in level.items():
                t = simplex_facets(p)[0]
                for m in range(d - 1):
                    cut = {t & ~(1 << v) for v in bits(t)[:m]}
                    q, ok, _ = glue(p, t, simplex(d), simplex(d).facets[0],
                                    dict(zip(bits(t), bits(simplex(d).facets[0]))), cut)
                    assert ok
                    if len(q.facets) >= q.n:
                        new[q.n, len(q.facets)] = q
            level = new
            a = next(iter(level))[0]
            assert sorted(f for _, f in level) == list(range(a, (d - 1) * a - (d + 1) * (d - 2) + 1))
            for q in level.values():
                q.check()
                assert q.g2() == 0
                n += 1
    print("pairs (f_0, f_{d-1}): all %d pairs with d + 2 <= f_0 <= d + 5, f_0 <= f_{d-1}, for d = 3, 4, 5" % n)


def test_f_vectors():
    for d in (4, 5, 6):
        rows = [[1] + p.f_vector() for p, _ in zip(generate(d, rnd, 11), range(60))]
        assert rank(rows) == d
    print("affine hull of the f-vectors: dimension d - 1 for d = 4, 5, 6")


def test_steps():
    """K_T - y = K - a_1 - ... - a_i for a triangle T with the simple vertices a_1, ..., a_i"""
    n = 0
    for _ in range(120):
        k = random_three(rnd)
        if k.is_simplex():
            continue
        for j, t in enumerate(k.facets):
            if bin(t).count("1") != 3:
                continue
            simple = [v for v in bits(t) if k.degree(1 << v) == 3]
            kt = without_simple(k.polar(), j)[0].polar()
            kt.check()
            assert kt.n == k.n - len(simple) + 1
            if kt.is_simplex():
                n += 1
                continue
            y = [v for v in range(kt.n) if kt.degree(1 << v) == 3]
            p, names = k, list(range(k.n))
            for a in simple:
                p, old = without_simple(p, names.index(a))
                names = [names[i] for i in old]
            assert any(same(without_simple(kt, v)[0], p) for v in y)
            n += 1
    print("steps at triangles of 3-polytopes: %d" % n)


def test_two_sided_example():
    p = pyramid(polygon(6), 2)
    s = next(x for x in p.sections() if x >> 6 == 3 and x & 63 == 0b1001)
    assert p.m(s) == 2 and all(p.m(x) == 2 for x in p.sections())
    for q, _ in p.cut(s):
        assert all_decompositions(q) == {(types.number(simplex(4)),) * 2}
    print("pyramid over the hexagon: the section 14 gives two pyramids over quadrilaterals, then 4 simplices")


def test_not_extended():
    """the two elementary polytopes with a section of a facet that is in no section of the polytope"""
    for d, fs, f, s in ((4, "012345 0126 0136 02346 1256 1356 2456 3456", "02346", "046"),
                        (5, "01345 012346 03456 12347 13457 23467 0123567 0124567 34567", "012346", "0234")):
        n = d + 3
        p = Polytope(d, n, [mask_of(map(int, x)) for x in fs.split()])
        p.check()
        q, names = p.face(mask_of(map(int, f)), d - 1)
        s = mask_of(map(int, s))
        assert p.g2() == 0 and s in {mask_of(names[v] for v in bits(x)) for x in q.sections()}
        assert not any(x & s == s for x in p.sections())
        assert {len(t) for t in all_decompositions(p)} == {3}
    print("two sections of facets that do not extend: d = 4, 5")


test_products()
test_wedges()
test_cube()
test_exchange()
test_prisms()
self_dual_family(4, 2)
self_dual_family(5, 1)
self_dual_family(6, 0)
test_toric()
test_pairs()
test_f_vectors()
test_steps()
test_two_sided_example()
test_not_extended()
