"""Tests for d = 4, ..., 7 on random polytopes glued from blocks. Usage: gluings_all_dimensions.py [seconds] [seed]

(1) The blocks and their polars: polygon numbers from the definition against the formulas of the theorem on the polygon
    numbers, parts (2) and (3).
(2) Random gluings of blocks: f-vector and polygon numbers of the result, from the face lattice, against the proposition
    on the f-vector of a gluing and part (1) of the theorem; and part (3) for the result.
(3) The table of the strips for d = 6.
(4) Random polytopes glued from simplices, d = 4, ..., 7: the number of the facets that contain a set (lemma "count"),
    the star lemma and the seam lemma, m - q >= 1 if no set with d - 3 elements is lost, and for d = 5 the four
    inequalities p_1 <= ... + 90 and their polars.
The proofs do not depend on this program; it is a control of the formulas.
"""
import random
import sys
import time
from collections import Counter
from itertools import combinations
from math import comb

from gluing import *

seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 20
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)


def times_one_plus_t(p, r):
    for _ in range(r):
        p = [a + b for a, b in zip(p + [0], [0] + p)]
    return p


def bipyramid(k):
    return [mask((i, (i + 1) % k, k + e)) for i in range(k) for e in (0, 1)]


antiprism = [mask(range(4)), mask(range(4, 8))]
antiprism += [mask((i, (i + 1) % 4, 4 + i)) for i in range(4)] + [mask((4 + i, 4 + (i + 1) % 4, (i + 1) % 4)) for i in range(4)]
SOLIDS = [bipyramid(4), bipyramid(5), bipyramid(6), antiprism]


def iterated(P, r):
    for _ in range(r):
        P = pyramid(P)
    return P


def from_f(P, d):
    return polygon_numbers_from_lambda(lambda_numbers(f_vector(P, d), d), d)


# ---------------------------------------------------------------- (1)
blocks = {d: [simplex(d)] for d in range(4, 8)}
number = 0
for d in range(4, 8):
    for K in SOLIDS[: 4 if d < 6 else 2]:
        f0, f2 = vertex_set(K).bit_count(), len(K)
        P = iterated(K, d - 3)
        assert polygon_numbers(P, d) == times_one_plus_t([2 * f2 - f0 - 4, 2 * f0 - f2 - 4], d - 3) == from_f(P, d)
        blocks[d].append(P)
        number += 1
    for m in range(5, d + 2):
        P = iterated(hypersimplex(m), d + 1 - m)
        p = times_one_plus_t([0] * (m - 4) + [6 * comb(m, 4)] + [0], d + 1 - m)
        assert polygon_numbers(P, d) == p == from_f(P, d)
        Q = polar(P)
        assert polygon_numbers(Q, d) == p[::-1] == from_f(Q, d)
        if d < 7:
            blocks[d].append(P)
        number += 1
print("(1) blocks tested:", number)


# ---------------------------------------------------------------- (2)
def simplex_facets(P, d):
    return [f for f in P if f.bit_count() == d]


def random_gluing(P, B, d, density):
    """B is glued to P along random simplex facets; returns the result, the section and the merged ridges."""
    s, t = random.choice(simplex_facets(P, d)), random.choice(simplex_facets(B, d))
    target = bits(s)
    random.shuffle(target)
    image = dict(zip(bits(t), target))
    new = vertex_set(P).bit_length()
    for v in bits(vertex_set(B)):
        if v not in image:
            image[v] = new
            new += 1
    B = relabel(B, image)
    merged = mask(a for a in target if random.random() < density)
    return glue(P, B, s, merged, d), B, s


def lost(P, section, d):
    """lambda_0, ..., lambda_(d-2) of a section, from the facets of P."""
    out = [0] * (d + 2)
    elements = bits(section)
    for j in range(d):
        for D in combinations(elements, j):
            out[j] += not is_face(P, section ^ mask(D))
    assert out[d - 1] == 0
    return out


start, tested = time.time(), Counter()
while time.time() - start < seconds * 0.45:
    d = random.choice((4, 4, 5, 5, 6))
    P = random.choice(blocks[d])
    for _ in range(random.randint(1, 3 if d < 6 else 2)):
        if not simplex_facets(P, d) or vertex_set(P).bit_count() > 16:
            break
        B = random.choice(blocks[d])
        Q, B, s = random_gluing(P, B, d, random.choice((0.3, 0.6, 0.9)))
        if Q is None:
            continue
        lam = lost(Q, s, d)
        f1, f2, f = f_vector(P, d), f_vector(B, d), f_vector(Q, d)
        for k in range(d):
            g = lambda h: h[k] - comb(d + 1, k + 1)
            assert g(f) == g(f1) + g(f2) + comb(d, k) * lam[0] - lam[d - 1 - k] - lam[d - k]
        p1, p2, p = polygon_numbers(P, d), polygon_numbers(B, d), polygon_numbers(Q, d)
        change = polygon_numbers_from_lambda(lam[: d - 1], d)
        assert p == [a + b + c for a, b, c in zip(p1, p2, change)] == from_f(Q, d)
        tested[d] += 1
        P = Q
print("(2) gluings of blocks tested:", dict(sorted(tested.items())))

# ---------------------------------------------------------------- (3)
STRIPS = {
    (1, 2, 4, 5): ([1, 4, 5, 1, 0], [0, 3, 21, 3, 0]),
    (1, 3, 4, 5): ([1, 4, 5, 1, 0], [0, 3, 21, 3, 0]),
    (1, 2, 3, 5): ([1, 4, 5, 2, 0], [0, 6, 12, 6, 0]),
    (1, 3, 5): ([1, 3, 1, 0, 0], [1, 22, 6, 0, 0]),
    (1, 2, 5): ([1, 3, 2, 0, 0], [2, 14, 12, 0, 0]),
}
for M, (lam, change) in STRIPS.items():
    P, old = simplex(6), None
    for i in range(8):
        section = mask(range(i + 1, i + 7))
        P = glue_simplex(P, section, mask(i + 1 + q for q in M), 6)
        if i >= 4:
            assert lost(P, section, 6)[:5] == lam
            if i in (4, 5):
                new = polygon_numbers(P, 6)
                assert old is None or [a - b for a, b in zip(new, old)] == change
                old = new
print("(3) strips for d = 6: table correct")

# ---------------------------------------------------------------- (4)
start, tested, smallest = time.time(), Counter(), {}
FIVE = [((3 * 321, 3 * 121, 3 * 9), 3), ((3 * 336, 3 * 116, 3 * 24), 3), ((3 * 351, 3 * 116, 3 * 9), 3), ((573, 493, 27), 3)]
while time.time() - start < seconds * 0.5:
    d = random.choice((4, 5, 5, 6, 6, 7))
    density = random.choice((0.5, 0.7, 0.85, 0.95))
    P = simplex(d)
    tree, seams, black = [vertex_set(P)], [], set()
    for _ in range(random.randint(1, 11)):
        choice = simplex_facets(P, d)
        if not choice:
            break
        s = random.choice(choice if random.random() < 0.6 else choice[-6:])
        merged = mask(a for a in bits(s) if random.random() < density)
        Q = glue_simplex(P, s, merged, d)
        if Q is None:
            continue
        seams.append((s, next(i for i, b in enumerate(tree) if b & s == s), len(tree)))
        tree.append(vertex_set(Q) & ~vertex_set(P) | s)
        black |= {s ^ (1 << a) for a in bits(merged)}
        P = Q
    for s, _, _ in seams:
        for a in bits(s):
            assert is_face(P, s ^ (1 << a)) == (s ^ (1 << a) not in black)
    lam = [0] * (d + 2)
    for j in range(1, d - 1):
        sets = {s ^ mask(D) for s, _, _ in seams for D in combinations(bits(s), j)}
        lam[j] = sum(not is_face(P, x) for x in sets)
    lam[0] = len(seams)
    p = polygon_numbers_from_lambda(lam[: d - 1], d)
    assert min(p) >= 0
    tested["polytopes"] += 1
    if d == 4 or lam[3] == 0:
        assert lam[2] <= max(0, lam[1] - 1)
        tested["m - q"] += 1
    if d == 5:
        for q in (p, p[::-1]):
            for (a, b, c), n in FIVE:
                assert n * q[1] <= a * q[0] + b * q[2] + c * q[3] + 90 * n
    if d == 4:
        continue

    def bad(x):
        k, n = x.bit_count(), count(P, x)
        return k == d - 2 and n > 3 or k == d - 3 and n > 4 or k == 3 and not is_face(P, x)

    neighbours = {i: [] for i in range(len(tree))}
    for s, a, b in seams:
        neighbours[a].append((b, s))
        neighbours[b].append((a, s))
    sizes = {3, d - 3, d - 2}
    for i, B in enumerate(tree):
        for k in sizes:
            x = mask(random.sample(bits(B), k))
            r = sum(x & s == x for s, _, _ in seams)
            l = sum(x & y == x for y in black)
            assert count(P, x) == d - k + 1 + r * (d - k - 1) - l
            tested["count"] += 1
        inner = [s for j, s in neighbours[i] if len(neighbours[j]) > 1]
        if len(inner) < len(neighbours[i]) and len(inner) <= 2:
            sets = (mask(x) for k in sizes for x in combinations(bits(B), k))
            assert any(bad(x) for x in sets if not any(x & s == x for s in inner))
            tested["star"] += 1
    for s, a, b in seams:
        if len(neighbours[a]) <= 2 and len(neighbours[b]) <= 2:
            others = [t for i in (a, b) for _, t in neighbours[i] if t != s]
            sets = (mask(x) for k in sizes for x in combinations(bits(s), k))
            assert any(bad(x) for x in sets if not any(x & t == x for t in others))
            tested["seam"] += 1
print("(4) polytopes glued from simplices:", dict(tested))
