"""The extreme rays of the cone A_5 that belong to periodic families, and the cone itself.
Usage: dimension_5_families.py

data/dimension_5_families.txt contains for five rays a tree of simplices in which a part (Q', T') lies behind a seam of another
part (Q, T). A node of the tree is a block B = {0, ..., 5} with T = {0, ..., 4}; its s children sit at the facets B - j for the
last s elements j of T, and K = {0, ..., 4 - s} is the rest of T. For each child the file gives its state (bit D is set if the
subset D of T is in the state, see dimension_5_potentials.cpp) and the elements x of K for which the ridge B - {j, x} is merged.
The program
- builds Q and Q' from their facets, and checks at every gluing that the seam is a facet and that the vertex condition holds;
- compares the state of (Q, T) and of (Q', T'), read off from the facets, up to a bijection of the five elements;
- counts the merged ridges and the lost sets with three and two elements, and compares the growth with the text;
- checks that the 12 rays generate the cone with the 12 facets of the theorem.
"""

from itertools import combinations, permutations
from math import gcd
from pathlib import Path

from gluing import bits, count, glue, is_face, mask

FULL = 2**31 - 2


def read(path):
    families = []
    for line in path.read_text().splitlines():
        if line.startswith("family:"):
            ray, growth, ends = (tuple(map(int, x.split())) for x in line[7:].split(";"))
            families.append((ray, growth, ends, {}))
        elif not line.startswith("#"):
            a = list(map(int, line.split()))
            s = a[1]
            children = [tuple(a[2 + 3 * i : 5 + 3 * i]) for i in range(s)]
            families[-1][3][a[0]] = (children, a[2 + 3 * s :])
    return families


def act(state, p):
    return sum(1 << mask(p[i] for i in bits(D)) for D in range(1, 31) if state >> D & 1)


def state_of(facets, T):
    """The sets D for which the quotient at T - D is a simplex, for T = a list of five vertices."""
    state = 0
    for D in range(1, 31):
        tau = mask(T[i] for i in range(5) if not D >> i & 1)
        if count(facets, tau) == D.bit_count() + 1:
            state |= 1 << D
    return state


built = {}


def build(nodes, name):
    """List of gluings (seam, merged ridges), first block and facets of the part at the node `name`, with T = 0, ..., 4."""
    if name in built:
        return built[name]
    children, flags = nodes[name]
    k = 5 - len(children)
    pairs = [(k + i, k + j) for (i, j), f in zip(combinations(range(len(children)), 2), flags) if f]
    blocks = [(None, mask(range(6)))]  # (seam, block); every seam lies in an earlier block
    black = {mask(range(6)) & ~(1 << x | 1 << y) for x, y in pairs}
    vertices = 6
    for i, (child, state, merged) in enumerate(children):
        seam = [x for x in range(6) if x != k + i]
        black |= {mask(seam) & ~(1 << x) for x in bits(merged)}
        below, black_below, facets = build(nodes, child)
        own = state_of(facets, range(5))
        p = next(p for p in permutations(range(5)) if act(own, p) == state)
        new = {q: seam[p[q]] for q in range(5)}
        for x in range(5, max(b for _, b in below).bit_length()):
            new[x] = vertices
            vertices += 1
        for s, b in below:
            s = mask(seam) if s is None else mask(new[x] for x in bits(s))
            blocks.append((s, mask(new[x] for x in bits(b))))
        black |= {mask(new[x] for x in bits(r)) for r in black_below}
    last = {}
    for i, (s, _) in enumerate(blocks[1:], 1):
        for a in bits(s):
            if s ^ (1 << a) in black:
                last[s ^ (1 << a)] = i
    assert len(last) == len(black)
    facets = [blocks[0][1] ^ (1 << a) for a in range(6)]
    for i, (s, b) in enumerate(blocks[1:], 1):
        assert s in facets
        leaf = [b ^ (1 << a) for a in bits(b)]
        facets = glue(facets, leaf, s, mask(a for a in bits(s) if last.get(s ^ (1 << a)) == i), 5)
        assert facets is not None
    assert mask(range(5)) in facets
    built[name] = blocks, black, facets
    return built[name]


def numbers(part):
    blocks, black, facets = part
    lost = []
    for size in (4, 3, 2):
        sets = {mask(x) for s, _ in blocks[1:] for x in combinations(bits(s), size)}
        lost.append(sum(not is_face(facets, x) for x in sets))
    assert lost[0] == len(black)
    return (len(blocks) - 1, *lost)


def contains(nodes, name, inner):
    return name == inner or any(contains(nodes, c[0], inner) for c in nodes[name][0])


rays = [(1, 0, 0, 0), (0, 9, 0, 1), (0, 116, 1, 0), (1, 191, 0, 0), (1, 684, 3, 0), (1, 1056, 6, 1)]
for ray, growth, (top, bottom), nodes in read(Path(__file__).parent / "data" / "dimension_5_families.txt"):
    built.clear()
    outer, inner = build(nodes, top), build(nodes, bottom)
    assert contains(nodes, top, bottom)
    first, second = state_of(outer[2], range(5)), state_of(inner[2], range(5))
    assert any(act(second, p) == first for p in permutations(range(5)))
    a, b = numbers(outer), numbers(inner)
    n, m, x, y = difference = tuple(i - j for i, j in zip(a, b))
    p = (10 * n - 4 * m + x, 6 * m - 6 * x + 3 * y, 3 * x - 6 * y, y)
    assert difference == growth and ray in rays
    assert all(p[i] * ray[j] == p[j] * ray[i] for i in range(4) for j in range(4))
    print("ray", ray, " parts", b, a, " growth", difference, " p =", p, "correct", flush=True)

rays += [r[::-1] for r in rays]
forms = [(321, -1, 121, 9), (336, -1, 116, 24), (351, -1, 116, 9), (573, -3, 493, 27)]
forms += [f[::-1] for f in forms] + [tuple(int(i == j) for j in range(4)) for i in range(4)]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def normal(t):
    def det(m):
        (a, b, c), (d, e, f), (g, h, i) = m
        return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

    return tuple((-1) ** i * det([r[:i] + r[i + 1 :] for r in t]) for i in range(4))


def facets_of_cone(points):
    result = set()
    for t in combinations(points, 3):
        h = normal(t)
        g = gcd(*h)
        if g:
            h = tuple(x // g for x in h)
            values = [dot(h, x) for x in points]
            if min(values) >= 0:
                result.add(h)
            elif max(values) <= 0:
                result.add(tuple(-x for x in h))
    return result


assert len(set(rays)) == 12 and facets_of_cone(rays) == set(forms) and facets_of_cone(forms) == set(rays)
print("cone with 12 rays and 12 facets: correct")
