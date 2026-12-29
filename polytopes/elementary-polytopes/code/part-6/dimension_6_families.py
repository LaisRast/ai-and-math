"""The rays 3 to 10 of the cone of the 3-simplicial elementary 6-polytopes, and a family with p_0 = 0.
Usage: dimension_6_families.py

data/dimension_6_families.txt contains for each ray a tree of simplices (as a list of gluings) and two of its seams, such that
the part (Q', T') behind the second seam is contained in the part (Q, T) behind the first one. For each of them the program
- builds Q and Q' from their facets and checks at every gluing that the seam is a facet and that the vertex condition holds;
- checks that all sets with at most three elements in the blocks are faces;
- determines the states (J and the simple pairs and triples) of (Q, T) and (Q', T') from the facets and finds a bijection
  T' -> T between them;
- counts the merged ridges and the lost sets with four elements in Q and Q' from the facets, and checks that the growth of
  (N, m, q) is as stated and lies on the ray.
Then Q' can be replaced by a copy of Q again and again. This is the argument in the text.
"""

from itertools import combinations, permutations
from pathlib import Path

from gluing import *


def read(path):
    families, current = [], None
    for line in path.read_text().splitlines():
        if line.startswith("#"):
            continue
        if line.startswith("family:"):
            ray, growth, ends = (tuple(map(int, x.split())) for x in line[7:].split(";"))
            current = (ray, growth, ends, [])
            families.append(current)
        else:
            seam, merged = line.split("|")
            current[3].append((mask(map(int, seam.split())), mask(map(int, merged.split()))))
    return families


def part(blocks, edges, black, block, parent):
    """Facets of the part that consists of `block` and all blocks behind it, seen from `parent`; T, J and (N, m, q)."""
    T = blocks[block] & blocks[parent]
    order, seams, seen = [block], [], {block, parent}
    for b in order:
        for c in edges[b]:
            if c not in seen:
                seen.add(c)
                order.append(c)
                seams.append((blocks[b] & blocks[c], blocks[c]))
    last = {}
    for i, (s, _) in enumerate(seams):
        for a in bits(s):
            r = s ^ (1 << a)
            if r in black and r & ~T:
                last[r] = i
    P = [blocks[block] ^ (1 << a) for a in bits(blocks[block])]
    for i, (s, B) in enumerate(seams):
        merged = mask(a for a in bits(s) if last.get(s ^ (1 << a)) == i)
        leaf = [B ^ (1 << a) for a in bits(B)]
        P = glue(P, leaf, s, merged, 6)
        assert P is not None
    assert T in P
    small, four, ridges = set(), set(), set()
    for b in order:
        for k in (2, 3):
            small |= {mask(x) for x in combinations(bits(blocks[b]), k)}
    for s, _ in seams:
        four |= {mask(x) for x in combinations(bits(s), 4)}
        ridges |= {s ^ (1 << a) for a in bits(s)}
    at = {}
    for f in P:
        for v in bits(f):
            at.setdefault(v, []).append(f)

    def face(s):
        return is_face(at[bits(s)[0]], s)

    assert all(face(s) for s in small)
    counts = (len(seams), sum(not face(s) for s in ridges), sum(not face(s) for s in four))
    assert counts[1] == len(last)
    (v,) = bits(blocks[block] & ~T)
    J = {bits(blocks[block] & ~blocks[c])[0] for c in edges[block] if c != parent}
    simple = {D for k in (2, 3) for D in combinations(bits(T), k) if count(P, T ^ mask(D)) == k + 1}
    return P, bits(T), J, simple, counts


for ray, growth, ends, gluings in read(Path(__file__).parent / "data" / "dimension_6_families.txt"):
    blocks, edges, black = [mask(range(7))], [[]], set()
    owner = {blocks[0] ^ (1 << a): 0 for a in range(7)}
    for i, (seam, merged) in enumerate(gluings, 1):
        new = 1 << 6 + i
        b = owner.pop(seam)
        blocks.append(seam | new)
        edges.append([b])
        edges[b].append(i)
        for a in bits(seam):
            owner[blocks[i] ^ (1 << a)] = i
        black |= {seam ^ (1 << a) for a in bits(merged)}
    outer = part(blocks, edges, black, ends[0], ends[1])
    inner = part(blocks, edges, black, ends[2], ends[3])
    assert vertex_set(inner[0]) & ~vertex_set(outer[0]) == 0 and len(inner[0]) < len(outer[0])
    found = False
    for image in permutations(outer[1]):
        f = dict(zip(inner[1], image))
        if {f[j] for j in inner[2]} == outer[2]:
            if {tuple(sorted(f[x] for x in D)) for D in inner[3]} == outer[3]:
                found = True
                break
    assert found
    difference = tuple(a - b for a, b in zip(outer[4], inner[4]))
    assert difference == growth and all(growth[i] * ray[j] == growth[j] * ray[i] for i in range(3) for j in range(3))
    N, m, q = growth
    print(
        "ray",
        ray,
        "p =",
        (15 * N - 5 * m + q, 10 * m - 8 * q, 6 * q),
        " parts",
        inner[4],
        outer[4],
        " growth",
        growth,
        "correct",
        flush=True,
    )
