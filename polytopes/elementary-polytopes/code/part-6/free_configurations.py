"""The table of free configurations and the lemma on the cone Gamma. Usage: free_configurations.py

(1) For each of the eleven configurations in the table: the 2-faces satisfy Euler's formula and every edge lies in two of them,
    the seams are triangles, the configuration is free, and the vector (r_0, r_1, r_2, r_3, x, beta) is the one in the table.
(2) Part (2) of the lemma for all vectors with f_0(K) <= 40 that satisfy the inequality for r_2 (r_0 and r_1 play no role for
    the kinds 2 and 3): the largest f_0(K) for which it fails. The proof in the text gives the bound 13 by hand.
"""

from itertools import combinations, product


def cyclic(*faces):
    return [tuple(f) for f in faces]


g = (1 + 5**0.5) / 2
ico = [(0, a, b * g) for a in (1, -1) for b in (1, -1)]
ico += [(a, b * g, 0) for a in (1, -1) for b in (1, -1)] + [(a * g, 0, b) for a in (1, -1) for b in (1, -1)]


def near(p, q):
    return abs(sum((x - y) ** 2 for x, y in zip(p, q)) - 4) < 1e-9


ico_faces = [t for t in combinations(ico, 3) if all(near(p, q) for p, q in combinations(t, 2))]
ico_seams = [((0, b, c * g), (a, b * g, 0), (a * g, 0, c)) for a, b, c in product((1, -1), repeat=3)]
octahedron = [(a, 2 * b, 3 * c) for a, b, c in product((1, -1), repeat=3)]
bipyramid = cyclic("a12", "a23", "a31", "b12", "b23", "b31")
all_edges = "all"
twisted = cyclic("123", "12p", "23q", "31r", "2pzq", "3qzr", "1rzp")
TABLE = [
    (cyclic("123", "124", "134", "234"), ["123"], [], (1, 0, 0, 0, 0, 0)),
    (cyclic("123", "124", "134", "234"), ["123"], ["12"], (0, 1, 0, 0, 0, 0)),
    (bipyramid, ["a12", "b23"], ["a1", "12", "b2", "23"], (0, 0, 2, 0, 1, 0)),
    (cyclic("a12", "a23", "a34", "a41", "1234"), ["a12"], ["a1", "a2"], (0, 0, 1, 0, 0, 1)),
    (ico_faces, ico_seams, all_edges, (0, 0, 0, 8, 0, 0)),
    (bipyramid, [], [], (0, 0, 0, 0, 3, 0)),
    (cyclic("123", "456", "1254", "2365", "3146"), [], [], (0, 0, 0, 0, 0, 3)),
    (octahedron, [(1, 2, 3), (1, -2, -3), (-1, 2, -3), (-1, -2, 3)], [(1, 2), (-2, -3), (-1, 3)], (0, 0, 3, 1, 0, 0)),
    (bipyramid, ["a12"], ["a1", "12"], (0, 0, 1, 0, 2, 0)),
    (octahedron, [(1, 2, 3)], all_edges, (0, 0, 0, 1, 3, 0)),
    (twisted, ["123"], all_edges, (0, 0, 0, 1, 0, 3)),
]


def vector(faces, seams, black):
    def edges(f):
        return [frozenset((f[i], f[i - 1])) for i in range(len(f))]

    vertices = {v for f in faces for v in f}
    incidences = [e for f in faces for e in edges(f)]
    all_ = set(incidences)
    assert all(incidences.count(e) == 2 for e in all_) and len(vertices) - len(all_) + len(faces) == 2
    faces = {frozenset(f) for f in faces}
    seams = [tuple(s) for s in seams]
    assert all(frozenset(s) in faces and len(s) == 3 for s in seams)
    of_seams = [e for s in seams for e in edges(s)]
    if black == "all":
        dark = set(of_seams)
    elif len(seams) == 4:  # w_8: the table gives the three white edges
        dark = set(of_seams) - {frozenset(e) for e in black}
        assert len(dark) == 9
    else:
        dark = {frozenset(e) for e in black}
    assert all(of_seams.count(e) == 1 for e in dark)
    r, corners = [0] * 4, dict.fromkeys(vertices, 0)
    for s in seams:
        r[sum(e in dark for e in edges(s))] += 1
        for v in s:
            corners[v] += all(e in dark for e in edges(s) if v in e)
    degree = {v: sum(v in e for e in all_) for v in vertices}
    assert all(corners[v] <= degree[v] - 3 for v in vertices)
    return (*r, sum(degree[v] - 3 - corners[v] for v in vertices), 2 * len(all_) - 3 * len(faces))


for i, (*configuration, w) in enumerate(TABLE, 1):
    assert vector(*configuration) == w, i
print("the eleven configurations are free and have the vectors in the table")


def s(w):
    return 2 * w[4] + w[5] + 3 * w[3] - w[2]


vectors = [row[3] for row in TABLE]
largest, cases = 0, 0
for f0 in range(4, 41):
    M = 3 * (f0 - 4)
    for beta, r3 in product(range(M // 2 + 1), range(M // 3 + 1)):
        for r2 in range(M - 2 * beta - 3 * r3 + 1):
            x = M - 2 * beta - 3 * r3 - r2
            if 3 * r2 > 12 + 2 * x + 2 * beta:
                continue
            w = (0, 0, r2, r3, x, beta)
            for k in (2, 3):
                if w[k]:
                    cases += 1
                    differences = [[a - b for a, b in zip(w, u)] for u in vectors if u[k]]
                    if not any(min(d) >= 0 and s(d) >= 0 for d in differences):
                        largest = f0
print(f"{cases} cases with f_0 <= 40; the largest f_0 without a suitable w_i is {largest}")
