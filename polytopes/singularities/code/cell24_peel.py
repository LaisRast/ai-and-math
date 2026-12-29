"""The 24-cell is of class C_4 (Proposition 4.8).
Labelling as in cell24_tower.py (Sage's
polytopes.twenty_four_cell(): vertex order of Polyhedron, facet order of
inequality_generator), so that E = {(0,8), (0,16), (1,13), (1,17)} can be tested.

Checks
 1. combinatorial peeling of P - E with the independence rules
      <= 3 earlier neighbours: always independent at every realization
      4 earlier neighbours: (facets around a vertex) one of them does not contain the
        meet of the other three; (vertices in a facet) one of them is not in the smallest
        face containing the other three;
    and the dimension count  sum (5 - #earlier neighbours) = 100;
 2. at the regular realization, exactly: each node's earlier neighbours are linearly
    independent, and each node lies in their annihilator;
 3. random points of the tower over GF(p): values of the four removed equations
    (non-zero values prove that the f_e are not identically zero);
 4. no set of <= 3 incidences works -- only with --exhaustive K (not needed: C_3 is
    excluded by corank 4 at the regular realization).
Usage: python3 cell24_peel.py"""
import itertools, random, sys
from sage.all import QQ, GF, Polyhedron, polytopes, matrix, vector

P = Polyhedron(vertices=polytopes.twenty_four_cell().vertices_list(), base_ring=QQ)
V = [vector(QQ, list(v) + [1]) for v in P.vertices_list()]
H = [vector(QQ, list(q.A()) + [q.b()]) for q in P.inequality_generator()]
nV, nH = len(V), len(H)
inc = set((i, j) for i in range(nV) for j in range(nH) if V[i] * H[j] == 0)
assert (nV, nH, len(inc)) == (24, 24, 144)
vf = [frozenset(j for j in range(nH) if (i, j) in inc) for i in range(nV)]
fv = [frozenset(i for i in range(nV) if (i, j) in inc) for j in range(nH)]
E = [(0, 8), (0, 16), (1, 13), (1, 17)]
assert all(e in inc for e in E)
print("E in coordinates (vertex; facet normal w with w.x = 1 on the facet):",
      [(tuple(V[i][:4]), tuple(-H[j][k] / H[j][4] for k in range(4))) for i, j in E])

def facets_independent(Fs):
    Fs = list(Fs)
    if len(Fs) <= 3: return True
    if len(Fs) >= 5: return False
    for F in Fs:
        rest = [x for x in Fs if x != F]
        meet = fv[rest[0]] & fv[rest[1]] & fv[rest[2]]
        if meet and not meet <= fv[F]:
            return True
    return False

def vertices_independent(Vs):
    Vs = list(Vs)
    if len(Vs) <= 3: return True
    if len(Vs) >= 5: return False
    for u in Vs:
        rest = [x for x in Vs if x != u]
        common = vf[rest[0]] & vf[rest[1]] & vf[rest[2]]          # facets containing the other three
        if not common: continue
        face = frozenset.intersection(*[fv[j] for j in common])   # smallest face containing them
        if u not in face:
            return True
    return False

def peel(removed):
    rem = set(removed)
    alive = set(("v", i) for i in range(nV)) | set(("h", j) for j in range(nH))
    order = []
    progress = True
    while progress:
        progress = False
        for node in sorted(alive):
            kind, k = node
            if kind == "v":
                nb = [j for j in vf[k] if ("h", j) in alive and (k, j) not in rem]
                ok = facets_independent(nb)
            else:
                nb = [i for i in fv[k] if ("v", i) in alive and (i, k) not in rem]
                ok = vertices_independent(nb)
            if ok:
                alive.discard(node); order.append((node, tuple(nb))); progress = True
    return order, alive

order, core = peel(E)
print("P - E: peeled", len(order), "nodes, stuck core:", len(core))
assert not core
build = order[::-1]
dim = sum(5 - len(nb) for _, nb in build)
print("dimension of the tower (homogeneous): sum (5 - #earlier neighbours) =", dim, " = 240 - 140;",
      "modulo the 48 scalings:", dim - 48)
print("numbers of earlier neighbours:", sorted(len(nb) for _, nb in build))
o0, c0 = peel([])
print("without removal: stuck core has", len(c0), "nodes")

# The set E of Proposition 4.8, in the realization with vertices = permutations of (+-1, +-1, 0, 0) and facet
# normals +-e_k, (+-1/2)^4.  That realization is the polar of the one above: its vertex p is the facet
# of this one with normal p, and its facet with normal w is the vertex w of this one.
hq = lambda h: tuple(-h[k] / h[4] for k in range(4))
vidx = {tuple(V[i][:4]): i for i in range(nV)}
hidx = {hq(H[j]): j for j in range(nH)}
h = QQ(1) / 2
E_text = [((-1, 0, -1, 0), (0, 0, -1, 0)), ((-1, 0, -1, 0), (-h, -h, -h, h)),
           ((-1, 0, 0, -1), (-1, 0, 0, 0)), ((-1, 0, 0, -1), (-h, h, -h, -h))]
assert all(sum(a * b for a, b in zip(p, w)) == 1 for p, w in E_text)       # incidences of the realization in the text
E2 = [(vidx[tuple(QQ(x) for x in w)], hidx[tuple(QQ(x) for x in p)]) for p, w in E_text]
order2, core2 = peel(E2)
build2 = order2[::-1]
print("E of Proposition 4.8 (polar labelling):", E2, "; P - E peels:", not core2,
      "; sum (4 - #earlier neighbours) =", sum(4 - len(nb) for _, nb in build2))
assert not core2

# 2. at the regular realization
vecs = {("v", i): V[i] for i in range(nV)}; vecs.update({("h", j): H[j] for j in range(nH)})
for (kind, k), nb in build:
    other = "h" if kind == "v" else "v"
    if nb:
        N = matrix(QQ, [vecs[(other, x)] for x in nb])
        assert N.rank() == len(nb) and (N * vecs[(kind, k)]).is_zero()
print("regular realization: all earlier-neighbour sets independent, point lies on the tower")

# 3. random tower points over GF(p)
p = 1000003
F = GF(p)
rng = random.Random(5)
for trial in range(3):
    pt = {}
    for (kind, k), nb in build:
        other = "h" if kind == "v" else "v"
        if nb:
            N = matrix(F, [pt[(other, x)] for x in nb])
            assert N.rank() == len(nb)
            Kb = N.right_kernel().basis_matrix()
        else:
            Kb = matrix.identity(F, 5)
        pt[(kind, k)] = vector(F, [rng.randrange(p) for _ in range(Kb.nrows())]) * Kb
    assert all(pt[("v", i)] * pt[("h", j)] == 0 for (i, j) in inc if (i, j) not in E)
    print("tower point over GF(%d): f_e =" % p, [int(pt[("v", i)] * pt[("h", j)]) for (i, j) in E])

if "--exhaustive" in sys.argv:
    # peeling is monotone, so only incidences inside the stuck core can help
    def search(removed, k):
        o, c = peel(removed)
        if not c: return removed
        if k == 0: return None
        cand = sorted((i, j) for (i, j) in inc if ("v", i) in c and ("h", j) in c and (i, j) not in removed)
        for e in cand:
            if removed and e < removed[-1]: continue
            r = search(removed + [e], k - 1)
            if r: return r
        return None
    for k in range(int(sys.argv[sys.argv.index("--exhaustive") + 1]) + 1):
        print("k =", k, ":", search([], k), flush=True)
