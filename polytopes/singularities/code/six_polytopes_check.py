"""Theorem 6.8 (3): slack ideals of P_a, P_b.  Exact.  Independent of six_polytopes.py.
The slack matrix is built directly from the Gale vectors: column of a cofacet C = coefficients of its positive
dependency (this is the slack matrix up to row scaling).  Then
  - rank S = 7, rank S(1),
  - a triangular 7x7 submatrix chosen by a randomized search (seed), a BFS spanning tree from a random root,
  - the 21 bordering 8-minors on the slice {tree variables = 1}; saturation; comparison with the point s;
  - rank of the Jacobian of the 21 minors at s (reducedness without Groebner bases).
    python3 six_polytopes_check.py a|b [seed]
"""
import sys, itertools, random
from sage.all import QQ, GF, matrix, vector, PolynomialRing, Graph

PT = {'a': (0, 0, 1), 'b': (0, 1, -1), 'c': (0, 1, 0), 'd': (1, 0, 0), 'e': (1, 0, 1), 'f': (1, 1, 0), 'g': (1, 1, 1)}
LAB = {'a': ['a+', 'a-', 'b+', 'c+', 'c-', 'd+', 'e+', 'e-', 'f-', 'g+'],
       'b': ['a+', 'b+', 'b-', 'c-', 'd+', 'd-', 'e-', 'f+', 'g+', 'g-']}
which = sys.argv[1]; rnd = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 8)
lab = LAB[which]
G = [vector(QQ, PT[l[0]]) * (1 if l[1] == '+' else -1) for l in lab]
n = 10
# positive circuits: minimal subsets with a strictly positive dependency
circ = []
for k in range(2, 5):          # rank 3: circuits have at most 4 elements
    for S in itertools.combinations(range(n), k):
        if any(set(C) <= set(S) for C, _ in circ):
            continue
        K = matrix(QQ, [G[i] for i in S]).left_kernel()
        if K.dimension() == 1:
            v = K.basis()[0]
            if all(x > 0 for x in v) or all(x < 0 for x in v):
                circ.append((S, [abs(x) for x in v]))
# are these all cofacets?  cofacets = minimal sets S with 0 in relint conv(G_S); a minimal such set is a positive circuit
print(f"P_{which}: positive circuits by size:", {k: sum(1 for C, _ in circ if len(C) == k) for k in (2, 3, 4)}, "total", len(circ))
nf = len(circ)
S0 = matrix(QQ, n, nf, lambda i, j: circ[j][1][circ[j][0].index(i)] if i in circ[j][0] else 0)
S1 = matrix(QQ, n, nf, lambda i, j: 1 if S0[i, j] else 0)
supp = [(i, j) for i in range(n) for j in range(nf) if S0[i, j]]
print("rank S =", S0.rank(), "(d+1 = 7); non-zero entries:", len(supp), "; rank S(1) over QQ:", S1.rank(),
      "; mod 2, 3, 5:", [S1.change_ring(GF(p)).rank() for p in (2, 3, 5)])
# f-vector check via facets = complements: number of facets
print("facets:", nf, "; vertex-facet incidences:", n * nf - len(supp), "; NG - d(d+2) =", 6 * (n + nf) - (n * nf - len(supp)) - 48)

# triangular 7x7 submatrix (randomized order)
rows_order = list(range(n)); cols_order = list(range(nf)); rnd.shuffle(rows_order); rnd.shuffle(cols_order)


def search(rows, cs):
    if len(rows) == 7:
        return rows, cs
    for j in cols_order:
        if j in cs or any(S0[r, j] for r in rows):
            continue
        for i in rows_order:
            if i in rows or not S0[i, j]:
                continue
            res = search(rows + [i], cs + [j])
            if res:
                return res
    return None


rows, cs = search([], [])
# spanning tree of the non-incidence graph by BFS from a random root
NI = Graph([(('r', i), ('c', j)) for i, j in supp])
assert NI.is_connected() and NI.order() == n + nf
root = ('r', rnd.randrange(n))
scale = {root: QQ(1)}; tree = set(); queue = [root]
while queue:
    u = queue.pop(0)
    nb = NI.neighbors(u); rnd.shuffle(nb)
    for w in nb:
        if w not in scale:
            r, c = (u, w) if u[0] == 'r' else (w, u)
            scale[w] = 1 / (scale[u] * S0[r[1], c[1]]); tree.add((r[1], c[1])); queue.append(w)
Sn = matrix(QQ, n, nf, lambda i, j: scale[('r', i)] * scale[('c', j)] * S0[i, j])
free = [e for e in supp if e not in tree]
print("tree edges:", len(tree), "; free entries:", len(free), "; values of the scaled slack matrix on them:", sorted(Sn[e] for e in free))
R = PolynomialRing(QQ, ['x%d_%d' % e for e in free], order='degrevlex')
var = dict(zip(free, R.gens()))
X = matrix(R, n, nf, lambda i, j: var.get((i, j), R(1) if (i, j) in tree else R(0)))
mono = X.matrix_from_rows_and_columns(rows, cs).det()
print("triangular minor rows", rows, "cols", cs, "; it is a monomial:", len(mono.monomials()) == 1)
gens = [X.matrix_from_rows_and_columns(rows + [i], cs + [j]).det() for i in range(n) if i not in rows for j in range(nf) if j not in cs]
pt = {var[e]: Sn[e] for e in free}
print("bordering minors:", len(gens), "; all vanish at s:", all(h.subs(pt) == 0 for h in gens))
Jac = matrix(QQ, [[h.derivative(x).subs(pt) for x in R.gens()] for h in gens])
print("rank of the Jacobian of the 21 minors at s:", Jac.rank(), "of", len(free), " (full rank: the slice scheme is a reduced point at s)", flush=True)
I = R.ideal(gens)
for x in R.gens():
    I, _ = I.saturation(x)
target = R.ideal([var[e] - Sn[e] for e in free])
print("saturation of the slice ideal w.r.t. all variables == maximal ideal of s:", I == target, flush=True)
# pure difference? the point (1,...,1) of the slice:
one = {x: QQ(1) for x in R.gens()}
print("S(1) on the variety of the slice ideal:", all(h.subs(one) == 0 for h in gens), " (False => I_P is not pure difference binomial)")
