"""Exact Gale-diagram combinatorics for gale_circuits.py and slack_tangent.py (integers / Fractions only)."""
import itertools, json
from fractions import Fraction as Fr


def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]


def det3(a, b, c):
    return dot(a, cross(b, c))


def sgn(x):
    return (x > 0) - (x < 0)


def rank_rows(rows):
    """rank over Q, Fraction Gauss."""
    M = [[Fr(x) for x in r] for r in rows]
    r = 0
    ncol = len(M[0]) if M else 0
    for c in range(ncol):
        piv = None
        for i in range(r, len(M)):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        for i in range(r+1, len(M)):
            if M[i][c] != 0:
                f = M[i][c]/pv
                M[i] = [x-f*y for x, y in zip(M[i], M[r])]
        r += 1
    return r


def is_gale_of_polytope(G):
    """True iff for every i the vectors G minus g_i positively span R^3
    (equivalently every open half-space contains >= 2 vectors).
    Test: G\\i has rank 3 and no extreme ray n = +-(g_a x g_b) of the dual cone
    {n : n.g_j <= 0 for all j != i} exists."""
    n = len(G)
    for i in range(n):
        rest = [j for j in range(n) if j != i]
        if rank_rows([G[j] for j in rest]) < 3:
            return False, ('rank', i)
        for a, b in itertools.combinations(rest, 2):
            nn = cross(G[a], G[b])
            if nn == (0, 0, 0):
                continue
            for s in (1, -1):
                m = (s*nn[0], s*nn[1], s*nn[2])
                if all(dot(m, G[j]) <= 0 for j in rest):
                    return False, ('halfspace', i, m)
    return True, None


def halfspace_min_count(G):
    """second, different test: min over all 'generic and critical' normals of the number of
    vectors in the open half-space; normals n = +-(g_a x g_b) and their small perturbations are
    covered by counting, for each such n, strictly positive vectors only (closed half-space
    complement); returns the minimum number of vectors strictly on the positive side."""
    n = len(G)
    best = n
    for a, b in itertools.combinations(range(n), 2):
        nn = cross(G[a], G[b])
        if nn == (0, 0, 0):
            continue
        for s in (1, -1):
            m = (s*nn[0], s*nn[1], s*nn[2])
            best = min(best, sum(1 for j in range(n) if dot(m, G[j]) > 0))
    return best


def positive_circuits(G):
    """all positive circuits (minimal positively dependent subsets), with their positive
    integer-proportional dependency (as Fractions).  Sizes 2, 3, 4 in R^3."""
    n = len(G)
    out = []
    # size 2: opposite vectors
    two = set()
    for a, b in itertools.combinations(range(n), 2):
        if cross(G[a], G[b]) == (0, 0, 0) and dot(G[a], G[b]) < 0:
            lam = None
            for k in range(3):
                if G[b][k] != 0:
                    lam = Fr(-G[a][k], G[b][k])
                    break
            out.append(((a, b), (Fr(1), lam)))
            two.add((a, b))
    # size 3: coplanar, pairwise independent, positive dependency
    three = set()
    for a, b, c in itertools.combinations(range(n), 3):
        if det3(G[a], G[b], G[c]) != 0:
            continue
        nab, nbc, nca = cross(G[a], G[b]), cross(G[b], G[c]), cross(G[c], G[a])
        if nab == (0, 0, 0) or nbc == (0, 0, 0) or nca == (0, 0, 0):
            continue
        # dependency: (b x c) a + (c x a) b + (a x b) c = 0 componentwise along the common normal
        k = max(range(3), key=lambda t: abs(nab[t]))
        co = (nbc[k], nca[k], nab[k])
        assert all(co[0]*G[a][t]+co[1]*G[b][t]+co[2]*G[c][t] == 0 for t in range(3))
        s = sgn(co[0])
        if s != 0 and sgn(co[1]) == s and sgn(co[2]) == s:
            out.append(((a, b, c), tuple(Fr(s*x) for x in co)))
            three.add((a, b, c))
    # size 4: every triple independent, dependency of constant sign
    for q in itertools.combinations(range(n), 4):
        a, b, c, d = (G[i] for i in q)
        co = (det3(b, c, d), -det3(a, c, d), det3(a, b, d), -det3(a, b, c))
        if 0 in co:
            continue
        assert all(sum(co[i]*G[q[i]][t] for i in range(4)) == 0 for t in range(3))
        s = sgn(co[0])
        if all(sgn(x) == s for x in co):
            out.append((q, tuple(Fr(s*x) for x in co)))
    # minimality is automatic for the three shapes above (unique dependency, full support),
    # but a size-3/4 set must not contain a smaller positive circuit: impossible because a
    # circuit of the linear matroid has no proper dependent subset.
    return out


def collinear_classes(G):
    """maximal sets of >= 3 indices in a common plane through 0 (as sorted tuples), where
    parallel vectors count as different indices."""
    n = len(G)
    S = set()
    for a, b in itertools.combinations(range(n), 2):
        nn = cross(G[a], G[b])
        if nn == (0, 0, 0):
            continue
        s = tuple(i for i in range(n) if dot(nn, G[i]) == 0)
        if len(s) >= 3:
            S.add(s)
    return sorted(S)


def tie_connected(points, triples):
    """Is the graph on the triples with edges 'share two indices' connected, and does it cover
    all the points?  (This is what makes the triple-determinants generate, locally, the ideal of
    'all points of the line are coplanar'.)"""
    triples = [tuple(t) for t in triples]
    if not triples:
        return False
    seen = {0}
    stack = [0]
    while stack:
        i = stack.pop()
        for j in range(len(triples)):
            if j not in seen and len(set(triples[i]) & set(triples[j])) == 2:
                seen.add(j)
                stack.append(j)
    cov = set()
    for t in triples:
        cov |= set(t)
    return len(seen) == len(triples) and cov == set(points)


def connected(n_or_set, sets):
    idx = list(n_or_set) if not isinstance(n_or_set, int) else list(range(n_or_set))
    par = {i: i for i in idx}

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for s in sets:
        s = list(s)
        for x in s[1:]:
            par[f(x)] = f(s[0])
    return len({f(i) for i in idx}) == 1


def load(path):
    return json.load(open(path))
