"""Library: combinatorial d-polytopes given by their vertex-facet incidences.

A polytope is a pair (n, F): the vertices are 0, ..., n-1, and F is a sorted tuple of integers, one for
every facet; bit v of the integer is set if the vertex v lies in the facet.  The words are those of the
text: section, side, piece, gluing, vertex condition, removal move.
"""
from functools import lru_cache
from itertools import combinations
from math import factorial


def bits(x):
    out = []
    while x:
        low = x & -x
        out.append(low.bit_length() - 1)
        x ^= low
    return out


def size(x):
    return bin(x).count("1")


def mask(vertices):
    return sum(1 << v for v in vertices)


def relabel(vertices, sets):
    pos = {v: i for i, v in enumerate(vertices)}
    return len(vertices), tuple(sorted(mask(pos[v] for v in bits(s)) for s in sets))


def dual(P):
    """polar, with vertex j = facet F[j]; the facets are in the order of the vertices of P (not sorted)"""
    n, F = P
    return len(F), tuple(mask(j for j, f in enumerate(F) if f >> v & 1) for v in range(n))


def polar(P):
    n, F = dual(P)
    return n, tuple(sorted(F))


def lam(P, d):
    return P[0] + len(P[1]) - 2 * (d + 1)


# ---- canonical form and number of automorphisms

def _refine(n, stars, facets, colour):
    while True:
        keys = [tuple(sorted(colour[v] for v in f)) for f in facets]
        rank = {k: i for i, k in enumerate(sorted(set(keys)))}
        fc = [rank[k] for k in keys]
        keys = [(colour[v], tuple(sorted(fc[f] for f in stars[v]))) for v in range(n)]
        rank = {k: i for i, k in enumerate(sorted(set(keys)))}
        new = [rank[k] for k in keys]
        if len(rank) == len(set(colour)):
            return new
        colour = new


def _search(n, stars, facets, colour):
    """smallest form over all leaves of the refinement tree, and the number of leaves with this form.
    Two leaves have the same form if and only if an automorphism maps one to the other."""
    colour = _refine(n, stars, facets, colour)
    cells = {}
    for v, c in enumerate(colour):
        cells.setdefault(c, []).append(v)
    big = [c for c in cells if len(cells[c]) > 1]
    if not big:
        return tuple(sorted(mask(colour[v] for v in f) for f in facets)), 1
    c = min(big, key=lambda c: (len(cells[c]), c))
    best, count = None, 0
    for v in cells[c]:
        new = [2 * x for x in colour]
        new[v] -= 1
        form, k = _search(n, stars, facets, new)
        if best is None or form < best:
            best, count = form, k
        elif form == best:
            count += k
    return best, count


def strip_apexes(P):
    n, F = P
    apexes = 0
    while n > 1:
        a = next((v for v in range(n) if sum(f >> v & 1 for f in F) == len(F) - 1), None)
        if a is None:
            break
        n, F = relabel([v for v in range(n) if v != a], {f & ~(1 << a) for f in F if f >> a & 1})
        apexes += 1
    return apexes, n, F


@lru_cache(None)
def _canon(P):
    apexes, n, F = strip_apexes(P)
    if n <= 1:                                              # a simplex
        return (apexes, n, ()), factorial(apexes + 1)
    facets = [bits(f) for f in F]
    stars = [[j for j, f in enumerate(F) if f >> v & 1] for v in range(n)]
    form, count = _search(n, stars, facets, [0] * n)
    return (apexes, n, form), factorial(apexes) * count


def canon(P):
    return _canon(P)[0]


def automorphisms(P):
    """order of the automorphism group of the face lattice"""
    return _canon(P)[1]


# ---- faces, sections, pieces

def closure(P, s):
    """smallest face that contains the vertex set s"""
    x = (1 << P[0]) - 1
    for f in P[1]:
        if f & s == s:
            x &= f
    return x


@lru_cache(None)
def graph(P):
    adj = [0] * P[0]
    for a, b in combinations(range(P[0]), 2):
        if closure(P, 1 << a | 1 << b) == 1 << a | 1 << b:
            adj[a] |= 1 << b
            adj[b] |= 1 << a
    return adj


@lru_cache(None)
def sections(P, d):
    """list of (Sigma, m(Sigma), side, side), the sets as masks; found from the definition"""
    n, F = P
    stars = dual(P)[1]
    adj, out, full = graph(P), [], (1 << len(F)) - 1

    def extend(chosen, common, start):
        # common: facets through all chosen vertices
        if len(chosen) == d:
            if common:
                return
            m = 0
            for o in chosen:
                y = full
                for v in chosen:
                    if v != o:
                        y &= stars[v]
                if not y:
                    return
                m += y & (y - 1) == 0
            s = mask(chosen)
            out.append((s, m) + sides(P, s))
            return
        for v in range(start, n):
            c = common & stars[v]
            if c or len(chosen) == d - 1:
                extend(chosen + [v], c, v + 1)

    extend([], full, 0)
    return out


def sides(P, s):
    """the two components of the graph without the section s"""
    adj, rest, comp = graph(P), ((1 << P[0]) - 1) & ~s, []
    while rest:
        c = rest & -rest
        while True:
            e = c
            for v in bits(c):
                e |= adj[v]
            e &= ~s
            if e == c:
                break
            c = e
        comp.append(c)
        rest &= ~c
    assert len(comp) == 2, (P, s, comp)
    return tuple(comp)


def cross(A, B):
    return bool(A[0] & B[2]) and bool(A[0] & B[3])


def pieces(P, family):
    """pieces (vertex mask, facet masks) of P at a family of pairwise non-crossing sections"""
    parts = [(1 << P[0]) - 1]
    for s, _, a, b in family:
        new = []
        for p in parts:
            new += [p & ~a, p & ~b] if s & ~p == 0 and p & a and p & b else [p]
        parts = new
    out = []
    for p in parts:
        sets = {f & p for f in P[1]} | {A[0] for A in family if A[0] & ~p == 0}
        out.append((p, [h for h in sets if not any(h != k and h & ~k == 0 for k in sets)]))
    return out


# ---- examples

def simplex(d):
    full = (1 << d + 1) - 1
    return d + 1, tuple(sorted(full & ~(1 << i) for i in range(d + 1)))


def product(P, Q):
    n, F = P
    k, G = Q
    sets = [mask(a * k + b for a in bits(f) for b in range(k)) for f in F]
    sets += [mask(a * k + b for a in range(n) for b in bits(g)) for g in G]
    return n * k, tuple(sorted(sets))


def pyramid(P, times=1):
    for _ in range(times):
        n, F = P
        P = n + 1, tuple(sorted([(1 << n) - 1] + [f | 1 << n for f in F]))
    return P


def hypersimplex(m):
    V = list(combinations(range(m), 2))
    sets = [mask(i for i, v in enumerate(V) if k in v) for k in range(m)]
    sets += [mask(i for i, v in enumerate(V) if k not in v) for k in range(m)]
    return len(V), tuple(sorted(sets))


def cyclic(n, d):
    F = [S for S in combinations(range(n), d)
         if all(sum(a < s < b for s in S) % 2 == 0 for a, b in combinations([v for v in range(n) if v not in S], 2))]
    return n, tuple(sorted(mask(S) for S in F))


SEGMENT = (2, (1, 2))
CUBE = product(product(SEGMENT, SEGMENT), SEGMENT)
OCTAHEDRON = polar(CUBE)


# ---- gluings

def glue(P, Q, d, t1, t2, image, M):
    """Gluing of P at the simplex facet t1 and Q at the simplex facet t2.  image: the vertices of t1 in the
    order of the vertices of t2 to which they are identified; M: the vertices of t1 whose opposite ridges are
    united.  Returns None if the vertex condition fails."""
    n, F = P
    k, G = Q
    name = dict(zip(bits(t2), image))
    back = {x: y for y, x in name.items()}
    for v in range(k):
        if v not in name:
            name[v] = n
            n += 1
    if len(M) >= d - 1:
        for p in image:
            if (all(q in M for q in image if q != p) and sum(f >> p & 1 for f in F) == d
                    and sum(g >> back[p] & 1 for g in G) == d):
                return None
    F1 = {f for f in F if f != t1}
    G1 = {mask(name[v] for v in bits(g)) for g in G if g != t2}
    new = []
    for o in M:
        ridge = t1 & ~(1 << o)
        (f,), (g,) = [x for x in F1 if x & ridge == ridge], [x for x in G1 if x & ridge == ridge]
        F1.discard(f)
        G1.discard(g)
        new.append(f | g)
    return n, tuple(sorted(new + list(F1) + list(G1)))


def random_gluing(P, Q, d, rng, weights):
    """weights[m]: weight of m = |M|"""
    s1 = [f for f in P[1] if size(f) == d]
    s2 = [g for g in Q[1] if size(g) == d]
    if not s1 or not s2:
        return None
    t1, t2 = rng.choice(s1), rng.choice(s2)
    image = bits(t1)
    rng.shuffle(image)
    M = rng.sample(image, rng.choices(range(d + 1), weights)[0])
    return glue(P, Q, d, t1, t2, image, M)


def elementary_seeds(d):
    S = [simplex(d)] * 6 + [pyramid(OCTAHEDRON, d - 3), pyramid(CUBE, d - 3), product(simplex(d - 1), SEGMENT)]
    for m in range(5, d + 2):
        H = pyramid(hypersimplex(m), d + 1 - m)
        S += [H, polar(H)]
    return S


def random_types(d, rng, number, weights, elementary=True, largest=17):
    """the seeds and then different random gluings of them, `number` types in all"""
    S = elementary_seeds(d)
    if not elementary:
        S += [cyclic(d + 2, d), cyclic(d + 3, d), polar(cyclic(d + 3, d)),
              product(simplex(2), simplex(d - 2)), polar(product(simplex(2), simplex(d - 2)))]
    S = [P for P in S if max(P[0], len(P[1])) <= max(largest, 2 * d + 2, d * (d + 1) // 2)]
    pool, seen = list(S), set()
    for P in S:
        c = canon(P)
        if c not in seen:
            seen.add(c)
            yield P
    while len(seen) < number:
        P, Q = rng.choice(pool), rng.choice(S if rng.random() < .7 else pool)
        if rng.random() < .5:
            P = polar(P)
        if rng.random() < .3:
            Q = polar(Q)
        R = random_gluing(P, Q, d, rng, weights)
        if R is None or max(R[0], len(R[1])) > largest:
            continue
        c = canon(R)
        if c in seen:
            continue
        seen.add(c)
        if len(pool) < 400:
            pool.append(R)
        else:
            pool[rng.randrange(len(S), 400)] = R
        yield R
