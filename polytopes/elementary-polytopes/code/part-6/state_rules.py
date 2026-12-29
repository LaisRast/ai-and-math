"""Random tests of the rules for the states. Usage: state_rules.py [seconds] [seed]

A step glues random parts Q_F to some simplex facets F of a block B, with random merged ridges, and leaves one simplex facet T
free. The program glues the facet lists and compares with the lemmas of the text: whether all gluings are possible, which sets
in the seams are lost, and the state at T, that is, the sets D of T for which T - D lies in only |D| + 1 facets.
Blocks: the simplex for d = 5 and d = 6 (for d = 6 this contains the lemmas for the 3-simplicial polytopes); hs(6), pyr(hs(5))
and pyr^2(K) for d = 5, where K is the octahedron, a bipyramid over a pentagon or a hexagon, or the square antiprism.
Vertices of B are numbers, sets are bit masks; `state[F]` is the state of Q_F as a set of masks D, a subset of F.
"""

import random
import sys
import time
from collections import Counter

from gluing import *

seconds = float(sys.argv[1]) if len(sys.argv) > 1 else 20
random.seed(int(sys.argv[2]) if len(sys.argv) > 2 else 1)


def subsets(s):
    x = s
    while x:
        yield x
        x = (x - 1) & s


def state_at(facets, T):
    return {D for D in subsets(T) if D != T and count(facets, T ^ D) == D.bit_count() + 1}


# ------------------------------------------------------------ the rules: possible, lost sets, state
def rule_simplex(B, T, state, black, d):
    """Black pairs {j, x}: the ridge B - {j, x} is merged."""
    v = B ^ T
    J = mask(b for F in state for b in bits(B ^ F))
    pairs = {B ^ r for r in black}
    part = {B ^ F: S for F, S in state.items()}

    def critical(D):
        js = [1 << j for j in bits(D & J)]
        inside = [1 << a | 1 << b for a, b in combinations(bits(D), 2) if (1 << a | 1 << b) & J]
        return len(js) in (1, 2) and all(p in pairs for p in inside) and all(D ^ j in part[j] for j in js)

    lost = {B ^ D for D in subsets(T) if 3 <= D.bit_count() < d and critical(D)}
    new = {1 << x for x in bits(T)} | {D for D in subsets(T & ~J) if D != T}
    for j, S in part.items():
        for X in subsets(T & ~J):
            if all(j | 1 << x in pairs for x in bits(X)) and X | v in S:
                new.add(j | X)
    return not critical(T), lost, new


def merged_at(F, black):
    return mask(x for x in bits(F) if F ^ (1 << x) in black)


def rule_hypersimplex(B, T, state, black, d):
    seams = list(state)
    A = {F: merged_at(F, black) for F in seams}

    def presses(F, x):
        return (F ^ x) & ~A[F] == 0 and F ^ x in state[F]

    possible = not any(presses(F, F & G) and presses(G, F & G) for F, G in combinations(seams, 2))
    lost = {F ^ D for F in seams for D in subsets(A[F]) if D.bit_count() in (2, 3) and D in state[F]}
    new = {D for D in subsets(T) if D.bit_count() <= 3} | {T ^ T & F for F in seams if presses(F, F & T)}
    return possible, lost, new


def rule_pyramid_hypersimplex(B, T, state, black, d):
    seams = list(state)
    A = {F: merged_at(F, black) for F in seams}
    apex = T
    for F in simplex_facets[B]:
        apex &= F

    def presses(F, G, with_apex):
        D = F & ~G | (apex if with_apex else 0)
        return D & ~A[F] == 0 and D in state[F]

    pairs = list(combinations(seams, 2))
    possible = not any(presses(F, G, True) and presses(G, F, True) for F, G in pairs)
    lost = {F & G for F, G in pairs if presses(F, G, False) and presses(G, F, False)}
    for F in seams:
        for D in subsets(A[F]):
            if D in state[F] and (D.bit_count() == 2 or D.bit_count() == 3 and D & apex):
                lost.add(F ^ D)
    new = {D for D in subsets(T) if D.bit_count() <= 2 or D.bit_count() == 3 and D & apex}
    for F in seams:
        new |= {T & ~F | (apex if a else 0) for a in (False, True) if presses(F, T, a)}
    return possible, lost, new


def rule_double_pyramid(B, T, state, black, d):
    E = B & ~solid[B][1]
    K = solid[B][0]
    degree = {v: count(K, 1 << v) for v in bits(vertex_set(K))}
    seams = {F & ~E: F for F in state}
    A = {F: merged_at(G, black) & E for F, G in seams.items()}
    edges = {f & g for f, g in combinations(K, 2) if (f & g).bit_count() == 2}
    dark = {e for e in edges if E | e in black}
    parts_of_E = [0, *subsets(E)]

    def profile(F, x):
        return {X for X in parts_of_E if X & ~A[F] == 0 and X | F ^ x in state[seams[F]]}

    possible, lost = True, set()
    for e in dark:
        common = set.intersection(*(profile(F, e) for F in seams if F & e == e))
        lost |= {E ^ X | e for X in common if X}
    for v in degree:
        at = [F for F in seams if F >> v & 1]
        if degree[v] == 4 and len(at) == 2 and at[0] & at[1] == 1 << v and sum(e >> v & 1 for e in dark) == 4:
            for X in profile(at[0], 1 << v) & profile(at[1], 1 << v):
                if X == E:
                    possible = False
                else:
                    lost.add(E ^ X | 1 << v)
    lost |= {F for F, G in seams.items() if A[F] == E and E in state[G]}
    root = T & ~E
    new = {1 << x for x in bits(T)} | {E}
    for e in edges:
        if e & root == e:
            (other,) = [f for f in K if f & e == e and f != root]
            allowed = profile(other, e) if other in seams else parts_of_E
            new |= {X | root ^ e for X in allowed}
    for v in bits(root):
        at = [F for F in seams if F >> v & 1]
        if degree[v] == 4 and len(at) == 1 and at[0] & root == 1 << v:
            if all(e in dark for e in edges if e & at[0] == e and e >> v & 1):
                new |= {X | root ^ (1 << v) for X in profile(at[0], 1 << v)}
    return possible, lost, new


# ------------------------------------------------------------ blocks and random parts
def bipyramid(k):
    return [mask((i, (i + 1) % k, k + e)) for i in range(k) for e in (0, 1)]


antiprism = [mask(range(4)), mask(range(4, 8))]
for i in range(4):
    antiprism += [mask((i, (i + 1) % 4, 4 + i)), mask((4 + i, 4 + (i + 1) % 4, (i + 1) % 4))]

simplex_facets, solid = {}, {}
BLOCKS = [("simplex, d = 5", simplex(5), 5, rule_simplex), ("simplex, d = 6", simplex(6), 6, rule_simplex)]
BLOCKS += [("hs(6)", hypersimplex(6), 5, rule_hypersimplex)]
BLOCKS += [("pyr(hs(5))", pyramid(hypersimplex(5)), 5, rule_pyramid_hypersimplex)]
for name, K in [
    ("octahedron", bipyramid(4)),
    ("bipyramid 5", bipyramid(5)),
    ("bipyramid 6", bipyramid(6)),
    ("antiprism", antiprism),
]:
    BLOCKS.append(("pyr^2 of " + name, pyramid(pyramid(K)), 5, rule_double_pyramid))


def random_part(d):
    """Glue simplices around one facet; many ridges are merged."""
    P = simplex(d)
    for _ in range(random.choice((0, 0, 1, 2, 4, 7))):
        F = random.choice([f for f in P if f.bit_count() == d])
        Q = glue_simplex(P, F, mask(x for x in bits(F) if random.random() < 0.6), d)
        P = Q or P
    return P, random.choice([f for f in P if f.bit_count() == d])


tested, impossible, with_lost, states = Counter(), Counter(), Counter(), {b[0]: set() for b in BLOCKS}
end = time.time() + seconds
while time.time() < end:
    name, facets, d, rule = random.choice(BLOCKS)
    B = vertex_set(facets)
    candidates = simplex_facets[B] = [f for f in facets if f.bit_count() == d]
    if rule is rule_double_pyramid:
        base = B & ((1 << B.bit_length() - 2) - 1)
        E = B ^ base
        solid[B] = ([f & base for f in facets if f & E == E], base)
    T = random.choice(candidates)
    others = [f for f in candidates if f != T]
    if rule is rule_double_pyramid and random.random() < 0.5:  # opposite seams are rare otherwise
        others = [f for f in others if (f & T).bit_count() == 3] or others
    seams = random.sample(others, random.randint(1, min(len(others), 6)))
    density = random.choice((0.5, 0.8, 0.95, 1))
    ridges = {F ^ (1 << x) for F in seams for x in bits(F) if not (F ^ (1 << x)) & ~T == 0}
    black = {r for r in ridges if random.random() < density}
    P, state, free = facets, {}, B.bit_length()
    for i, F in enumerate(seams):
        Q, S = random_part(d)
        image = dict(zip(random.sample(bits(S), d), bits(F)))
        for v in bits(vertex_set(Q) & ~S):
            image[v] = free
            free += 1
        Q = relabel(Q, image)
        state[F] = state_at(Q, F)
        now = mask(
            x for x in bits(F) if F ^ (1 << x) in black and not any(G & (F ^ (1 << x)) == F ^ (1 << x) for G in seams[i + 1 :])
        )
        if P is not None:
            P = glue(P, Q, F, now, d)
    possible, lost, new = rule(B, T, state, black, d)
    tested[name] += 1
    assert possible == (P is not None), name
    if P is None:
        impossible[name] += 1
        continue
    truth = {s for F in seams for s in subsets(F) if s.bit_count() <= d - 2 and not is_face(P, s)}
    assert truth == lost, name
    assert T in P and state_at(P, T) == new, name
    with_lost[name] += bool(lost)
    states[name].add(frozenset(new))
for b in BLOCKS:
    n = b[0]
    print(
        f"{n}: {tested[n]} steps, {impossible[n]} not possible, {with_lost[n]} with lost sets, {len(states[n])} labelled states"
    )
print("no difference")
