"""Reduction to the simplex by removal moves, light elements, and flag-peelability, for random elementary types.

  python3 moves_and_peeling.py D SEED NUMBER
  python3 moves_and_peeling.py list             all elementary 4-polytopes with at most nine vertices

For every type P: a breadth-first search over flips finds a polytope with a removal move with q >= 1; this is
repeated until the simplex is reached.  For every simplex facet of P there is a light element far from it.  The
graph of the incidences is emptied greedily, one node with flag-independent remaining neighbours at a time.  (Subsets
of flag-independent sets are flag-independent, so the greedy method finds an order whenever there is one.)
"""
import random
import sys
from collections import Counter

from elementary_types import read
from polytopes import bits, canon, closure, dual, graph, lam, polar, random_types, size

COUNT = Counter()


def moves(P, d):
    """(q, result) for all removal moves of type I"""
    n, F = P
    for v, star in enumerate(dual(P)[1]):
        if size(star) != d:
            continue
        at = [F[j] for j in bits(star)]
        N = graph(P)[v]
        assert size(N) == d
        q = sum(size(f) == d for f in at)
        sets = [f for f in F if not f >> v & 1] + [f & ~(1 << v) for f in at if size(f) > d] + [N]
        low = (1 << v) - 1
        yield q, (n - 1, tuple(sorted(f & low | (f & ~low) >> 1 for f in sets)))


def all_moves(P, d):
    yield from moves(P, d)
    for q, R in moves(polar(P), d):
        yield q, polar(R)


def reduce(P, d):
    while P[0] > d + 1:
        level, seen, down, depth = [P], {canon(P)}, None, 0
        while down is None:
            assert level, P
            new = []
            for R in level:
                for q, T in all_moves(R, d):
                    assert lam(T, d) == lam(R, d) - q
                    if q:
                        down = T
                        break
                    if canon(T) not in seen:
                        seen.add(canon(T))
                        new.append(T)
                if down:
                    break
            depth += down is None
            level = new
        COUNT["largest number of flips before a move with q >= 1"] = max(
            COUNT["largest number of flips before a move with q >= 1"], depth)
        COUNT["moves with q >= 1"] += 1
        P = down


def light(P, d):
    """for every simplex facet T there is a light element far from T"""
    simple = [v for v, star in enumerate(dual(P)[1]) if size(star) == d]
    small = [f for f in P[1] if size(f) == d]
    for T in small:
        assert any(not T >> v & 1 for v in simple) or any(f != T and size(f & T) < d - 1 for f in small), P
        COUNT["pairs (type, simplex facet) with a far light element"] += 1


def independent(P, s, memo):
    """flag-independent set s of vertices of a facet"""
    while size(s) > 3:
        for v in bits(s):
            rest = s & ~(1 << v)
            if rest not in memo:
                memo[rest] = closure(P, rest)
            if not memo[rest] >> v & 1:
                s = rest
                break
        else:
            return False
    return True


def peel(P):
    Q = dual(P)
    side, memo = (P, Q), ({}, {})
    # nodes (0, v): vertices, neighbours are facets, that is, vertices of Q; nodes (1, f): facets
    left = [(1 << P[0]) - 1, (1 << Q[0]) - 1]
    while left[0] | left[1]:
        for i in (0, 1):
            node = next((x for x in bits(left[i])
                         if independent(side[1 - i], side[1 - i][1][x] & left[1 - i], memo[1 - i])), None)
            if node is not None:
                left[i] &= ~(1 << node)
                break
        else:
            return False
    return True


if __name__ == "__main__":
    use_list = sys.argv[1] == "list"                     # the list of elementary_types.py
    d, seed, number = (4, 0, 0) if use_list else map(int, sys.argv[1:4])
    biggest = 0
    for P in read() if use_list else random_types(d, random.Random(seed), number, [2] * d + [3]):
        COUNT["types"] += 1
        biggest = max(biggest, lam(P, d))
        for R in (P, polar(P)):
            light(R, d)
        assert peel(P), P
        reduce(P, d)
    for k in sorted(COUNT):
        print("  ", k + ":", COUNT[k])
    print("   largest lambda:", biggest)
    print("no statement failed")
