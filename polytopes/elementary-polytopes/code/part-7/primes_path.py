"""
primes_path.py -- p7-prop-polygon, the cases k = 4, 5, 6: a shortest sequence of removal moves
(and splittings of connected sums, keeping the summand with g_2 > 0) from S_K = (K-gon) (+)
triangle to S_{K-1}, by breadth-first search up to isomorphism.

  python3 primes_path.py K [MAXDEPTH=12]

Output: the number of types met at each depth, then the sequence: (kind, node, q) -> (f_0, f_3,
facet sizes, vertex degrees) and the facets.
Expected output: the search stops at `depth 9 states 108` for K = 4, at `depth 11 states 573`
for K = 5 and at `depth 11 states 1660` for K = 6; so 9, 11 and 11 moves (no splitting is used).
Runtime: 2, 6 and 15 seconds.  No data needed.
"""
import itertools
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from primes_decompose import relabel, moves, canon, conn_sum, split, dual, g2  # noqa: E402


def fs(k):
    b = [k, k + 1, k + 2]
    return (tuple(range(k + 3)),
            tuple(frozenset({i, (i + 1) % k, s, t}) for i in range(k) for s, t in itertools.combinations(b, 2)))


def sig(S):
    deg = Counter(v for F in S[1] for v in F)
    return (len(S[0]), len(S[1]), sorted(Counter(len(F) for F in S[1]).items()), sorted(Counter(deg.values()).items()))


def nbrs(S):
    for m in moves(S):
        yield (m[0], m[1], m[3]), relabel(m[2])
    T = conn_sum(S)
    if T is not None:
        for X in split(S, T):
            if g2(X) > 0:
                yield ("sum", tuple(sorted(T)), 0), X
    D = relabel(dual(S))
    T = conn_sum(D)
    if T is not None:
        for X in split(D, T):
            if g2(X) > 0:
                yield ("sum*", tuple(sorted(T)), 0), relabel(dual(X))


if __name__ == "__main__":
    k = int(sys.argv[1])
    maxd = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    start, goal = relabel(fs(k)), canon(relabel(fs(k - 1)))
    par = {canon(start): None}
    store = {canon(start): start}
    fr = [canon(start)]
    d = 0
    found = None
    while fr and found is None and d < maxd:
        d += 1
        nx = []
        for c in fr:
            for lab, Y in nbrs(store[c]):
                cy = canon(Y)
                if cy in par:
                    continue
                par[cy] = (c, lab)
                store[cy] = Y
                if cy == goal:
                    found = cy
                    break
                nx.append(cy)
            if found:
                break
        fr = nx
        print("depth", d, "states", len(par), flush=True)
    if not found:
        print("not found within depth", maxd)
        sys.exit()
    path = []
    c = found
    while par[c] is not None:
        path.append((par[c][1], store[c]))
        c = par[c][0]
    print("start", sig(start), sorted(sorted(F) for F in start[1]))
    for lab, Y in reversed(path):
        print(lab, "->", sig(Y), sorted(sorted(F) for F in Y[1]))
