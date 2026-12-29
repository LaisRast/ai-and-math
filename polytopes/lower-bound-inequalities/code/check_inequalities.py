"""Checks Computation 8.2 and Table 1: Theorem 1.5 for all m and k, the equality cases, Lemma 2.9,
Proposition 6.1 with k = 2 and Proposition 6.2 on 31 polytopes of dimensions 4 to 7. Plain Python 3, exact.
Usage: python3 check_inequalities.py [dimensions]"""
import sys
from lattices import *

binom = lambda n, k: comb(n, k) if 0 <= k <= n else 0
at = lambda p, i: p[i] if i < len(p) else 0
S, sq, pent, D52, D63 = simplex, polygon(4), polygon(5), hypersimplex(5, 2), hypersimplex(6, 3)
LIST = {
 4: [('Delta(5,2)', D52), ('4-cube', product(sq, sq)), ('pentagon x pentagon', product(pent, pent)), ('prism over square pyramid', prism(pyramid(sq)))],
 5: [('D2 x D3', product(S(2), S(3))), ('polar of D2 x D3', polar(product(S(2), S(3)))), ('square * square', join(sq, sq)), ('Delta(6,3)', D63), ('polar of Delta(6,3)', polar(D63)),
     ('Delta(6,2)', hypersimplex(6, 2)), ('5-cube', prism(product(sq, sq))), ('prism over Delta(5,2)', prism(D52)), ('bipyramid over Delta(5,2)', bipyramid(D52))],
 6: [('D3 x D3', product(S(3), S(3))), ('D3 + D3', free_sum(S(3), S(3))), ('Delta(7,2)', hypersimplex(7, 2)), ('Delta(7,3)', hypersimplex(7, 3)), ('polar of Delta(7,3)', polar(hypersimplex(7, 3))),
     ('octahedron * square', join(polar(prism(sq)), sq)), ('pentagon^3', product(product(pent, pent), pent)), ('Delta(5,2) x square', product(D52, sq)), ('polar of Delta(5,2) x triangle', polar(product(D52, S(2)))),
     ('pyramid over Delta(6,3)', pyramid(D63)), ('pyramid over square * square', pyramid(join(sq, sq))), ('bipyramid over square * square', bipyramid(join(sq, sq))), ('2-fold pyramid over Delta(5,2)', pyramid(pyramid(D52)))],
 7: [('D3 x D4', product(S(3), S(4))), ('prism over D3 x D3', prism(product(S(3), S(3)))), ('Delta(8,4)', hypersimplex(8, 4)), ('bipyramid over D3 x D3', bipyramid(product(S(3), S(3)))), ('pyramid over D3 x D3', pyramid(product(S(3), S(3))))]}


def excess(P, g, m, k):
    d, gP, n = P.d, g[P.full], len(P.by[0])
    lhs = sum(binom(a, r) * at(g[F], a) for a in range(m + 1) for r in range(a + 1) if k + r < d for F in P.by[k + r])
    return lhs - sum(at(gP, a) * (binom(d - a + 1, k + 1 - a) - binom(a, d - k)) for a in range(min(m, d // 2) + 1))


def check(name, T):
    P = Lattice(*T); d = P.d; g = toric(P); gP = g[P.full]
    E = [[excess(P, g, m, k) for k in range(d)] for m in range(d // 2 + 1)]
    assert min(map(min, E)) >= 0 and not any(E[d // 2])     # inequalities; equality for m >= d/2
    psi = E[1]
    assert all((x == 0) == (gP[2] == 0) for x in psi[1:])   # equality for one k >= 1 only for elementary polytopes
    for m in range(1, d // 2):                              # the same for larger m and k >= m
        assert all((x == 0) == (gP[m + 1] == 0) for x in E[m][m:])
    facets = 0
    for F in P.by[d - 1]:                                   # Lemma 2.9
        n = sum(v & F == v for v in P.by[0]); R = [x for x in P.by[d - 2] if x & F == x]
        facets += len(R) + sum(at(g[x], 1) for x in R) - ((d - 2) * n - d * (d - 3))
    assert 2 * psi[d - 2] == d * psi[d - 1] + facets
    if d >= 5:
        v = sum(at(toric(P, x)[P.full], 2) for x in P.by[0]); R = sum(at(g[x], 1) * at(toric(P, x)[P.full], 1) for x in P.by[2] if at(g[x], 1))
        assert 3 * at(gP, 3) + (d - 1) * gP[2] == v + 2 * R + 3 * sum(g[x][2] for x in P.by[4])
        assert 3 * psi[2] == 2 * (d - 1) * gP[2] + v + 2 * R
    print('d=%d %-32s g=%s Psi_1..=%s' % (d, name, gP, psi[1:]), *['m=%d, k>=%d: %s' % (m, m, E[m][m:]) for m in range(2, d // 2)], flush=True)


if __name__ == '__main__':
    dims = [int(x) for x in sys.argv[1:]] or [4, 5, 6, 7]
    for d in dims:
        for name, T in LIST[d]: check(name, T)
    print(sum(len(LIST[d]) for d in dims), 'polytopes, all checks passed')
