"""Computation 8.1. Checks the identities of the text for all polytopes of dimension at most 9: both sides are compared as linear
functionals of the flag numbers (plain Python 3, exact). Checked: Lemmas 2.4 to 2.6 and formula (2.7),
Lemma 2.9, Proposition 6.1 with k = 2, Propositions 6.2 and 6.3, inequality (6.2) as a case of Theorem 1.5."""
from flag_functionals import *

zero = lambda A: not any(A)
c = lambda d, a, k: binom(d - a + 1, k + 1 - a) - binom(a, d - k)
for d in range(2, 10):
    for i in range(d + 1): assert h(d, i) == h(d, d - i)                          # symmetry of h
    if d >= 4: assert g(d, 2) == add((1, flag(d, 1)), (1, face_sum(d, 1, 2)), (-d, flag(d, 0)), (comb(d + 1, 2), one(d)))
    for k in range(d):
        assert zero(excess(d, d // 2, k))                                         # equality for large m
        assert excess(d, 1, k) == psi(d, k) if d >= 2 else True                   # m = 1 is Kalai's inequality
        T = [(c(d, a, k), g(d, a)) for a in range(2, d // 2 + 1)] + [(-binom(a, r), face_sum(d, a, k + r)) for a in range(2, d // 2 + 1) for r in range(a + 1)]
        assert zero(psi(d, k)) if not T else psi(d, k) == add(*T)
    if d >= 3: assert add((2, psi(d, d - 2)), (-d, psi(d, d - 1))) == conv(d - 1, psi(d - 1, d - 2), 0, one(0))
    if d >= 5:
        v, R, G4 = conv(0, one(0), d - 1, g(d - 1, 2)), conv(2, g(2, 1), d - 3, g(d - 3, 1)), face_sum(d, 2, 4)
        assert add((3, g(d, 3)), (d - 1, g(d, 2))) == add((1, v), (2, R), (3, G4))
        assert add((3, psi(d, 2))) == add((2 * (d - 1), g(d, 2)), (1, v), (2, R))
        assert psi(d, d - 1) == add(*[(d + 1 - 2 * a, g(d, a)) for a in range(2, d // 2 + 1)], *[(-1, face_sum(d, a, d - 1)) for a in range(2, d // 2 + 1)])
    if d == 5:
        x = face_sum(5, 2, 4)
        assert [psi(5, k) for k in (1, 2, 3, 4)] == [add((p, g(5, 2)), (-q, x)) for p, q in ((1, 0), (4, 1), (5, 2), (2, 1))]
    print('d = %d: all identities hold (%d coordinates)' % (d, len(words(d))), flush=True)
