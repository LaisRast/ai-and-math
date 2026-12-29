"""Linear functionals on flag numbers, written in the coordinates of the cd-index. Plain Python 3, exact.

The cd-index of a d-polytope is a combination of the words in c (degree 1) and d (degree 2) of degree d.
The flag vectors of d-polytopes span a space whose coordinates are the coefficients of these words
(Bayer, Billera, Klapper). So a linear functional of the flag numbers is the same as a tuple with one number for
each word, and an identity between functionals holds for all d-polytopes if and only if the tuples are equal.
Tuples are ordered as in words(d)."""
from fractions import Fraction
from functools import lru_cache
from math import comb


@lru_cache(None)
def words(n):
    if n == 0: return ('',)
    if n == 1: return ('c',)
    return tuple('c' + w for w in words(n - 1)) + tuple('d' + w for w in words(n - 2))


@lru_cache(None)
def index(n): return {w: i for i, w in enumerate(words(n))}


def add(*terms):
    """sum of c * A for the given pairs (c, A)"""
    return tuple(sum(c * A[i] for c, A in terms) for i in range(len(terms[0][1])))


def flag(n, *S):
    """the flag number f_S of n-polytopes; dimensions outside 0..n-1 are ignored"""
    S = {s for s in S if 0 <= s < n}
    out = []
    for w in words(n):
        v, p = 1, 0
        for ch in w:
            if ch == 'c': v *= 2 if p in S else 1; p += 1
            else: v *= (p in S) + (p + 1 in S); p += 2
        out.append(v)
    return tuple(out)


def one(n): return flag(n)


def conv(a, A, b, B):
    """convolution: sum of A(F) B(P/F) over the a-dimensional faces F of the (a+b+1)-polytope P"""
    out = []
    for w in words(a + b + 1):
        v, p = 0, 0
        for i, ch in enumerate(w):
            pre, post = w[:i], w[i + 1:]
            if ch == 'c':
                if p == a: v += 2 * A[index(a)[pre]] * B[index(b)[post]]
                p += 1
            else:
                if p == a: v += A[index(a)[pre]] * B[index(b)['c' + post]]
                if p + 1 == a: v += A[index(a)[pre + 'c']] * B[index(b)[post]]
                p += 2
        out.append(v)
    return tuple(out)


@lru_cache(None)
def g(n, i):
    """toric number g_i of n-polytopes, zero for i > n/2"""
    if i < 0 or 2 * i > n: return (0,) * len(words(n))
    return add((1, h(n, i)), (-1, h(n, i - 1)))


@lru_cache(None)
def h(n, i):
    if i < 0: return (0,) * len(words(n))
    T = [(comb(n, i) * (-1) ** (n - i), one(n))]           # the empty face
    for e in range(n):
        q = n - 1 - e
        for a in range(e // 2 + 1):
            if 0 <= i - a <= q:
                T.append((comb(q, i - a) * (-1) ** (q - i + a), conv(e, g(e, a), q, one(q))))
    return add(*T)


def face_sum(n, a, j):
    """g_a^j: the sum of g_a over the j-dimensional faces, zero for j >= n"""
    if j >= n: return (0,) * len(words(n))
    return conv(j, g(j, a), n - 1 - j, one(n - 1 - j))


def polar(n, A): return tuple(A[index(n)[w[::-1]]] for w in words(n))


def binom(n, k): return comb(n, k) if 0 <= k <= n else 0


def excess(d, m, k):
    """left side minus right side of the inequality of Theorem 1.5"""
    T = [(binom(a, r), face_sum(d, a, k + r)) for a in range(m + 1) for r in range(a + 1)]
    T += [(-(binom(d - a + 1, k + 1 - a) - binom(a, d - k)), g(d, a)) for a in range(min(m, d // 2) + 1)]
    return add(*T)


def psi(d, k):
    """the excess Psi_k of Kalai's inequality, straight from its definition"""
    n = flag(d, 0)
    if k <= d - 2: phi = [(comb(d, k), n), (-k * comb(d + 1, k + 1), one(d))]
    else: phi = [(d - 1, n), (-(d + 1) * (d - 2), one(d))]
    if k == 0: phi = [(1, n)]
    return add((1, flag(d, k)), (1, face_sum(d, 1, k)), (1, face_sum(d, 1, k + 1)), *[(-c, A) for c, A in phi])


def solve(rows, rhs):
    """one exact solution x of rows * x = rhs (free variables 0), or None"""
    n = len(rows[0]); M = [[Fraction(x) for x in r] + [Fraction(b)] for r, b in zip(rows, rhs)]; piv = []; r = 0
    for c in range(n):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]; q = M[r][c]; M[r] = [x / q for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                q = M[i][c]; M[i] = [x - q * y for x, y in zip(M[i], M[r])]
        piv.append(c); r += 1
    if any(M[i][n] for i in range(r, len(M))): return None
    x = [Fraction(0)] * n
    for i, c in enumerate(piv): x[c] = M[i][n]
    return x


@lru_cache(None)
def simplex_cd(n):
    """the cd-index of the n-simplex"""
    def flags(S):
        v, top = 1, n + 1
        for s in sorted(S, reverse=True): v *= comb(top, s + 1); top = s + 1
        return v
    sets = [()]                                            # subsets of 0..n-2 without neighbours
    for s in range(n - 1): sets += [S + (s,) for S in sets if s - 1 not in S]
    x = solve([flag(n, *S) for S in sets], [flags(S) for S in sets])
    assert all(v.denominator == 1 for v in x)
    return tuple(int(v) for v in x)


# ---------- three lists of non-negative functionals ----------
# Each is a dictionary {functional: name}; functionals are divided by the gcd of their coordinates.
def store(D, A, name):
    from math import gcd
    q = 0
    for x in A: q = gcd(q, x)
    if q: D.setdefault(tuple(x // q for x in A), name)


def with_convolutions(n, base, L):
    """base plus all convolutions of members of the lists L[0], ..., L[n-1]"""
    D = {}
    for A, name in base: store(D, A, name)
    for a in range(n):
        for A, s in L[a].items():
            for B, t in L[n - 1 - a].items(): store(D, conv(a, A, n - 1 - a, B), '(%s)*(%s)' % (s, t))
    return D


def toric_base(n): return [(g(n, i), 'g%d^%d' % (i, n)) for i in range(n // 2 + 1)]


def list_toric(d):
    """1. convolutions of toric g-numbers"""
    L = []
    for n in range(d + 1): L.append(with_convolutions(n, toric_base(n), L))
    return L[d]


def list_ehrenborg(d):
    """2. the inequalities of Ehrenborg 2005: cd-coefficients are at least those of the simplex, g_i >= 0 and their
    polars; closed under convolution and under his liftings u.H.v (u does not end in c, v does not begin with c)"""
    L = []
    for n in range(d + 1):
        base = [(one(n), '1')]
        if n:
            s = simplex_cd(n)
            for w in words(n):
                if 'd' in w:
                    A = [0] * len(words(n)); A[index(n)[w]] = 1; A[index(n)['c' * n]] -= s[index(n)[w]]
                    base.append((tuple(A), 'D(%s)' % w))
            for i in range(2, n // 2 + 1): base += [(g(n, i), 'g%d^%d' % (i, n)), (polar(n, g(n, i)), 'polar g%d^%d' % (i, n))]
        D = with_convolutions(n, base, L)
        for k in range(2, n):
            for a in range(n - k + 1):
                for u in words(a):
                    if u.endswith('c'): continue
                    for v in words(n - k - a):
                        if v.startswith('c'): continue
                        for H, t in L[k].items():
                            A = [0] * len(words(n))
                            for w, x in zip(words(k), H): A[index(n)[u + w + v]] = x
                            store(D, tuple(A), '%s.(%s).%s' % (u, t, v))
        L.append(D)
    return L[d]


def list_facets(d):
    """3. toric g-numbers, the inequalities of Theorem 1.5 for m = 0 and those for k = d - 1; polars; convolutions"""
    L = []
    for n in range(d + 1):
        base = toric_base(n) + [(excess(n, 0, k), 'T(%d;0,%d)' % (n, k)) for k in range(n)]
        base += [(excess(n, m, n - 1), 'T(%d;%d,%d)' % (n, m, n - 1)) for m in range(1, n // 2)]
        base += [(polar(n, A), 'polar ' + t) for A, t in base]
        L.append(with_convolutions(n, base, L))
    return L[d]


LISTS = {'toric': list_toric, 'Ehrenborg': list_ehrenborg, 'facets': list_facets}
