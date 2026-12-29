"""Bending a facet along a section, computed with floating-point numbers (needs numpy).

usage: python3 bending.py d seconds [seed]          (d = 4, 5)

Input: hulls of random integer points that are elementary and have a facet F with a section. The
equations "vertex i lies on hyperplane j", with the hyperplane of F replaced by two, are solved near the
polytope by Newton's method with one more equation that moves a vertex off the first of the two
hyperplanes. The hull of the new points is computed by brute force over all d-subsets, without using the
statement, and the facets are compared with the prescribed ones. It is also checked that the bent
polytope is elementary, has no new sections and no new pairs of related vertices, and, modulo a prime, that
the equations of the polytope (without the additional ones) are linearly independent.
"""
import random
import sys
import time
from collections import Counter
from itertools import combinations
import numpy as np
from polytope import Polytope, Types, bits, hull, mask_of

d, seconds = int(sys.argv[1]), float(sys.argv[2])
rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
count, types, PRIME = Counter(), Types(), (1 << 31) - 1
largest_zero, smallest_nonzero = 0.0, 9.0


def rank_mod(rows):
    rows, r = [[x % PRIME for x in row] for row in rows], 0
    for c in range(len(rows[0])):
        k = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if k is None:
            continue
        rows[r], rows[k] = rows[k], rows[r]
        inv = pow(rows[r][c], -1, PRIME)
        for i in range(r + 1, len(rows)):
            if rows[i][c]:
                h = rows[i][c] * inv % PRIME
                rows[i] = [(x - h * y) % PRIME for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def incidence_rank(p, forms, pts):
    w, rows = d + 1, []
    hom = [list(x) + [1] for x in pts]
    for j, f in enumerate(p.facets):
        for i in bits(f):
            row = [0] * ((p.n + len(p.facets)) * w)
            row[i * w:i * w + w] = forms[f]
            row[(p.n + j) * w:(p.n + j) * w + w] = hom[i]
            rows.append(row)
    return rank_mod(rows), len(rows)


def numeric_hull(v):
    global largest_zero, smallest_nonzero
    sub = np.array(list(combinations(range(len(v)), d)))
    _, sing, vt = np.linalg.svd(v[sub])
    val = vt[:, -1, :][sing[:, -1] > 1e-7] @ v.T
    out = set()
    for x in val:
        zero = np.abs(x) < 1e-9
        rest = x[~zero]
        if len(rest) and ((rest > 0).all() or (rest < 0).all()):
            largest_zero = max(largest_zero, np.abs(x[zero]).max())
            smallest_nonzero = min(smallest_nonzero, np.abs(rest).min())
            out.add(mask_of(np.nonzero(zero)[0].tolist()))
    return out


def bend(p, v, f, w1, w2):
    """the bent realization, or None"""
    sets = [g for g in p.facets if g != f] + [w1, w2]
    h = []
    for g in [g for g in p.facets if g != f] + [f, f]:
        u = np.linalg.svd(v[bits(g)])[2][-1]
        h.append(u if (v @ u).sum() > 0 else -u)
    h, w, n, k = np.array(h), d + 1, p.n, len(sets)
    eq = [(i, j) for j, g in enumerate(sets) for i in bits(g)] + [(bits(w2 & ~w1)[0], k - 2)]
    for eps in (3e-2, 1e-2, 3e-3, 1e-3, 3e-4):
        x, y = v.copy(), h.copy()
        for _ in range(40):
            jac, val = np.zeros((len(eq), (n + k) * w)), np.zeros(len(eq))
            for a, (i, j) in enumerate(eq):
                jac[a, i * w:i * w + w] = y[j]
                jac[a, (n + j) * w:(n + j) * w + w] = x[i]
                val[a] = x[i] @ y[j]
            val[-1] -= eps
            if np.abs(val).max() < 1e-14:
                break
            step = np.linalg.lstsq(jac, val, rcond=None)[0].reshape(n + k, w)
            x -= step[:n]
            y -= step[n:]
        else:
            continue
        x = x / x[:, -1:]
        if numeric_hull(x) == set(sets):
            return Polytope(d, n, sets), x
    return None


end = time.time() + seconds
while time.time() < end:
    n, box = rnd.randint(d + 2, d + 5), rnd.choice((1, 2, 2))
    pts = sorted({tuple(rnd.randint(0, box) for _ in range(d)) for _ in range(n)})
    r = hull(pts) if len(pts) > d + 1 else None
    if r is None or r[0].g2():
        continue
    p, forms = r
    size = len(types.rep)
    if types.number(p) < size:
        continue
    full, number = incidence_rank(p, forms, pts)
    assert full == number
    count["elementary types; the incidence equations are independent"] += 1
    v = np.array([list(x) + [1] for x in pts], dtype=float)
    v[:, :d] -= v[:, :d].mean(0)
    while time.time() < end:                    # bend until no facet has a section
        jobs = []
        for f in p.facets:
            q, names = p.face(f, d - 1)
            for s in q.sections():
                (_, a), (_, b) = q.cut(s)
                jobs.append((f, mask_of(names[i] for i in a), mask_of(names[i] for i in b)))
        if not jobs:
            count["ends of a sequence of bendings"] += 1
            break
        out = bend(p, v, *rnd.choice(jobs))
        assert out, "no bending with the prescribed facets was found"
        q, v = out
        q.check()
        assert q.g2() == 0 and set(q.sections()) <= set(p.sections())
        assert all(a & ~b == 0 for a, b in zip(q.graph()[1], p.graph()[1]))
        count["bendings: facets as prescribed, elementary, no new sections"] += 1
        p = q
print("d =", d)
for k in sorted(count):
    print("  %5d  %s" % (count[k], k))
print("  largest number taken as zero %.0e, smallest number taken as nonzero %.0e" % (largest_zero, smallest_nonzero))
