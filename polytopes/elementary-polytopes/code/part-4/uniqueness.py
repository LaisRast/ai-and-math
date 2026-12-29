"""Tests of the uniqueness theorems: ALL orders of the cuts are followed.

usage: python3 uniqueness.py d seconds [seed]          (d = 3, 4, 5)

For a polytope P and bounds j, k let finals(P, j, k) be the set of all multisets of final types that
arise if one cuts P at sections with m <= j, or its polar at sections with m <= k (k = -1: never), as
long as possible. The polytopes are hulls of random integer points, and random elementary polytopes.
Types are compared up to isomorphism (not by an invariant).
  - finals(P, d-1, -1) has one element; finals(P, d, -1) can have more;
  - finals(P, d-2, d-2) has one element; finals(P, d-1, 0) can have more.
"""
import random
import sys
import time
from collections import Counter
from polytope import Types
from random_elementary import generate, random_hull

d, seconds = int(sys.argv[1]), float(sys.argv[2])
rnd = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 1)
types, memo = Types(), {}
TOO_MANY = 200


def finals(p, j, k):
    key = types.number(p), j, k
    if key in memo:
        return memo[key]
    choices = [[q for q, _ in p.cut(s)] for s in p.sections() if p.m(s) <= j]
    if k >= 0:
        r = p.polar()
        choices += [[q.polar() for q, _ in r.cut(s)] for s in r.sections() if r.m(s) <= k]
    if not choices:
        out = {(key[0],)}
    else:
        out = set()
        for a, b in choices:
            out |= {tuple(sorted(x + y)) for x in finals(a, j, k) for y in finals(b, j, k)}
            if len(out) > TOO_MANY:
                break
    memo[key] = out
    return out


def crossing_pairs(p):
    n = 0
    s = p.sections()
    for a in range(len(s)):
        side = p.components(s[a])
        n += sum(1 for b in s[a + 1:] if b & side[0] and b & side[1])
    return n


count, seen = Counter(), set()
source, end = generate(d, rnd, d + 6) if d > 3 else None, time.time() + seconds
while time.time() < end:
    if source and rnd.random() < 0.5:
        p = next(source)
    else:
        p = random_hull(d, rnd.randint(d + 2, d + 5), rnd.choice((1, 1, 2, 3)), rnd)
    if p is None or types.number(p) in seen:
        continue
    seen.add(types.number(p))
    count["types"] += 1
    count["types that are not elementary"] += p.g2() > 0
    count["crossing pairs of sections"] += crossing_pairs(p)
    assert len(finals(p, d - 1, -1)) == 1                               # one-sided theorem
    assert len(finals(p, d - 2, d - 2)) == 1                            # two-sided theorem
    count["not unique if m = d is allowed"] += len(finals(p, d, -1)) > 1
    count["two-sided, not unique with the bounds d - 1 and 0"] += len(finals(p, d - 1, 0)) > 1
print("d =", d, " all final multisets unique for (d-1, never) and (d-2, d-2)")
for k in sorted(count):
    print("  %7d  %s" % (count[k], k))
