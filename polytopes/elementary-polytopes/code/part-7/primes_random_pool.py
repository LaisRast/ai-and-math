"""
primes_random_pool.py -- p7-sec-one, after p7-thm-one-census: 1566 types with g_2 = 1 and 10 to 13
vertices, found by random search, reduce to the class D (first implementation,
primes_decompose.py).

Sources of the random polytopes (independent of the removal moves):
  box     convex hulls of N random points of {0,..,m}^4, m = 2, 3, or of {-1,0,1}^4
  cayley  conv(A x {0}, B x {1}), A, B random subsets of {0,1,2}^3
  sphere  random integer points near a sphere with some coincidences forced by rounding

  python3 primes_random_pool.py G SECONDS [seed=1] [NMAX=13] [TRIALS]
      the search: random polytopes until SECONDS are used up (or TRIALS samples are drawn); one line per new type with g_2 = G and 10..NMAX vertices
      (source, f_0, f_3, primes, points), then a summary.  The 1566 types of the text are the
      output of `1 100000 1 13 450655` (850 seconds).
  python3 primes_random_pool.py replay
      reads the 1566 point sets of this search
      (data/25-random-pool-g2-1.tsv.xz), recomputes their types, tests that they have g_2 = 1,
      10..13 vertices and are pairwise different, and reduces each.

Expected output  of the search: last
lines `trials: {...} new types with g_2 = 1 : 1566`, `vertices 10 primes [(6, 9, 1, 4)] : 1254`,
`vertices 11 ... : 273`, `vertices 12 ... : 36`, `vertices 13 ... : 3` ((6, 9, 1, 4) = (f_0, f_3,
g_2, size of the flip class) of the representative of D).  `replay` prints the same four lines
after `polytopes: 1566 ; pairwise different types with g_2 = 1: 1566 ; reductions through a flip
class: 4804` (46 seconds).
"""
import lzma
import ast
import itertools
import os
import random
import sys
import time
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from primes_decompose import decompose, canon, g2, relabel  # noqa: E402
from paths import data_file  # noqa: E402


def structure(pts):
    from sage.all import QQ, Polyhedron
    P = Polyhedron(vertices=pts, base_ring=QQ)
    if P.dim() != 4:
        return None
    M = P.incidence_matrix()
    nV, nF = M.nrows(), M.ncols()
    return (tuple(range(nV)), tuple(frozenset(i for i in range(nV) if M[i, j]) for j in range(nF)))


def sample(rnd):
    kind = rnd.choice(["box2", "box3", "boxs", "cayley", "cayley", "sphere"])
    if kind == "box2":
        pts = {tuple(rnd.randint(0, 2) for _ in range(4)) for _ in range(rnd.randint(10, 16))}
    elif kind == "box3":
        pts = {tuple(rnd.randint(0, 3) for _ in range(4)) for _ in range(rnd.randint(10, 15))}
    elif kind == "boxs":
        pts = {tuple(rnd.randint(-1, 1) for _ in range(4)) for _ in range(rnd.randint(10, 16))}
    elif kind == "cayley":
        A = {tuple(rnd.randint(0, 2) for _ in range(3)) for _ in range(rnd.randint(4, 8))}
        B = {tuple(rnd.randint(0, 2) for _ in range(3)) for _ in range(rnd.randint(4, 8))}
        pts = {a + (0,) for a in A} | {b + (1,) for b in B}
    else:
        pts = set()
        for _ in range(rnd.randint(10, 14)):
            v = [rnd.gauss(0, 1) for _ in range(4)]
            r = sum(x * x for x in v) ** 0.5
            pts.add(tuple(round(3 * x / r) for x in v))
    return kind, [list(p) for p in pts]


def replay():
    """The recorded pool: recompute the types from the points, test that they are new, reduce them."""
    rows = [l.rstrip("\n").split("\t") for l in lzma.open(data_file("25-random-pool-g2-1.tsv.xz"), "rt")][1:]
    seen = set()
    info = dict(flips=0, reps={})
    tab = Counter()
    for kind, f0, f3, pts in rows:
        S = structure(ast.literal_eval(pts))
        assert S is not None and (len(S[0]), len(S[1])) == (int(f0), int(f3)), "f-vector differs from the file"
        assert 10 <= len(S[0]) <= 13 and g2(S) == 1
        k = canon(S)
        assert k not in seen, "two polytopes of the pool have the same type"
        seen.add(k)
        pr = decompose(S, info)
        desc = sorted((info["reps"][p]["f0"], info["reps"][p]["f3"], info["reps"][p]["g2"], info["reps"][p]["cls"])
                      for p in pr)
        tab[(len(S[0]), str(desc))] += 1
    print("polytopes:", len(rows), "; pairwise different types with g_2 = 1:", len(seen),
          "; reductions through a flip class:", info["flips"])
    for k in sorted(tab):
        print("  vertices", k[0], "primes", k[1], ":", tab[k])


if __name__ == "__main__":
    if sys.argv[1] == "replay":
        replay()
        sys.exit()
    G = int(sys.argv[1])
    budget = float(sys.argv[2])
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    NMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 13
    TRIALS = int(sys.argv[5]) if len(sys.argv) > 5 else None
    rnd = random.Random(seed)
    t0 = time.time()
    seen = {}
    info = dict(flips=0, reps={})
    trials = Counter()
    tab = Counter()
    while time.time() - t0 < budget and (TRIALS is None or sum(trials.values()) < TRIALS):
        kind, pts = sample(rnd)
        trials[kind] += 1
        if len(pts) < 10:
            continue
        S = structure(pts)
        if S is None or not (10 <= len(S[0]) <= NMAX) or g2(S) != G:
            continue
        k = canon(S)
        if k in seen:
            continue
        pr = decompose(S, info)
        desc = sorted((info["reps"][p]["f0"], info["reps"][p]["f3"], info["reps"][p]["g2"], info["reps"][p]["cls"])
                      for p in pr)
        seen[k] = desc
        tab[(len(S[0]), str(desc))] += 1
        print(kind, len(S[0]), len(S[1]), "primes (f0, f3, g2, flip-class size):", desc, pts, flush=True)
    print("trials:", dict(trials), "new types with g_2 =", G, ":", len(seen))
    for k in sorted(tab):
        print("  vertices", k[0], "primes", k[1], ":", tab[k])
