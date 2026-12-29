"""Random elementary polytopes, made by random gluings with the vertex condition, pyramids and polars.

Start: simplices, hypersimplices, iterated pyramids over random 3-polytopes (hulls of random integer points).
The samples are biased. generate(d, rnd, nmax) is an endless generator; it may repeat types.
"""
from polytope import (bits, glue, hull, hypersimplex, pyramid, simplex, simplex_facets)


def random_hull(d, n, box, rnd):
    """hull of n random points of {0, ..., box}^d in which every point is a vertex, or None"""
    pts = {tuple(rnd.randint(0, box) for _ in range(d)) for _ in range(n)}
    if len(pts) < d + 1:
        return None
    h = hull(sorted(pts))
    return h[0] if h else None


def random_three(rnd, nmax=8):
    while True:
        p = random_hull(3, rnd.randint(4, nmax), rnd.choice((1, 2, 2, 3)), rnd)
        if p:
            return p if rnd.random() < 0.6 else p.polar()


def start(d, rnd):
    x = rnd.random()
    if x < 0.3:
        return simplex(d)
    if x < 0.5:
        m = rnd.randint(5, d + 1)
        p = pyramid(hypersimplex(m), d - m + 1)
        return p if rnd.random() < 0.5 else p.polar()
    return pyramid(random_three(rnd), d - 3)


def random_glue(p, q, rnd):
    """a random gluing with the vertex condition along random simplex facets, or None"""
    a, b = simplex_facets(p), simplex_facets(q)
    if not a or not b:
        return None
    t1, t2 = rnd.choice(a), rnd.choice(b)
    image = bits(t2)
    rnd.shuffle(image)
    ridges = [t1 & ~(1 << v) for v in bits(t1)]
    cut = set(rnd.sample(ridges, rnd.randint(0, p.d)))
    r, ok, _ = glue(p, t1, q, t2, dict(zip(bits(t1), image)), cut)
    return r if ok else None


def generate(d, rnd, nmax):
    pool = [start(d, rnd) for _ in range(12)]
    while True:
        p = rnd.choice(pool)
        q = rnd.choice(pool) if rnd.random() < 0.4 else start(d, rnd)
        r = random_glue(p, q, rnd)
        if r is None or r.n > nmax or len(r.facets) > nmax + 4:
            pool[rnd.randrange(len(pool))] = start(d, rnd)
            continue
        if rnd.random() < 0.4 and len(r.facets) <= nmax:
            r = r.polar()
        pool[rnd.randrange(len(pool))] = r
        yield r
