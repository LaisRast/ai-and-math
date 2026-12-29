"""
Face lists of the 3-polytopes G, T_5, T_4 and K of Section 3 (exact convex hulls, PPL through Sage).

Checks:
  G    (Theorem 3.1 and its proof): f = (8, 14, 8), the eight faces listed in the proof;
       the square q_1 q_2 q_3 q_4 is not a face.
  T_5  (coordinates (3.5)): f = (11, 19, 10), the ten faces of (3.4) with m = 5.
  T_4  (Section 3.2): f = (8, 14, 8), four triangles and four quadrilaterals; the belt
       (0, +-1, +-2) is planar and not a face.
  K    (Section 3.3): f = (8, 14, 8), the four quadrilaterals in the planes +-y_1 +- y_2 = 1,
       the triangles (0, +-1, 2), (d, 0, 1) and (+-1, 0, -2), (0, d, -1), d = +-1.

Usage: python3 face_lists.py
"""
from sage.all import QQ, Polyhedron


def faces(named):
    """named: dict name -> point. Returns (f-vector, set of faces as frozensets of names)."""
    inv = {tuple(p): nm for nm, p in named.items()}
    P = Polyhedron(vertices=list(named.values()), base_ring=QQ)
    assert P.n_vertices() == len(named), "a point is not a vertex"
    fs = set(frozenset(inv[tuple(v.vector())] for v in F.incident()) for F in P.Hrepresentation())
    return tuple(P.f_vector()[1:-1]), fs


def show(title, fv, fs):
    print("%s: f = %s" % (title, fv))
    for F in sorted(fs, key=lambda F: (len(F), sorted(F))):
        print("    ", " ".join(sorted(F)))


def fz(s):
    return frozenset(s.split())


# G
G = dict(q1=(1, 1, 0), q2=(-1, 1, 0), q3=(-1, -1, 0), q4=(1, -1, 0),
         **{"s+": (1, 0, 1), "s-": (-1, 0, 1), "t+": (0, 1, -1), "t-": (0, -1, -1)})
fv, fs = faces(G)
show("G", fv, fs)
assert fv == (8, 14, 8)
assert fs == set(map(fz, ["q1 q2 s- s+", "q3 q4 s+ s-", "q1 q4 s+", "q2 q3 s-",
                          "q1 q4 t- t+", "q2 q3 t- t+", "q1 q2 t+", "q3 q4 t-"]))
assert fz("q1 q2 q3 q4") not in fs
print("  = the eight faces in the proof of Theorem 3.1; the square is not a face: True")

# T_5, coordinates (3.5)
T5 = dict(p0=(2, -2, 0), p1=(4, 0, 0), p2=(0, 4, 0), p3=(-4, 0, 0), p4=(-2, -2, 0),
          s1=(2, 0, 2), s2=(0, 1, 3), s3=(-2, 0, 2), t1=(2, 0, -2), t2=(0, 1, -3), t3=(-2, 0, -2))
fv, fs = faces(T5)
show("T_5", fv, fs)
m = 5
want = set()
for c in "st":
    want.add(fz("p0 p1 %s1" % c))
    for i in range(1, m - 2):
        want.add(fz("p%d p%d %s%d %s%d" % (i, i + 1, c, i + 1, c, i)))
    want.add(fz("p%d p%d %s%d" % (m - 2, m - 1, c, m - 2)))
    want.add(fz("p%d p0 " % (m - 1) + " ".join("%s%d" % (c, i) for i in range(1, m - 1))))
assert fv == (11, 19, 10) and fs == want
print("  = the ten faces of (3.4) for m = 5: True")

# T_4
T4 = {"(%d,%d,%d)" % p: p for p in [(0, a, 2 * b) for a in (1, -1) for b in (1, -1)]
      + [(a, 0, b) for a in (1, -1) for b in (1, -1)]}
fv, fs = faces(T4)
show("T_4", fv, fs)
belt = frozenset("(%d,%d,%d)" % (0, a, 2 * b) for a in (1, -1) for b in (1, -1))
assert fv == (8, 14, 8) and sorted(map(len, fs)) == [3, 3, 3, 3, 4, 4, 4, 4] and belt not in fs
print("  four triangles and four quadrilaterals; the belt (0, +-1, +-2) is not a face: True")

# K
K = {"(%d,%d,%d)" % p: p for p in [(0, 1, 2), (0, -1, 2), (0, 1, -1), (0, -1, -1),
                                   (1, 0, 1), (-1, 0, 1), (1, 0, -2), (-1, 0, -2)]}
fv, fs = faces(K)
show("K", fv, fs)
want = set()
for a in (1, -1):
    for b in (1, -1):
        want.add(frozenset(nm for nm, p in K.items() if a * p[0] + b * p[1] == 1))
for d in (1, -1):
    want.add(frozenset(["(0,1,2)", "(0,-1,2)", "(%d,0,1)" % d]))
    want.add(frozenset(["(1,0,-2)", "(-1,0,-2)", "(0,%d,-1)" % d]))
assert fv == (8, 14, 8) and fs == want and sorted(map(len, fs)) == [3] * 4 + [4] * 4
print("  = the four quadrilaterals in +-y_1 +- y_2 = 1 and the four triangles of Section 3.3: True")
