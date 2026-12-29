"""The census: the elementary 4-polytopes with at most nine vertices.

  python3 census.py DIRECTORY        read Firsching's lists from DIRECTORY
  python3 census.py --download       download them (45 MB) into data/firsching/ first

The lists all4polytopes{5,...,9}vertices.txt are from https://github.com/mo271/polytope-data,
folder classification; see M. Firsching, The complete enumeration of 4-polytopes and 3-spheres with
nine vertices.  They are not part of this folder.  Every line gives the f-vector, f_03 and rational
coordinates of one polytope.  The program takes the lines with g_2 = 0, computes the facets from the
coordinates with exact arithmetic, compares f_0, f_3, f_03 with the line, and writes data/census.txt with
the names "number of vertices - number of the line" that are used in the text.
Expected: 1, 3, 16, 240, 5953 types.  About 15 seconds.
"""
import itertools
import math
import os
import re
import sys
import urllib.request
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
BASE = "https://raw.githubusercontent.com/mo271/polytope-data/main/classification/"


def facets(points):
    """vertex lists of the facets of a full-dimensional 4-polytope with integral points, all of them vertices"""
    n, out = len(points), set()
    hom = [tuple(p) + (1,) for p in points]
    for S in itertools.combinations(range(n), 4):
        if any(set(S) <= f for f in out):
            continue
        A = [hom[i] for i in S]
        h = []
        for c in range(5):
            B = [[r[k] for k in range(5) if k != c] for r in A]
            h.append((-1) ** c * det4(B))
        if not any(h):
            continue
        val = [sum(a * b for a, b in zip(h, p)) for p in hom]
        if min(val) >= 0 or max(val) <= 0:
            out.add(frozenset(i for i in range(n) if val[i] == 0))
    return sorted(sorted(f) for f in out)


def det4(m):
    def d2(i, j, a, b):
        return m[i][a] * m[j][b] - m[i][b] * m[j][a]
    s = 0
    for (a, b), (c, d), sg in (((0, 1), (2, 3), 1), ((0, 2), (1, 3), -1), ((0, 3), (1, 2), 1),
                               ((1, 2), (0, 3), 1), ((1, 3), (0, 2), -1), ((2, 3), (0, 1), 1)):
        s += sg * d2(0, 1, a, b) * d2(2, 3, c, d)
    return s


def main(folder):
    os.makedirs(os.path.join(HERE, "data"), exist_ok=True)
    num, counts = re.compile(r"-?\d+(?:/\d+)?"), []
    with open(os.path.join(HERE, "data", "census.txt"), "w") as out:
        for n in range(5, 10):
            k = 0
            for i, line in enumerate(open(os.path.join(folder, f"all4polytopes{n}vertices.txt"))):
                head, coords = line.split("[[")
                f0, _, _, f3, f03 = map(int, re.findall(r"\d+", head))
                if f03 - 3 * (f0 + f3) + 10:
                    continue
                coords = re.sub(r"QQ\((\d+)\)", r"\1", coords)
                pts = [[Fraction(x) for x in num.findall(p)] for p in coords.split("], [")]
                assert len(pts) == f0 == n and all(len(p) == 4 for p in pts)
                den = math.lcm(*(x.denominator for p in pts for x in p))
                F = facets([[int(x * den) for x in p] for p in pts])
                assert len(F) == f3 and sum(map(len, F)) == f03
                out.write(f"{n}-{i + 1} " + ",".join("".join(map(str, f)) for f in F) + "\n")
                k += 1
            counts.append(k)
    print("elementary types with 5, ..., 9 vertices:", counts, "together", sum(counts))
    return counts == [1, 3, 16, 240, 5953]


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    folder = sys.argv[1]
    if folder == "--download":
        folder = os.path.join(HERE, "data", "firsching")
        os.makedirs(folder, exist_ok=True)
        for n in range(5, 10):
            name = f"all4polytopes{n}vertices.txt"
            urllib.request.urlretrieve(BASE + name, os.path.join(folder, name))
    sys.exit(0 if main(folder) else 1)
