"""
stresses_db.py -- Section 6, evidence for Conjecture 6.4 (paragraph after it): the 2004
realizations with c >= 1; 1956 with c = 1, 48 with c = 2, and always 2c <= g_2.

The two databases of obstructed realizations (c >= 1) of 4-polytopes:
  (a) the 126 obstructed types with <= 9 vertices (data/02b-leftovers.tsv, rows with corank > 0;
      coordinates from Firsching's files data/firsching/all4polytopes{8,9}vertices.txt),
  (b) all 1878 rows of data/08-count-hunt.tsv.xz (realizations with 10 vertices from a random
      search, rational coordinates).
Everything is recomputed exactly over QQ from the coordinates (f-vector, f_03, g_2, c); the
script asserts that c and the f-vector agree with the values stored in (b).

Run:    python3 stresses_db.py
Output: the table (g2, corank) -> count for each database; any violation of 2c <= g2 is printed
        (there is none).  Rows with 2c = g2 are written to output/20-elem-tight.tsv.
Expected (sum of (a) and (b)): 126 + 1878 = 2004 realizations; corank 1: 1956, corank 2: 48;
        no line "VIOLATION".
Runtime: about 10 seconds (single thread).
"""
import lzma
import ast
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from incidence import data, corank  # noqa: E402
from firsching import parse  # noqa: E402
from paths import data_file, firsching_file, output_file  # noqa: E402


def main():
    tight = []
    # (a)
    left = [l.rstrip("\n").split("\t") for l in open(data_file("02b-leftovers.tsv"))][1:]
    obs = [(int(c[0]), int(c[1])) for c in left if int(c[6]) > 0]
    lines = {n: open(firsching_file(n)).read().split("\n")
             for n in (8, 9)}
    tab = Counter()
    for n, ln in obs:
        pts = parse(lines[n][ln - 1])[2]
        D = data(pts)
        c = corank(D=D)
        tab[(D["g2"], c)] += 1
        if 2 * c > D["g2"]:
            print("VIOLATION", n, ln, D["f"], D["g2"], c)
        if 2 * c == D["g2"]:
            tight.append((f"firsching-{n}-{ln}", D["f"], D["g2"], c, pts))
    print("(a) obstructed types with <= 9 vertices:", len(obs))
    for k in sorted(tab):
        print("   g2=%d corank=%d : %d" % (k[0], k[1], tab[k]))
    # (b)
    tab = Counter()
    rows = [l.rstrip("\n").split("\t") for l in lzma.open(data_file("08-count-hunt.tsv.xz"), "rt") if l.strip()]
    for r, row in enumerate(rows):
        pts = ast.literal_eval(row[-1])
        D = data(pts)
        c = corank(D=D)
        stated = int(row[3].split("=")[1])
        assert c == stated, (r, c, stated)
        assert str(D["f"]) == row[0].split("=")[1], (r, D["f"], row[0])
        tab[(D["g2"], c)] += 1
        if 2 * c > D["g2"]:
            print("VIOLATION row", r + 1, D["f"], D["g2"], c)
        if 2 * c == D["g2"]:
            tight.append((f"hunt-row-{r + 1}", D["f"], D["g2"], c, pts))
    print("(b) rows of data/08-count-hunt.tsv.xz:", len(rows))
    for k in sorted(tab):
        print("   g2=%d corank=%d : %d" % (k[0], k[1], tab[k]))
    with open(output_file("20-elem-tight.tsv"), "w") as fh:
        for t in tight:
            fh.write("\t".join(str(x) for x in t) + "\n")
    print("tight cases (2 corank = g2):", len(tight), "-> output/20-elem-tight.tsv")


if __name__ == "__main__":
    main()
