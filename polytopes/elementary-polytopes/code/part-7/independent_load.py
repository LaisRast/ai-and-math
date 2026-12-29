"""
independent_load.py -- independent code, first step for p7-thm-one-census: the facets of all types with
g_2 = 1 and at most 9 vertices of [Fir20] by exact convex hulls of Firsching's coordinates
(independent_lib.py).  The f-vector and f_03 of each hull are compared with the header of the line.

  python3 independent_load.py

Writes output/g2_1_facets.pkl (input of independent_reduce.py and independent_four.py).
Expected output: `6 lines 4 g2=1: 1`, `7 lines 31 g2=1: 11`, `8 lines 1294 g2=1: 371`,
`9 lines 274148 g2=1: 19916`, `total 20299` (first paragraph of p7-sec-one).
Runtime: about 25 seconds (single thread).
"""
import sys, pickle, time
from independent_lib import *
t = time.time()
out = {}
counts = {}
total_lines = {}
for n in (6, 7, 8, 9):
    cnt = 0
    with open(firsching_file(n)) as fh:
        for ln, line in enumerate(fh, 1):
            m = HEAD.match(line)
            assert m, (n, ln)
            f = tuple(int(m.group(i)) for i in (1, 2, 3, 4)); f03 = int(m.group(5))
            assert f[0] == n and f[0]-f[1]+f[2]-f[3] == 0
            if f03 - 3*(f[0]+f[3]) + 10 != 1: continue
            cnt += 1
            f_, f03_, pts = parse_line(line)
            S = frozenset(hull_facets(pts).keys())
            assert verts(S) == frozenset(range(n)), (n, ln)
            assert fvector(S) == f, (n, ln, fvector(S), f)
            assert sum(len(F) for F in S) == f03, (n, ln)
            out[(n, ln)] = S
        total_lines[n] = ln
    counts[n] = cnt
    print(n, 'lines', ln, 'g2=1:', cnt, 'time %.1f' % (time.time()-t), flush=True)
pickle.dump(out, open(output_file('g2_1_facets.pkl'), 'wb'))
print('total', sum(counts.values()))
