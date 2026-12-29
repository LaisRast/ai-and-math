"""
Search, not part of any proof (Remark 5.5).
Sign scan of the acnode matroids of data/acnode-configurations.jsonl (15 points, all
lines forced, count 1).  For each example: minimum over sign patterns (and doubled sets of size
<= DMAX) of  #doubled + #forced lines that are not tied.
Usage: python3 acnode_search_scan.py DMAX lo hi     (lines lo..hi-1; stops after 75 s;
       environment variable ONLY=i,j,... restricts to these lines)
"""
import json, sys, time, itertools, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search_lib import rich_lines, cross, line_tables

import os
ONLY = set(int(x) for x in os.environ['ONLY'].strip(',').split(',')) if os.environ.get('ONLY') else None
def load(i_lo, i_hi):
    for i, line in enumerate(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "acnode-configurations.jsonl"))):
        if i_lo <= i < i_hi and (ONLY is None or i in ONLY):
            D = json.loads(line)
            yield i, [tuple(p) for p in D["base"]] + [tuple(D["U"])] + [tuple(x) for x in D["X"]]

def main():
    dmax = int(sys.argv[1]); lo = int(sys.argv[2]); hi = int(sys.argv[3]); t0 = time.time()
    for i, pts in load(lo, hi):
        if time.time() - t0 > 75: print("time limit at", i); break
        n = len(pts)
        if any(cross(p, q) == (0, 0, 0) for p, q in itertools.combinations(pts, 2)):
            print(i, "coinciding points"); continue
        lines = rich_lines(pts)
        count = 2*n - 8 - sum(len(l) - 2 for l in lines)
        T = line_tables(pts, lines)
        best = None
        for k in range(dmax + 1):
            for Dbl in itertools.combinations(range(n), k):
                free = [j for j in range(n) if j not in Dbl]
                for bits in range(2**(len(free) - 1)):
                    code = [0]*n; code[free[0]] = 1
                    for q, j in enumerate(free[1:]): code[j] = 1 if (bits >> q) & 1 else -1
                    need = sum(1 for a, l in enumerate(lines) if T[a][tuple(code[j] for j in l)] != "tied")
                    if best is None or k + need < best[0]:
                        best = (k + need, k, list(Dbl), code, [lines[a] for a, l in enumerate(lines) if T[a][tuple(code[j] for j in l)] != "tied"])
        print(i, "n", n, "lines", len(lines), "sizes", sorted(len(l) for l in lines), "count", count, "best cost", best[0], "doubled", best[2], "needy", best[4], "code", best[3], flush=True)
main()
