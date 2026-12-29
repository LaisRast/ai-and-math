"""
gsec_classes.py -- p7-prop-cut-classes, the paragraph after it: for the prime classes with g_2 = 2
and at most CAP members (34 classes for CAP = 2000), whether a member has an essential section,
computed at every member of the class and at its polar.  By p7-prop-cut-invariant (4) the answer is the
same for all members; here this is observed.  The flip class is built from the representative of
data/28-classes.json by breadth-first search with fast_primes.py, and its size is compared with
the json file.  Second implementation (gsec.py, E2 of gsec_census.py).

  python3 gsec_classes.py CAP SECONDS       (used for the text: CAP = 2000; SECONDS = time limit, 600 is enough)

One line for each class C_n (numbering of p7-tab-classes): the numbers of members by (essential section
of the member, of its polar, anomalies), and CONSTANT if there is one such triple.
Expected output for CAP = 2000: 34 lines, all CONSTANT with `'anomalies', 0`, True for C_8, C_11,
C_15, C_21, C_26 and False for the other 29; `18914 members in all; time ... s`; last line
`gsec_classes.py: 34 classes with at most 2000 members, 18914 members, the property is constant
on each class and as in p7-prop-cut-classes: True`.
Exit status 1 if not (also if the time limit was reached).
Runtime: about 25 seconds for CAP = 2000.
"""
import os
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp, names  # noqa: E402
from gsec_census import E2  # noqa: E402

CAP, LIM = int(sys.argv[1]), float(sys.argv[2]); t0 = time.time()
cl = names.cl
def flip_class(S):
    seen = {fp.canon(S): S}; fr = [S]
    while fr:
        if time.time() - t0 > LIM: return None
        nx = []
        for Y in fr:
            for mv in fp.moves(Y):
                if mv[3] == 0:
                    k = fp.canon(mv[2])
                    if k not in seen: seen[k] = mv[2]; nx.append(mv[2])
        fr = nx
    return seen
tot = 0; ncl = 0; ok = True
todo = [n for n in range(1, 50) if cl[names.key[n]]["size"] <= CAP]
for n in todo:
    c = cl[names.key[n]]
    M = flip_class(fp.from_lists(c["rep_f"][0], c["rep_facets"]))
    if M is None: print("time limit"); ok = False; break
    assert len(M) == c["size"]
    cc = Counter()
    for Y in M.values():
        e = E2(Y); cc[("E_primal", e[0], "E_polar", e[1], "anomalies", e[2])] += 1
    tot += len(M); ncl += 1
    exp = n in names.ESSENTIAL
    ok = ok and list(cc) == [("E_primal", exp, "E_polar", exp, "anomalies", 0)]
    print(f"C_{n} (level {c['level']}, {len(M)} members): {dict(cc)}  {'CONSTANT' if len(cc) == 1 else 'NOT CONSTANT'}", flush=True)
print(f"{tot} members in all; time {time.time()-t0:.0f} s")
ok = ok and ncl == len(todo) and tot == sum(cl[names.key[n]]["size"] for n in todo)
if CAP == 2000:
    ok = ok and ncl == 34 and tot == 18914
print(f"gsec_classes.py: {ncl} classes with at most {CAP} members, {tot} members, the property is constant on each class "
      f"and as in p7-prop-cut-classes:", ok)
sys.exit(0 if ok else 1)
