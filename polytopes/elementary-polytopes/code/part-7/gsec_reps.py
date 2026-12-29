"""
gsec_reps.py -- p7-prop-cut-classes and p7-ex-cut: the sections of one member of each of the 49
prime classes with g_2 = 2 (the representatives of data/28-classes.json) and of its polar; the
classes whose member has an essential section.  By p7-prop-cut-invariant (4) this decides the property
for all members.  Second implementation (gsec.py on top of fast_primes.py).

  python3 gsec_reps.py

One line for each class C_n (numbering of p7-tab-classes; `key` is the key of the json file):
the numbers of sections and of essential sections of the member and of its polar; for each
essential section (m, (f_0, f_3) of the two pieces).  For every section it is asserted that the
graph without it has two components, that g_2 of the pieces is >= 0 and adds up to 2, and the
second equation of p2-prop-cut.
Expected output: `C_8 (key 7): ... rep f = (8, 12): sections 1, essential 1 [(4, ((6, 9), (6, 9)))];
polar sections 9, ...`; `classes with an essential section: [8, 11, 15, 21, 26, 29, 30, 36, 37,
38, 40, 41, 42, 43, 45, 46, 47, 48, 49]`; `classes with E true / false: 19 30`;
`p7-ex-cut: ...: True`; last line
`gsec_reps.py: the 19 classes of p7-prop-cut-classes and the numbers of p7-ex-cut: True`.
Exit status 1 if not.
Runtime: below 1 second.
"""
import os
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp, gsec, names  # noqa: E402

cl = names.cl
t0 = time.time()


def ff(Q):
    return (Q[0], len(Q[1]))


tot = Counter()
true = []
info = {}
for num in range(1, 50):
    key = names.key[num]
    c = cl[key]
    R = fp.from_lists(c["rep_f"][0], c["rep_facets"])
    out = []
    for nm, X in (("primal", R), ("polar", fp.dual(R))):
        ss = gsec.sections(X)
        assert all(s[1] is not None and s[4] + s[5] == 2 and min(s[4], s[5]) >= 0 for s in ss)
        ess = [s for s in ss if s[4] == 1 and s[5] == 1]
        # p2-prop-cut: (f0 + f3)(P) = (f0 + f3)(Q1) + (f0 + f3)(Q2) - 6 - m
        for s in ss:
            assert X[0] + len(X[1]) == sum(Q[0] + len(Q[1]) for Q in s[2:4]) - 6 - s[1]
        out.append((len(ss), len(ess), sorted((s[1], tuple(sorted((ff(s[2]), ff(s[3]))))) for s in ess)))
        if nm == "primal":
            info[num] = (tuple(c["rep_f"]), len(ss),
                         [(s[1], ff(s[2]), ff(s[3]), all(int.bit_count(G) == 4 for Q in s[2:4] for G in Q[1])) for s in ss])
    E = out[0][1] > 0
    assert E == (out[1][1] > 0)
    tot[E] += 1
    if E:
        true.append(num)
    print(f"C_{num} (key {key}): level {c['level']}, size {c['size']}, rep f = {tuple(c['rep_f'])}: sections {out[0][0]}, essential {out[0][1]} {out[0][2] if out[0][1] else ''}; "
          f"polar sections {out[1][0]}, essential {out[1][1]} {out[1][2] if out[1][1] else ''}  => E = {E}")
print("classes with an essential section:", true)
print("classes with E true / false:", tot[True], tot[False], f"({time.time()-t0:.1f} s)")
ok1 = true == names.ESSENTIAL and tot[True] == 19 and tot[False] == 30
# p7-ex-cut: the members of C_8, C_11, C_15, C_21 with (f0, f3) = (8, 12), ..., (8, 15) have one
# section each, with m = 4, 3, 2, 1 and both pieces simplicial with (f0, f3) = (6, 9)
ex = {8: ((8, 12), 4), 11: ((8, 13), 3), 15: ((8, 14), 2), 21: ((8, 15), 1)}
ok2 = all(info[n] == (f, 1, [(m, (6, 9), (6, 9), True)]) for n, (f, m) in ex.items())
print("p7-ex-cut: the members of C_8, C_11, C_15, C_21 with (f0, f3) = (8, 12), (8, 13), (8, 14), (8, 15) have one "
      "section each, with m = 4, 3, 2, 1 and two simplicial pieces with (f0, f3) = (6, 9):", ok2)
print("gsec_reps.py: the 19 classes of p7-prop-cut-classes and the numbers of p7-ex-cut:", ok1 and ok2)
sys.exit(0 if ok1 and ok2 else 1)
