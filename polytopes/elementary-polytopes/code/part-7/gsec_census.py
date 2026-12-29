"""
gsec_census.py -- p7-prop-cut-classes, last sentence of the paragraph after it, and the numbers
after p7-cor-cut-unique: for each of the 44211 types with g_2 = 2 and at most nine vertices of
[Fir20], whether it has an essential section, compared with the outcome of its reduction in
data/28-types.tsv.xz.  Expected by p7-prop-cut-invariant (4): an essential section for the outcome `D + D`
and for the outcome `Pn` if and only if the member of C_n computed here has one.  The types with
g_2 = 1 and g_2 = 0 are also run through (no essential section; test of p2-prop-cut).
For every section of every type and of its polar it is checked that the graph without it has two
components, that g_2 of the pieces is >= 0 and adds up to g_2 of the type, and the second
equation of p2-prop-cut; a failure is counted as an anomaly.
Second implementation (gsec.py on top of fast_primes.py).  E2 is also used by gsec_classes.py.

  python3 gsec_census.py SECONDS        (SECONDS = time limit; 600 is enough)

Needs output/census_g2.pkl, census_g1.pkl, census_g0.pkl (census_incidences.py 2, 1, 0).
Expected output: `E true for the classes C_n, n = [8, 11, 15, 21, 26, 29, 30, 36, 37, 38, 40, 41,
42, 43, 45, 46, 47, 48, 49]`; `g2 = 2: 44211 of 44211 types, 614337 sections and polar sections
checked ...`, `g2 = 1: 20299 of 20299 types, 350701 ...`, `g2 = 0: 6213 of 6213 types, 155810
...`; `127  (2, 'outcome D + D', 'E(type) = True')`, `43012  (2, 'outcome prime class with E =
False', 'E(type) = False')`, `1072  (2, 'outcome prime class with E = True', 'E(type) = True')`;
`DISAGREEMENTS / ANOMALIES: 0 []`; last line
`gsec_census.py: all 44211 types agree with their reduction (127 + 43012 + 1072), no anomaly: True`.
Exit status 1 if not (also if the time limit was reached).
Runtime: about 70 seconds.
"""
import lzma
import os
import pickle
import sys
import time
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp, gsec, names  # noqa: E402
from paths import data_file, output_file  # noqa: E402

cl = names.cl
def E2(S):
    """(E_primal, E_polar, anomalies, #sections, #polar sections)"""
    r = []; anom = 0; g = fp.g2(S); cnt = []
    for X in (S, fp.dual(S)):
        ss = gsec.sections(X); cnt.append(len(ss)); e = False
        for s in ss:
            if s[1] is None or s[4] + s[5] != g or min(s[4], s[5]) < 0 or X[0] + len(X[1]) != sum(Q[0] + len(Q[1]) for Q in s[2:4]) - 6 - s[1]:
                anom += 1; continue
            e |= s[4] >= 1 and s[5] >= 1
        r.append(e)
    return r[0], r[1], anom, cnt[0], cnt[1]
if __name__ == '__main__':
    LIM = float(sys.argv[-1]); t0 = time.time()
    Ecls = {}
    for k in cl:
        R = fp.from_lists(cl[k]["rep_f"][0], cl[k]["rep_facets"]); e = E2(R); assert e[0] == e[1] and e[2] == 0
        Ecls["P%d" % names.name[k]] = e[0]
    etrue = sorted(int(k[1:]) for k, v in Ecls.items() if v)
    print("E true for the classes C_n, n =", etrue)
    print("E false for the classes C_n, n =", sorted(int(k[1:]) for k, v in Ecls.items() if not v))
    out = {}
    for line in lzma.open(data_file("28-types.tsv.xz"), "rt"):
        a = line.rstrip("\n").split("\t")
        if a[0] != "type": out[a[0]] = a[3]
    res = Counter(); bad = []; nsec = Counter(); complete = True; ntypes = {}
    for g in (2, 1, 0):
        path = output_file(f"census_g{g}.pkl")
        if not os.path.exists(path):
            raise SystemExit(f"missing {path}: run python3 census_incidences.py {g} first")
        items = pickle.load(open(path, "rb")); done = 0
        for nm, n, F in items:
            if time.time() - t0 > LIM: break
            S = (n, tuple(F)); e = E2(S); done += 1
            nsec[g] += e[3] + e[4]
            if e[2]: res[(g, "ANOMALY")] += 1; bad.append((nm, "anomaly"))
            if e[0] != e[1]: res[(g, "E_primal != E_polar")] += 1; bad.append((nm, "pr/po"))
            if g == 2:
                o = out[nm]; exp = True if o == "D + D" else Ecls[o]
                res[(g, "outcome %s" % ("D + D" if o == "D + D" else "prime class with E = %s" % exp), "E(type) = %s" % e[0])] += 1
                if e[0] != exp: bad.append((nm, o, e))
            else:
                res[(g, "E(type) = %s" % e[0])] += 1
        complete = complete and done == len(items); ntypes[g] = done
        print(f"g2 = {g}: {done} of {len(items)} types, {nsec[g]} sections and polar sections checked (two sides, g2 additive and >= 0, level identity)", flush=True)
    for k in sorted(res, key=str): print(f"{res[k]:8d}  {k}")
    print("DISAGREEMENTS / ANOMALIES:", len(bad), bad[:10]); print(f"time {time.time()-t0:.0f} s")
    expected = {(0, 'E(type) = False'): 6213, (1, 'E(type) = False'): 20299,
                (2, 'outcome D + D', 'E(type) = True'): 127,
                (2, 'outcome prime class with E = False', 'E(type) = False'): 43012,
                (2, 'outcome prime class with E = True', 'E(type) = True'): 1072}
    ok = complete and not bad and dict(res) == expected and ntypes == {2: 44211, 1: 20299, 0: 6213} and etrue == names.ESSENTIAL
    print("gsec_census.py: all 44211 types agree with their reduction (127 + 43012 + 1072), no anomaly:", ok)
    sys.exit(0 if ok else 1)
