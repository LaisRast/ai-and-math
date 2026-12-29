"""
classes_tables.py -- p7-tab-classes and p7-thm-two (1): markdown tables of the 49 prime classes with
g_2 = 2 and the outcome of every type, from output/state_g2_final.pkl (classes_analysis.py).

The classes are numbered P1, ..., P49 (the classes C_1, ..., C_49 of the text) by f_0 + f_3,
then the classes reached from the census before their polars, then by decreasing number of types
that reduce to them.

  python3 classes_tables.py

Writes output/tables.md: the table of the classes (f_0 + f_3, size, f_0 range of the members and
number of members per f_0, min/max |Aut|, polar class, number of types with at most 9 vertices
that reduce to it, number of such types that are members, obstructed members); the smallest
representative of each class; the 127 types that reduce to D + D (by f_0 + f_3: 24: 68, 25: 42,
26: 13, 27: 4); the outcomes by f_0 + f_3.  Writes output/types.tsv: one line per type with
g_2 = 2 (name, f_0, f_3, outcome), the input of independent_check_g2_2.py.
Expected output: `written: ...; 49 classes, 44211 types, 127 of them D + D`; output/tables.md and
output/types.tsv are identical to data/28-tables.md and (unpacked) data/28-types.tsv.xz.
Runtime: about 5 seconds.
"""
import os, pickle, sys
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp
from paths import output_file
D, res, pos, used, info, cD, cE = pickle.load(open(output_file("state_g2_final.pkl"), "rb"))
items = pickle.load(open(output_file("census_g2.pkl"), "rb"))
ids = sorted(info, key=lambda c: (info[c]["level"], not info[c]["from_census"], -info[c]["n_types"], c))
name = {c: f"P{i+1}" for i, c in enumerate(ids)}
name[cE] = name[cE] + " = E"
out = open(output_file("tables.md"), "w")
def w(*a): print(*a, file=out)
w("| class | f0+f3 | size | (f0, f3) of members: f0 range (number of members per f0) | min Aut / max Aut | members with trivial Aut | polar class | census types reducing to it (7 / 8 / 9 vertices) | census types that are members | obstructed members |")
w("|---|---|---|---|---|---|---|---|---|---|")
byn = defaultdict(Counter)
for nm, n, fs in items:
    r = res[nm]
    if len(r) == 1: byn[r[0]][n] += 1
for c in ids:
    d = info[c]
    f0s = Counter()
    for (a, b), k in d["ff"]: f0s[a] = k
    prof = f"{min(f0s)}..{max(f0s)} (" + ", ".join(str(f0s[a]) for a in sorted(f0s)) + ")"
    aut = dict(d["aut"])
    w(f"| {name[c]} | {d['level']} | {d['size']} | {prof} | {min(aut)} / {max(aut)} | {aut.get(1, 0)} | "
      f"{'self' if d['polar'] == c else name[d['polar']]} | {d['n_types']} ({byn[c][7]} / {byn[c][8]} / {byn[c][9]}) | "
      f"{len(d['census_members'])} | {', '.join(d['obstructed_members']) or '-'} |")
w()
w("Smallest representatives (smallest canonical form = fewest vertices; facets as vertex lists) and the census types among the members with the fewest vertices:")
w()
for c in ids:
    d = info[c]
    cm = d["census_members"]
    w(f"- **{name[c]}** (f0, f3) = {tuple(d['rep_f'])}; first census members: {', '.join(cm[:4]) or 'none'}; facets `{d['rep_facets']}`")
w()
dd = [nm for nm, n, fs in items if res[nm] == (cD, cD)]
lv = Counter(n + len(fs) for nm, n, fs in items if res[nm] == (cD, cD))
w(f"Types that reduce to D + D: {len(dd)}; by f0 + f3: {sorted(lv.items())}; list: {', '.join(dd)}")
w()
lv = defaultdict(Counter)
for nm, n, fs in items:
    lv[n + len(fs)]["D + D" if res[nm] == (cD, cD) else name[res[nm][0]]] += 1
w("| f0+f3 of the type | number of types | outcomes |"); w("|---|---|---|")
for l in sorted(lv):
    w(f"| {l} | {sum(lv[l].values())} | " + ", ".join(f"{k}: {v}" for k, v in sorted(lv[l].items(), key=lambda t: -t[1])) + " |")
out.close()
pickle.dump(name, open(output_file("class_names.pkl"), "wb"))
with open(output_file("types.tsv"), "w") as f:
    f.write("type\tf0\tf3\toutcome\n")
    for nm, n, fs in items:
        r = res[nm]
        f.write(f"{nm}\t{n}\t{len(fs)}\t{'D + D' if r == (cD, cD) else name[r[0]].split()[0]}\n")
print("written: output/tables.md, output/types.tsv, output/class_names.pkl;", len(ids), "classes,", len(items), "types,", len(dd), "of them D + D")
