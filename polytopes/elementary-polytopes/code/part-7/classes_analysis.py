"""
classes_analysis.py -- p7-thm-two, p7-tab-classes, the paragraph "Invariants" and the remark after
p7-prop-core, from the result of `census_classes.py 2`: the outcomes of the 44211 types with
g_2 = 2, the prime classes with g_2 = 2, their polars (the classes of the polars that are not
reached from the census are enumerated here), the obstructed types among their members, and for
each class which invariants are constant on it.

  python3 classes_analysis.py

Needs output/census_g2.pkl and output/state_g2.pkl.  Writes output/analysis.txt (= what is
printed, without the lines `class ..: g2=2 size=.. complete=True` of the five polar classes),
output/classes.json, output/state_g2_final.pkl (input of classes_tables.py).
Expected output:
  `outcomes: {'one prime class with g2 = 2': 44084, 'D + D': 127}`,
  `f0 = 8 {...: 379, 'D + D': 2}`, `f0 = 9 {...: 43702, 'D + D': 125}`,
  `types that reduce to E: 17 [...]`, `types reducing to E == obstructed types with g2 = 2: True`,
  `prime classes with g2 = 2 reached from the census: 44 ; with their polars: 49 ; self-polar: 31`,
  49 lines `class ..: level .. size .. polar .. types .. census members .. obstructed [...]
  constant [...] core5 size [(0, 0)] aut ...`: `obstructed` is empty except for the class of size
  2 (`['8-102', '9-77']`); `constant` is `['core5', 'core5_size']` for all but that class (so f_1,
  f_2, the 2-faces that are not triangles, the non-simple vertices, the facets that are not
  tetrahedra, their incidence structure and |Aut| vary within every other class); the 5-core is
  empty everywhere.
Runtime: about 2 minutes (single thread).
"""
import os, sys, pickle, json, time
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp, invariants as inv
from paths import data_file, output_file
t0 = time.time()
items = pickle.load(open(output_file("census_g2.pkl"), "rb"))
D, res, pos, used = pickle.load(open(output_file("state_g2.pkl"), "rb"))
assert pos == len(items)
out = open(output_file("analysis.txt"), "w")
def pr(*a):
    print(*a); print(*a, file=out); out.flush()
ncls_census = len(D.classes)
kD = fp.canon(fp.product_of_triangles())
cD = D.member[kD]
assert D.classes[cD]["size"] == 4 and D.classes[cD]["g2"] == 1
# obstructed types
obs = {}
for l in list(open(data_file("02b-leftovers.tsv")))[1:]:
    c = l.rstrip("\n").split("\t")
    if int(c[6]) > 0:
        obs[f"{c[0]}-{c[1]}"] = int(c[6])
name2S = {nm: (n, fs) for nm, n, fs in items}
obs2 = sorted(nm for nm in obs if nm in name2S)
pr("obstructed census types with g2 = 2:", len(obs2), obs2)
cE = D.member[fp.canon(name2S["8-102"])]
assert D.member[fp.canon(name2S["9-77"])] == cE
pr("class id of D:", cD, " class id of E:", cE, "size of E:", D.classes[cE]["size"])
# ---- outcome table
kind = Counter(); byn = defaultdict(Counter)
for nm, n, fs in items:
    r = res[nm]
    if r == (cD, cD): k = "D + D"
    elif len(r) == 1 and D.classes[r[0]]["g2"] == 2 and D.classes[r[0]]["complete"]: k = "one prime class with g2 = 2"
    else: k = "other:" + str(r)
    kind[k] += 1; byn[n][k] += 1
pr("outcomes:", dict(kind))
for n in sorted(byn): pr("  f0 =", n, dict(byn[n]))
# p7-thm-obstructed, last sentence
toE = sorted(nm for nm in res if res[nm] == (cE,))
pr("types that reduce to E:", len(toE), toE)
pr("types reducing to E == obstructed types with g2 = 2:", toE == obs2)
# ---- classes
census_canon = {}
for nm, n, fs in items:
    census_canon[fp.canon((n, fs))] = nm
ntypes = Counter(r[0] for r in res.values() if len(r) == 1)
ids = [c for c in range(ncls_census) if D.classes[c]["g2"] == 2]
assert all(D.classes[c]["complete"] for c in ids)
# polarity
polar = {}
for c in ids:
    rep = fp.from_canon(min(D.classes[c]["members"]))
    kd = fp.canon(fp.dual(rep))
    if kd not in D.member:
        r = D.outcome(fp.dual(rep))
        assert len(r) == 1 and D.classes[r[0]]["complete"] and D.classes[r[0]]["size"] == D.classes[c]["size"]
    polar[c] = D.member[kd]
allids = [c for c in range(len(D.classes)) if D.classes[c]["g2"] == 2]
for c in allids:
    if c not in polar:
        rep = fp.from_canon(min(D.classes[c]["members"]))
        polar[c] = D.member[fp.canon(fp.dual(rep))]
pr("prime classes with g2 = 2 reached from the census:", len(ids), "; with their polars:", len(allids),
   "; self-polar:", sum(1 for c in allids if polar[c] == c))
pr(f"time so far {time.time()-t0:.0f}s")
KEYS = ["f1", "f2", "f1_plus_f2", "nontri", "nontri_sizes", "n_nonsimple", "n_nontetra", "n_ns_plus_nt", "big_facets",
        "big_degrees", "max_size", "core1", "core5", "core5_size", "aut"]
info = {}
for c in allids:
    mem = D.classes[c]["members"]
    ff = Counter((k[0], k[1]) for k in mem)
    vals = {k: set() for k in KEYS}
    autc = Counter()
    for k in mem:
        st = inv.stats(fp.from_canon(k))
        for q in KEYS: vals[q].add(st[q])
        autc[st["aut"]] += 1
    rep = min(mem)
    cens = sorted((census_canon[k] for k in mem if k in census_canon), key=lambda s: tuple(map(int, s.split("-"))))
    core5 = next(iter(vals["core5"])) if len(vals["core5"]) == 1 else None
    info[c] = dict(id=c, size=len(mem), level=rep[0] + rep[1], ff=sorted(ff.items()),
                   rep_f=(rep[0], rep[1]), rep_facets=fp.facet_lists(fp.from_canon(rep)),
                   polar=polar[c], from_census=c < ncls_census, n_types=ntypes.get(c, 0),
                   census_members=cens, obstructed_members=[x for x in cens if x in obs],
                   constant=[q for q in KEYS if len(vals[q]) == 1],
                   nvals={q: len(vals[q]) for q in KEYS},
                   core5=core5, core5_size=sorted(vals["core5_size"]),
                   core5_facets=(fp.facet_lists(fp.from_canon(core5)) if core5 else None),
                   aut=sorted(autc.items()), f1pf2=sorted(vals["f1_plus_f2"]), nontri=sorted(vals["nontri"]),
                   max_size=sorted(vals["max_size"]))
    pr(f"class {c}: level {info[c]['level']} size {len(mem)} polar {polar[c]} types {info[c]['n_types']} "
       f"census members {len(cens)} obstructed {info[c]['obstructed_members']} constant {info[c]['constant']} "
       f"core5 size {info[c]['core5_size']} aut {info[c]['aut'][-3:]}  [{time.time()-t0:.0f}s]")
json.dump({str(c): {k: (v if k != "core5" else str(v)) for k, v in d.items()} for c, d in info.items()},
          open(output_file("classes.json"), "w"))
pickle.dump((D, res, pos, used, info, cD, cE), open(output_file("state_g2_final.pkl"), "wb"))
# does (level, core5) classify?
sig = defaultdict(list)
for c in allids: sig[(info[c]["level"], info[c]["core5"])].append(c)
pr("classes sharing (f0+f3, 5-core):", [v for v in sig.values() if len(v) > 1])
pr(f"total time {time.time()-t0:.0f}s")
