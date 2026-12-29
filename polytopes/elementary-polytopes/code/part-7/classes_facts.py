"""
classes_facts.py -- numbers of p7-sec-two that no other script prints, from the result of the
classification (second implementation):

 (a) p7-q-unique, last paragraph of p7-sec-two: the numbers of types with at most 9 vertices and
     f_0 + f_3 <= 23 (17321 with g_2 = 1, 27561 with g_2 = 2);
 (b) after p7-thm-obstructed and proof of p7-thm-everywhere: the number of types with at most 9 vertices
     that are members of the 43 classes of p7-thm-two (2) other than E = C_1 (809), and how many
     of them are obstructed in data/02b-leftovers.tsv (0);
 (c) after p7-tab-classes: the classes that contain a simplicial polytope (C_5, C_28, C_32); caption of
     p7-tab-classes: the class of the cross-polytope and of the 4-cube (C_32);
 (d) after p7-prop-core: the 5-core of the four members of D is empty (for the 49 classes with
     g_2 = 2 this is read from the result of classes_analysis.py);
 (e) proof of p7-thm-everywhere: each of the 44 classes reached from the census has a member with at
     most 9 vertices (a type of [Fir20]); each of the 5 other classes has a member with at most 9
     facets, and the polar of such a member is a type of [Fir20] in the polar class.

  python3 classes_facts.py

Needs output/census_g1.pkl, output/census_g2.pkl (census_incidences.py 1, 2) and
output/state_g2_final.pkl (classes_analysis.py).  The classes are numbered as in classes_tables.py
(C_i of the text = P_i there); if output/class_names.pkl exists, the numbering is compared with it.
Nothing is asserted about the numbers of the text: every line ends with `expected ..: True/False`,
and the last line is `all numbers of the text reproduced: True/False`.
Expected output: `g2 = 1: 17321 types with f0 + f3 <= 23 of 20299`, `g2 = 2: 27561 types with
f0 + f3 <= 23 of 44211`, `types with at most 9 vertices that are members of the 43 classes other
than E: 809`, `classes with a simplicial member: ['P5', 'P28', 'P32']`, `cross-polytope in P32;
4-cube in P32`, `5-core of the members of D: [(0, 0), (0, 0), (0, 0), (0, 0)]`, `classes reached
from the census: 44; with a member with at most 9 vertices: 44`, `other classes: 5; with a member
with at most 9 facets: 5`, `all numbers of the text reproduced: True`.
Runtime: about 5 seconds.
"""
import itertools, os, pickle, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp, invariants as inv
from paths import data_file, output_file

PC = int.bit_count
ok_all = True


def line(text, got, expected):
    global ok_all
    ok = got == expected
    ok_all = ok_all and ok
    print(f"{text}: {got}   [expected {expected}: {ok}]")


# ---------------------------------------------------------------- (a) the levels f0 + f3 <= 23
census = {}
for G, total, exp in ((1, 20299, 17321), (2, 44211, 27561)):
    census[G] = pickle.load(open(output_file(f"census_g{G}.pkl"), "rb"))
    lv = Counter(n + len(fs) for nm, n, fs in census[G])
    assert len(census[G]) == total and all(fp.g2((n, fs)) == G for nm, n, fs in census[G])
    print(f"g2 = {G}: types by f0 + f3: {sorted(lv.items())}")
    line(f"g2 = {G}: {sum(v for l, v in lv.items() if l <= 23)} types with f0 + f3 <= 23 of {total}",
         sum(v for l, v in lv.items() if l <= 23), exp)

# ---------------------------------------------------------------- the classes, numbered as in the text
D, res, pos, used, info, cD, cE = pickle.load(open(output_file("state_g2_final.pkl"), "rb"))
ids = sorted(info, key=lambda c: (info[c]["level"], not info[c]["from_census"], -info[c]["n_types"], c))
name = {c: f"P{i+1}" for i, c in enumerate(ids)}
names_file = output_file("class_names.pkl")
if os.path.exists(names_file):
    old = pickle.load(open(names_file, "rb"))
    print("numbering of the classes as in output/class_names.pkl:",
          all(old[c].split()[0] == name[c] for c in ids) and len(old) == len(ids))
line("classes with g2 = 2", len(ids), 49)
line("class E", name[cE], "P1")
census_canon = {fp.canon((n, fs)): nm for nm, n, fs in census[2]}

# ---------------------------------------------------------------- (b) census types that are members
reached = [c for c in ids if info[c]["from_census"]]
others = [c for c in ids if not info[c]["from_census"]]
obs = set()
for l in list(open(data_file("02b-leftovers.tsv")))[1:]:
    c = l.rstrip("\n").split("\t")
    if int(c[6]) > 0:
        obs.add(f"{c[0]}-{c[1]}")
cm = {}
for c in ids:
    cm[c] = sorted(census_canon[k] for k in D.classes[c]["members"] if k in census_canon)
    assert cm[c] == sorted(info[c]["census_members"])
print("types with at most 9 vertices that are members, per class:",
      ", ".join(f"{name[c]}: {len(cm[c])}" for c in ids))
line("types with at most 9 vertices that are members of E", cm[cE], ["8-102", "9-77"])
line("classes reached from the census other than E", len([c for c in reached if c != cE]), 43)
line("types with at most 9 vertices that are members of the 43 classes other than E",
     sum(len(cm[c]) for c in reached if c != cE), 809)
line("  of these, obstructed at the realization of [Fir20] (corank > 0 in data/02b-leftovers.tsv)",
     sum(1 for c in reached if c != cE for nm in cm[c] if nm in obs), 0)
line("types with at most 9 vertices that are members of the 5 classes not reached from the census",
     sum(len(cm[c]) for c in others), 0)

# ---------------------------------------------------------------- (c) simplicial and simple members
simplicial = {c: [k for k in D.classes[c]["members"] if all(PC(F) == 4 for F in k[2])] for c in ids}
simple = {c: [k for k in D.classes[c]["members"]
              if all(sum(1 for F in k[2] if F >> v & 1) == 4 for v in range(k[0]))] for c in ids}
line("classes with a simplicial member", [name[c] for c in ids if simplicial[c]], ["P5", "P28", "P32"])
for c in ids:
    if simplicial[c]:
        print(f"  {name[c]}: {len(simplicial[c])} simplicial member(s), (f0, f3) =",
              sorted((k[0], k[1]) for k in simplicial[c]),
              "; census names:", sorted(census_canon.get(k, "-") for k in simplicial[c]))
print("classes with a simple member:", [name[c] for c in ids if simple[c]])
# cross-polytope: vertices +-e_i = 2i, 2i+1; facets = one vertex of each pair
cross = fp.from_lists(8, [[2 * i + s[i] for i in range(4)] for s in itertools.product((0, 1), repeat=4)])
kc, kq = fp.canon(cross), fp.canon(fp.dual(cross))
assert (kc[0], kc[1]) == (8, 16) and (kq[0], kq[1]) == (16, 8) and fp.g2(cross) == 2
where = lambda k: name[D.member[k]] if k in D.member and D.member[k] in name else "no class"
line(f"cross-polytope in {where(kc)}; 4-cube in {where(kq)}", (where(kc), where(kq)), ("P32", "P32"))

# ---------------------------------------------------------------- (d) 5-cores
memD = D.classes[cD]["members"]
assert D.classes[cD]["size"] == 4 == len(memD) and D.classes[cD]["g2"] == 1
coreD = [tuple(map(len, inv.core5(fp.from_canon(k)))) for k in sorted(memD)]
print("members of D, (f0, f3):", sorted((k[0], k[1]) for k in memD))
line("5-core of the members of D", coreD, [(0, 0)] * 4)
line("classes with g2 = 2 with empty 5-core for all members (from classes_analysis.py)",
     sum(1 for c in ids if [tuple(x) for x in info[c]["core5_size"]] == [(0, 0)]), 49)

# ---------------------------------------------------------------- (e) small members
line("classes reached from the census", len(reached), 44)
line(f"classes reached from the census: {len(reached)}; with a member with at most 9 vertices",
     sum(1 for c in reached if min(k[0] for k in D.classes[c]["members"]) <= 9), 44)
line("  with a member that is a type of [Fir20]", sum(1 for c in reached if cm[c]), 44)
line("other classes", [name[c] for c in others], ["P40", "P45", "P46", "P47", "P49"])
line(f"other classes: {len(others)}; with a member with at most 9 facets",
     sum(1 for c in others if min(k[1] for k in D.classes[c]["members"]) <= 9), 5)
good = 0
for c in others:
    small = [k for k in D.classes[c]["members"] if k[1] <= 9]
    pol = [fp.canon(fp.dual(fp.from_canon(k))) for k in small]
    inpolar = [census_canon[p] for p in pol if p in census_canon and D.member.get(p) == info[c]["polar"]]
    print(f"  {name[c]}: polar class {name[info[c]['polar']]}; members with at most 9 facets: {len(small)};"
          f" their polars that are types of [Fir20] in {name[info[c]['polar']]}: {len(inpolar)}"
          f" (of {len(cm[info[c]['polar']])} such types in that class)")
    good += bool(small) and len(inpolar) == len(small)
line("other classes for which the polars of all these members are types of [Fir20] in the polar class", good, 5)
print("min f0 of the members, number of classes reached from the census:",
      sorted(Counter(min(k[0] for k in D.classes[c]["members"]) for c in reached).items()))
print("all numbers of the text reproduced:", ok_all)
