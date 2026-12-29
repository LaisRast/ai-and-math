"""
figure_flipgraph.py -- p7-fig-flipgraph: the flip graph of a prime class with g_2 = 2 of
data/28-classes.json (default: key 7, the class C_8 of p7-tab-classes).  The flip class is built from
the representative by breadth-first search with fast_primes.py; the members with at most nine
vertices get their names in [Fir20] from output/census_g2.pkl; the polar of each member is
looked up in the class, and it is checked that polarity maps flips to flips.

  python3 figure_flipgraph.py [KEY]

Needs output/census_g2.pkl (census_incidences.py 2).  Writes output/flipgraph-KEY.json (nodes in
the order of the figure: by f_0, the named ones first; f-vector, polar, facets; edges), the input
of figure_flipgraph/gen.py.
Expected output for KEY = 7: `class 7 size 19 expected 19 edges 28 q>=1 moves 0`; `polarity is a
graph automorphism: True ; self-polar members: [5, 7, 8, 9, 10, 11, 12]`; 19 lines
`i name f polar nbrs`, the first `0 8-528 (8, 22, 26, 12) polar 17 nbrs [2]`; `members by
(f0, f3): {(8, 12): 2, (9, 11): 3, (10, 10): 9, (11, 9): 3, (12, 8): 2}`; `caption of p7-fig-flipgraph:
19 members, 28 flips, 5 named, 14 unnamed, 7 self-polar (all with f0 = 10), 2 with f0 = 10 polar
to each other: True`; last line
`figure_flipgraph.py: class complete, no move with q >= 1, polarity an automorphism: True`.
Exit status 1 if not.
Runtime: below 1 second for KEY = 7.
"""
import json, os, pickle, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp  # noqa: E402
from paths import data_file, output_file  # noqa: E402
key = sys.argv[1] if len(sys.argv) > 1 else "7"
d = json.load(open(data_file("28-classes.json")))[key]
S0 = fp.from_lists(d["rep_f"][0], d["rep_facets"])
names = {}
if not os.path.exists(output_file("census_g2.pkl")):
    raise SystemExit("missing output/census_g2.pkl: run python3 census_incidences.py 2 first")
for nm, n, fs in pickle.load(open(output_file("census_g2.pkl"), "rb")):
    if nm in d["census_members"]:
        names[fp.canon((n, fs))] = nm
k0 = fp.canon(S0)
seen = {k0: S0}; fr = [S0]; edges = set(); nonflip = 0
while fr:
    nx = []
    for Y in fr:
        ky = fp.canon(Y)
        for kind, node, Z, q in fp.moves(Y):
            if q != 0: nonflip += 1; continue
            kz = fp.canon(Z)
            assert kz != ky
            edges.add(frozenset((ky, kz)))
            if kz not in seen:
                seen[kz] = Z; nx.append(Z)
    fr = nx
def fvec(S):
    n, F = S
    # f1: pairs of vertices whose common facets intersect exactly in the pair
    f1 = 0
    for a in range(n):
        for b in range(a + 1, n):
            c = -1; cnt = 0
            for G in F:
                if G >> a & 1 and G >> b & 1:
                    c = G if c == -1 else c & G; cnt += 1
            if cnt >= 3 and c == (1 << a | 1 << b): f1 += 1
    f3 = len(F)
    return (n, f1, f1 - n + f3, f3)
keys = sorted(seen, key=lambda k: (k[0], names.get(k, "zz"), k))
idx = {k: i for i, k in enumerate(keys)}
pol = {idx[k]: idx[fp.canon(fp.dual(seen[k]))] for k in keys}
E = sorted(tuple(sorted(idx[k] for k in e)) for e in edges)
Eset = set(E)
sym = all(tuple(sorted((pol[a], pol[b]))) in Eset for a, b in E)
out = dict(cls=key, size=len(keys), moves_with_q_ge_1=nonflip,
           nodes=[dict(i=idx[k], name=names.get(k), f=fvec(seen[k]), polar=pol[idx[k]],
                       facets=fp.facet_lists(seen[k])) for k in keys],
           edges=E, polarity_is_automorphism=sym,
           self_polar=[i for i in pol if pol[i] == i])
json.dump(out, open(output_file(f"flipgraph-{key}.json"), "w"))
print("class", key, "size", len(keys), "expected", d["size"], "edges", len(E), "q>=1 moves", nonflip)
print("polarity is a graph automorphism:", sym, "; self-polar members:", out["self_polar"])
for nd in out["nodes"]:
    print(nd["i"], nd["name"], nd["f"], "polar", nd["polar"], "nbrs", [b if a == nd["i"] else a for a, b in E if nd["i"] in (a, b)])
print("edges", E)
cols = Counter((nd["f"][0], nd["f"][3]) for nd in out["nodes"])
print("members by (f0, f3):", dict(sorted(cols.items())))
ok = len(keys) == d["size"] and sym and len(names) == len(d["census_members"]) and nonflip == 0 \
    and all(pol[pol[i]] == i for i in pol)
if key == "7":
    N = out["nodes"]
    named = [nd["name"] for nd in N if nd["name"]]
    sp = out["self_polar"]
    mid = [nd["i"] for nd in N if nd["f"][0] == 10]
    pair = [i for i in mid if pol[i] != i]
    cap = (len(N) == 19 and len(E) == 28 and named == ["8-528", "8-672", "9-3594", "9-5624", "9-7172"]
           and len(N) - len(named) == 14 and len(sp) == 7 and set(sp) <= set(mid) and len(pair) == 2
           and pol[pair[0]] == pair[1] and N[1]["f"] == (8, 24, 28, 12)
           and dict(cols) == {(8, 12): 2, (9, 11): 3, (10, 10): 9, (11, 9): 3, (12, 8): 2})
    print("caption of p7-fig-flipgraph: 19 members, 28 flips, 5 named, 14 unnamed, 7 self-polar (all with f0 = 10), "
          "2 with f0 = 10 polar to each other:", cap)
    ok = ok and cap
print("figure_flipgraph.py: class complete, no move with q >= 1, polarity an automorphism:", ok)
sys.exit(0 if ok else 1)
