"""
gyrobifastigium_class.py -- p7-ex-gyro: the flip class of the bipyramid over the
gyrobifastigium (second implementation; Sage is used once, for the facets of the bipyramid).

  python3 gyrobifastigium_class.py

Output: the size of the flip class and the number of members with a reducing step; for each
member (f_0, f_3), the f-vector, |Aut|, its polar (a member, or NOT IN CLASS), its flips, the
5-core, the 2-faces that are not triangles, and the facets.
Expected output: `flip class of the bipyramid over the gyrobifastigium: size 14 ; g2 = 4 ;
members with a reducing step: 0`; the members have (f0, f3) = (10, 16), (11, 15), 4 x (12, 14),
5 x (13, 13), 3 x (14, 12); `polar = member NOT IN CLASS` in all 14 lines.
Runtime: about 2 seconds.  No data needed.
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from removal_moves import structure_of
import fast_primes as fp, invariants as inv
G = [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(-1,0,1),(0,1,-1),(0,-1,-1)]
pts = [list(p) + [0] for p in G] + [[0,0,0,1],[0,0,0,-1]]
S, _ = structure_of(pts)
S = (len(S[0]), tuple(sum(1 << v for v in F) for F in S[1]))
k0 = fp.canon(S)
seen = {k0: S}; fr = [S]; edges = []
while fr:
    nx = []
    for Y in fr:
        ky = fp.canon(Y)
        for mv in fp.moves(Y):
            assert mv[3] == 0
            kz = fp.canon(mv[2])
            edges.append((ky, kz, mv[0]))
            if kz not in seen:
                seen[kz] = mv[2]; nx.append(mv[2])
    fr = nx
keys = sorted(seen)
idx = {k: i + 1 for i, k in enumerate(keys)}
print("flip class of the bipyramid over the gyrobifastigium: size", len(keys), "; g2 =", fp.g2(S),
      "; members with a reducing step:", sum(fp.has_reducing_step(seen[k]) for k in keys))
print("start = member", idx[k0])
for k in keys:
    X = fp.from_canon(k)
    kd = fp.canon(fp.dual(X))
    st = inv.stats(X)
    nb = sorted(set((idx[b], t) for a, b, t in edges if a == k))
    print(f"member {idx[k]}: (f0, f3) = ({k[0]}, {k[1]}), f-vector ({k[0]}, {st['f1']}, {st['f2']}, {k[1]}), |Aut| = {st['aut']}, "
          f"polar = member {idx.get(kd, 'NOT IN CLASS')}, flips to {nb}, 5-core {st['core5_size']}, "
          f"non-triangular 2-faces {st['nontri_sizes']}")
    print("   facets:", fp.facet_lists(X))
cores = set(inv.stats(fp.from_canon(k))["core5"] for k in keys)
print("5-core the same for all members:", len(cores) == 1, "; core facets:", fp.facet_lists(fp.from_canon(next(iter(cores)))))
