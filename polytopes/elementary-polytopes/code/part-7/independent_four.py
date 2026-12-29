"""
independent_four.py -- p7-prop-D with independent code: the types with g_2 = 1 and
f_0 + f_3 = 15, their polars, their moves (with q and the resulting type), and the flip class.
The two implementations of move II (direct, and move I in the dual) are compared.

  python3 independent_four.py

Needs output/g2_1_facets.pkl (independent_load.py).
Expected output: `min f0+f3 among g2=1: 15`; four blocks for (6, 4), (7, 8), (8, 5), (9, 1) with
`missing tets P: 0 polar: 0` and only moves with q = 0 between neighbours of the path
(6, 4) -- (7, 8) -- (8, 5) -- (9, 1); polars (9, 1), (8, 5), (7, 8), (6, 4);
`flip class size 4 equals the four: True`.
Runtime: under 1 second.
"""
import pickle
from independent_lib import *
data = pickle.load(open(output_file('g2_1_facets.pkl'), 'rb'))
four = {key: S for key, S in data.items() if key[0] + len(S) == 15}
print('min f0+f3 among g2=1:', min(k[0]+len(S) for k, S in data.items()))
keys = {canon(S): key for key, S in four.items()}
for key, S in sorted(four.items()):
    check(S)
    mI, mII = moves_I(S), moves_II(S)
    # cross-check the two implementations of move II
    assert sorted((q, canon(T)) for (_, _, q, T) in mII) == sorted((q, canon(T)) for (_, _, q, T) in moves_II_via_dual(S))
    print(key, fvector(S), 'facets', sorted(map(sorted, S)))
    print('   polar is', keys.get(canon(dual(S))), '| missing tets P:', len(missing_tets(S)), 'polar:', len(missing_tets(dual(S))),
          '| moves I (q -> target):', sorted((q, keys.get(canon(T), '??')) for (_, _, q, T) in mI),
          '| moves II:', sorted((q, keys.get(canon(T), '??')) for (_, _, q, T) in mII))
# flip class closure
seen = set(); st = [next(iter(four.values()))]
while st:
    A = st.pop(); k = canon(A)
    if k in seen: continue
    seen.add(k)
    for (_, _, q, T) in all_moves(A):
        if q == 0: st.append(T)
print('flip class size', len(seen), 'equals the four:', seen == set(keys))
