"""
polygon_family_replay.py -- p7-prop-polygon and the caption of p7-tab-eleven, second check of the
eleven moves (uses S, SEQ, move_I, move_II of primes_polygon_family.py, but
no canonical form): for k = 7..40 the moves are carried out, and the result is compared, as a
labelled set of facets, with S_k in which the path p_-4, ..., p_1 is replaced by
p_-4, w6, w1, w9, p_1.

  python3 polygon_family_replay.py

Output: one line `k touched-facets equal untouched-is-3(k-5)` per k, then k = 6 and k = 5, where
the sequence is not claimed to work.
Expected output: `k 15 True True` for k = 7..40; `6 fails`, `5 fails`.
Runtime: about 1 second.  No data needed.
"""
import os, sys, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import primes_polygon_family as m
# independent target check without canon: explicit relabelling, for many k; also record adjacency reads
for k in list(range(7, 41)) + [6, 5]:
    try:
        fs = m.S(k); orig = set(fs); touched = set(); readR = False
        for step, (kind, x, q) in enumerate(m.SEQ, 1):
            if kind == "I":
                fs, qq, t = m.move_I(fs, x)
            else:
                fs, qq, t = m.move_II(fs, frozenset(x), f"w{step}")
            assert qq == q
            touched |= t & orig
        R = orig - touched
        assert R <= fs
        L = fs - R
        lab = lambda i: f"p{m.sym(i,k)}"
        chain = [lab(-4), "w6", "w1", "w9", lab(1)]
        tgt = frozenset(frozenset({chain[i], chain[i+1], a, b}) for i in range(4) for a, b in itertools.combinations(["t0","t1","t2"], 2))
        print(k, len(touched), L == tgt, len(R) == 3*(k-5))
    except AssertionError as e:
        print(k, "fails", e)
