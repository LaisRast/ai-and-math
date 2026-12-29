"""
validate_e2e.py -- "the outcomes of 500 random types were compared with those of the first
implementation" (after p7-thm-two): primes_decompose.py (LIMIT raised to 2500) against the
results of census_classes.py on a random sample of 150 types with g_2 = 1 and 350 types with
g_2 = 2 (seed 11), in random order, until SECONDS are used up.  Compared: the number of prime
classes, the sizes of the flip classes, and that the partition of the sample by outcome is the
same.

  python3 validate_e2e.py SECONDS

Needs output/census_g{1,2}.pkl and output/state_g{1,2}.pkl.
Expected output: one line `name g2 ok outcome [(class size, True)] time` per type, then `compared
N types (.. undecided by the first implementation, class > 2500): all agree; .. different outcomes`.
With SECONDS = 560 (405 s): `compared 500 types (1 unresolved ...): all agree; 17
different outcomes`.  With a smaller limit the first types of the same sequence are compared.
So 499
of the 500 types are compared; for the remaining one, 9-72958, the first implementation stops at
its limit (the class has 8605 members).
"""
import os, sys, pickle, random, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import primes_decompose as pd
import fast_primes as fp
from paths import output_file
pd.LIMIT = 2500
LIM = float(sys.argv[1])
random.seed(11)
sample = []
for G, k in ((1, 150), (2, 350)):
    items = pickle.load(open(output_file(f"census_g{G}.pkl"), "rb"))
    D, res, pos, used = pickle.load(open(output_file(f"state_g{G}.pkl"), "rb"))
    sample += [(G, nm, n, fs, res[nm], [(D.classes[c]["size"], D.classes[c]["complete"]) for c in res[nm]]) for nm, n, fs in random.sample(items, k)]
random.shuffle(sample)
info = dict(flips=0, reps={})
t0 = time.time(); a2b = {}; b2a = {}; n = 0; unres = 0
for G, nm, nv, fs, mine, sizes in sample:
    if time.time() - t0 > LIM: break
    S = (tuple(range(nv)), tuple(frozenset(v for v in range(nv) if F >> v & 1) for F in fs))
    pr = pd.decompose(S, info)
    n += 1
    assert len(pr) == len(mine), (nm, pr, mine)
    if any(k[0] == "unresolved" for k in pr):
        unres += 1
        assert all(s[0] > 2500 for s in sizes), (nm, sizes)
        print(nm, G, "first implementation: undecided (> 2500); second:", mine, sizes, flush=True); continue
    assert sorted(info["reps"][k]["cls"] for k in pr) == sorted(s[0] for s in sizes), (nm, sizes)
    assert a2b.setdefault(pr, mine) == mine and b2a.setdefault(mine, pr) == pr, (nm, "partition differs")
    print(nm, G, "ok", mine, sizes, f"{time.time()-t0:.0f}s", flush=True)
print(f"compared {n} types ({unres} undecided by the first implementation, class > 2500): all agree; {len(a2b)} different outcomes")
