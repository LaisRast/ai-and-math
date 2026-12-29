"""
random_order.py -- p7-q-unique (last paragraph of p7-sec-two): reduce types with g_2 = G in random
order and compare the multiset of prime classes with the one of the deterministic run
(census_classes.py G).

Random choice among ALL reducing steps (every missing tetrahedron of the structure and of the
polar, every move with q >= 1); with probability 0.3 a random flip is made first even when a
reducing step exists; when only flips exist, a random walk in the flip class, with a full search
of the class after 300 steps.

  python3 random_order.py G NSAMPLE REPS SECONDS [SEED=1]      NSAMPLE = 0: all types

Needs output/census_g{G}.pkl and output/state_g{G}.pkl, and output/state_g2.pkl.
Expected output: `g2 = G: N types x REPS random reductions, seed .., ..s; types with a different
multiset of prime classes: 0; {...}`.  The run stops after SECONDS, so N depends on the machine
if the limit is reached.  Runs for the text: `2 6000 3 330 1` (6000 types, 285 s) and `1 0 2 200 1`
(all 20299 types, 176 s).
"""
import os, sys, pickle, random, time
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp
from paths import output_file
G = int(sys.argv[1]); NS = int(sys.argv[2]); REPS = int(sys.argv[3]); LIM = float(sys.argv[4])
SEED = int(sys.argv[5]) if len(sys.argv) > 5 else 1
rng = random.Random(SEED)
items = pickle.load(open(output_file(f"census_g{G}.pkl"), "rb"))
D, res = pickle.load(open(output_file(f"state_g{G}.pkl"), "rb"))[:2]
D.verbose = False
# classes are identified through D.member (complete prime classes of the deterministic runs)
D2 = pickle.load(open(output_file("state_g2.pkl"), "rb"))[0] if G != 2 else D
kD = fp.canon(fp.product_of_triangles())
stat = Counter()

def class_of(X, k):
    """Class id if X lies in a known prime class, else None."""
    return D.member.get(k)

def full_class(X, k):
    """Search the whole flip class: returns (members with a reducing step) or registers a new prime class."""
    seen = {k: X}; fr = [X]
    while fr:
        nx = []
        for Y in fr:
            for mv in fp.moves(Y):
                if mv[3] == 0:
                    kz = fp.canon(mv[2])
                    if kz not in seen:
                        seen[kz] = mv[2]; nx.append(mv[2])
        fr = nx
    red = [Y for Y in seen.values() if fp.has_reducing_step(Y)]
    if not red:
        cid = len(D.classes)
        D.classes.append(dict(g2=fp.g2(X), size=len(seen), complete=True, members=list(seen)))
        for kk in seen: D.member[kk] = cid
        stat["new prime class found by the random run"] += 1
    return red

def rand_outcome(S):
    todo = [S]; out = []
    while todo:
        X = todo.pop()
        if fp.is_simplex(X):
            continue
        walk = 0
        while True:
            k = fp.canon(X)
            c = D.member.get(k)
            if c is not None:
                out.append(c); break
            steps = fp.reducing_steps(X)
            fl = [m[2] for m in fp.moves(X) if m[3] == 0]
            if steps and (not fl or rng.random() < 0.7):
                todo.extend(rng.choice(steps)); stat["reducing steps"] += 1; break
            if not fl:
                raise RuntimeError("no step, no flip, not in a known prime class")
            walk += 1; stat["flips"] += 1
            if walk > 300 and not steps:
                red = full_class(X, k)
                stat["full class searches"] += 1
                if red:
                    X = rng.choice(red); walk = 0
                continue
            X = rng.choice(fl)
    return tuple(sorted(out))

sample = items if NS == 0 else rng.sample(items, NS)
t0 = time.time(); n = 0; bad = []
for nm, nv, fs in sample:
    if time.time() - t0 > LIM: break
    for r in range(REPS):
        o = rand_outcome((nv, fs))
        stat["reductions"] += 1
        if o != res[nm]:
            bad.append((nm, res[nm], o)); print("DIFFERENT:", nm, res[nm], o, flush=True)
    n += 1
print(f"g2 = {G}: {n} types x {REPS} random reductions, seed {SEED}, {time.time()-t0:.0f}s; "
      f"types with a different multiset of prime classes: {len(set(b[0] for b in bad))}; {dict(stat)}")
print("outcomes of the types tested:", Counter(len(res[nm]) for nm, _, _ in sample[:n]))
