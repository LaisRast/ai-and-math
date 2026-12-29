"""
all_outcomes.py -- p7-q-unique (last paragraph of p7-sec-two): for every type with g_2 = G and at
most 9 vertices (in order of increasing f_0 + f_3) the SET of all multisets of prime classes that
can be obtained by any sequence of flips, moves with q >= 1 and splittings (of the structure or
of the polar).  Recursion over whole flip classes:
  A(class) = union over the members Y and over all reducing steps of Y of the sums of A(pieces);
  A(class) = {class} if no member has a reducing step.
Prime classes are named by the smallest canonical form of a member.

  python3 all_outcomes.py G SECONDS [MAXLEVEL]

stops after SECONDS or when all types with f_0 + f_3 <= MAXLEVEL are done.  Needs
output/census_g{G}.pkl.  Checkpoints: output/allout_g{G}.pkl and output/allout_memo.pkl (shared
by G = 1 and G = 2); a run is continued by the same command.
Expected output: `g2 = G: N/.. types done (up to f0 + f3 = L...); ...`, `types with more than one
possible multiset of prime classes: 0 []`, `sizes of the sets of outcomes: Counter({1: N})`.
With MAXLEVEL = 23: N = 17321 for G = 1 and N = 27561 for G = 2 (the numbers of the text), in
381 and 1044 seconds, when G = 1 is run first and G = 2 after it, starting without checkpoints.
"""
import sys, pickle, time, os, hashlib, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp
from paths import output_file
G = int(sys.argv[1]); LIM = float(sys.argv[2])
MAXLEVEL = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
ST = output_file(f"allout_g{G}.pkl")
SHARED = output_file("allout_memo.pkl")
items = pickle.load(open(output_file(f"census_g{G}.pkl"), "rb"))
order = sorted(range(len(items)), key=lambda i: (items[i][1] + len(items[i][2]), i))
memo, sets, setid, primes = ({}, [], {}, {})
if os.path.exists(SHARED):
    memo, sets, setid, primes = pickle.load(open(SHARED, "rb"))
res, pos, used = ({}, 0, 0.0)
if os.path.exists(ST):
    res, pos, used = pickle.load(open(ST, "rb"))
stat = dict(classes=0, members=0, maxclass=0)

def dig(k):
    return hashlib.blake2b(repr(k).encode(), digest_size=14).digest()

def intern(s):
    s = frozenset(s)
    i = setid.get(s)
    if i is None:
        i = setid[s] = len(sets); sets.append(s)
    return i

def A(X):
    if fp.is_simplex(X):
        return intern({()})
    k = fp.canon(X); d = dig(k)
    r = memo.get(d)
    if r is not None:
        return r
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
    stat["classes"] += 1; stat["members"] += len(seen); stat["maxclass"] = max(stat["maxclass"], len(seen))
    outs = set()
    for Y in seen.values():
        for step in fp.reducing_steps(Y):
            parts = [sets[A(Z)] for Z in step]
            for combo in itertools.product(*parts):
                outs.add(tuple(sorted(sum(combo, ()))))
    if not outs:
        name = min(seen)
        pid = primes.setdefault(name, (len(primes), fp.g2(X), len(seen)))[0]
        outs = {(pid,)}
    r = intern(outs)
    for kk in seen:
        memo[dig(kk)] = r
    return r

t0 = time.time()
while pos < len(order) and time.time() - t0 < LIM:
    nm, n, fs = items[order[pos]]
    if n + len(fs) > MAXLEVEL:
        break
    res[nm] = A((n, fs)); pos += 1
    if pos % 1000 == 0:
        print(f"# {pos} types, level {n + len(fs)}, {time.time()-t0+used:.0f}s, memo {len(memo)}, {stat}", flush=True)
used += time.time() - t0
pickle.dump((memo, sets, setid, primes), open(SHARED, "wb"))
pickle.dump((res, pos, used), open(ST, "wb"))
lvl = items[order[pos - 1]][1] + len(items[order[pos - 1]][2]) if pos else 0
multi = [nm for nm, r in res.items() if len(sets[r]) > 1]
print(f"g2 = {G}: {pos}/{len(order)} types done (up to f0 + f3 = {lvl}{'' if pos == len(order) or items[order[pos]][1] + len(items[order[pos]][2]) > lvl else ', incomplete level'}); "
      f"time {used:.0f}s; structures in memo {len(memo)}; prime classes {len(primes)}; this run {stat}")
print(f"types with more than one possible multiset of prime classes: {len(multi)}", multi[:20])
from collections import Counter
print("sizes of the sets of outcomes:", Counter(len(sets[r]) for r in res.values()))
print("outcome sets:", Counter(tuple(sorted(tuple((primes_g, ) for primes_g in o) for o in sets[r])) for r in res.values()).most_common(60))
