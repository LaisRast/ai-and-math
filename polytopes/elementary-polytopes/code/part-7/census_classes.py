"""
census_classes.py -- p7-thm-one-census (second implementation) and p7-thm-two: reduce every type with
g_2 = G and at most 9 vertices of [Fir20] to prime classes, with fast_primes.py.  Every flip class
that is met without a reducing step is enumerated completely (no cap by default), and each of its
members is tested for reducing steps; so the classes that are reported are prime classes and their
sizes are exact.  Types are processed in order of increasing f_0 + f_3.

  python3 census_classes.py G [SECONDS=1200] [CAP]

Needs output/census_g{G}.pkl (census_incidences.py G).  Writes the checkpoint
output/state_g{G}.pkl = (Decomposer, outcome of each type, position, time used); a run that stops
at the time limit is continued by the same command.
Expected output (last line):
  G = 1: `DONE 20299/20299 types; ... classes 1; ...` and one line `class 0: g2=1 size=4
         complete=True f0+f3=15` (all types reduce to the class D).
  G = 2: `DONE 44211/44211 types; ... classes 45; ...`: 44 classes with g2=2, all `complete=True`,
         and the class D (`g2=1 size=4`).  The outcomes are evaluated by classes_analysis.py.
Runtime: G = 1 about 10 seconds, G = 2 about 3 minutes (single thread).
"""
import os
import pickle
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fast_primes as fp  # noqa: E402
from paths import output_file  # noqa: E402

if __name__ == "__main__":
    G = int(sys.argv[1])
    LIM = float(sys.argv[2]) if len(sys.argv) > 2 else 1200
    CAP = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
    ST = output_file(f"state_g{G}.pkl")
    items = pickle.load(open(output_file(f"census_g{G}.pkl"), "rb"))
    order = sorted(range(len(items)), key=lambda i: (items[i][1] + len(items[i][2]), i))
    if os.path.exists(ST):
        D, res, pos, used = pickle.load(open(ST, "rb"))
    else:
        D, res, pos, used = fp.Decomposer(cap=CAP, verbose=True), {}, 0, 0.0
    D.cap = CAP
    t0 = time.time()
    while pos < len(order) and time.time() - t0 < LIM:
        nm, n, fs = items[order[pos]]
        res[nm] = D.outcome((n, fs))
        pos += 1
        if pos % 2000 == 0:
            print(f"# {pos} types, level {n + len(fs)}, {time.time() - t0 + used:.0f}s, memo {len(D.memo)}, {D.stats}", flush=True)
    used += time.time() - t0
    pickle.dump((D, res, pos, used), open(ST, "wb"))
    print(f"DONE {pos}/{len(order)} types; total time {used:.0f}s; classes {len(D.classes)}; memo {len(D.memo)}; {D.stats}")
