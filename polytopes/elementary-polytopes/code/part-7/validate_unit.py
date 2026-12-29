"""
validate_unit.py -- comparison of the second implementation (fast_primes.py) with the first
(removal_moves.py, primes_decompose.py; Sage) on N random types with g_2 = 1 and N with g_2 = 2
(seed 7) and on up to six structures one move away from each: canonical forms (the two give the
same partition into isomorphism classes; invariance under relabelling), the list of moves with
their q, the connected sums and their summands.

  python3 validate_unit.py N

Needs output/census_g1.pkl and output/census_g2.pkl.
Expected output: `2N types: .. canonical forms compared (consistent bijection, .. classes), ..
moves and .. splittings agree` (for N = 10: `20 types: 1267 canonical forms compared (consistent
bijection, 839 classes), 1247 moves and 12 splittings agree`, 3 seconds); an assertion fails otherwise.
"""
import os, sys, pickle, random
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import primes_decompose as pd
import removal_moves as rm
import fast_primes as fp
from paths import output_file
N = int(sys.argv[1])
random.seed(7)
def to_proj(S):
    n, fs = S
    return (tuple(range(n)), tuple(frozenset(v for v in range(n) if F >> v & 1) for F in fs))
def shuffle(S):
    n, fs = S
    p = list(range(n)); random.shuffle(p)
    fs = [sum(1 << p[v] for v in range(n) if F >> v & 1) for F in fs]; random.shuffle(fs)
    return (n, tuple(fs))
pool = []
for G in (1, 2):
    items = pickle.load(open(output_file(f"census_g{G}.pkl"), "rb"))
    pool += [(nm, (n, fs)) for nm, n, fs in random.sample(items, N)]
nc = nm_ = ns = 0
c2s = {}; s2c = {}
def chk_canon(S):
    global nc
    a = fp.canon(S); b = rm.canon(to_proj(S))
    assert c2s.setdefault(a, b) == b and s2c.setdefault(b, a) == a, "canon mismatch"
    assert fp.canon(shuffle(S)) == a
    assert fp.canon(fp.from_canon(a)) == a
    nc += 1
    return b
for name, S in pool:
    chk_canon(S)
    todo = [S] + [m[2] for m in fp.moves(S)][:6]
    for X in todo:
        XP = to_proj(X)
        A = Counter((m[0], m[3], chk_canon(m[2])) for m in fp.moves(X))
        B = Counter((m[0], m[3], rm.canon(pd.relabel(m[2]))) for m in rm.moves(XP))
        assert A == B, ("moves differ", name)
        nm_ += sum(A.values())
        for Y, YP in ((X, XP), (fp.dual(X), pd.relabel(rm.dual(XP)))):
            Ts = fp.conn_sums(Y)
            T = pd.conn_sum(YP)
            assert (T is None) == (not Ts)
            if T is not None:
                Tm = sum(1 << v for v in T)
                assert Tm in Ts
                A = sorted(rm.canon(to_proj(Z)) for Z in fp.split(Y, Tm))
                B = sorted(rm.canon(Z) for Z in pd.split(YP, T))
                assert A == B
                ns += 1
print(f"{len(pool)} types: {nc} canonical forms compared (consistent bijection, {len(c2s)} classes), "
      f"{nm_} moves and {ns} splittings agree")
