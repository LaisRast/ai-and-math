"""
cell24.py -- Section 6, paragraph after Conjecture 6.4: c = 4 (and g_2 = 10) at the regular
24-cell (also [RSZ20, Prop. 5.8]).

Builds the regular 24-cell (the 24 permutations of (+-1, +-1, 0, 0)) exactly over QQ with
cell24_lib.py, computes g_2, the dimension of the stress space of Kalai's framework (asserted to
equal g_2), the incidence stresses (c = their number), and runs the checks of the proof of
Theorem 5.3 on the first MAX_STRESS basis stresses (trace identity, vertex test, local steps).
With a third argument it also computes the rank of omega -> s(omega, .) (asserted = c).

Run:    python3 cell24.py big [MAX_STRESS] [rank]       e.g.  python3 cell24.py big 4 rank
Expected output:
        24-cell built (24, 96, 96, 24) g2 10 ...
        {'name': '24-cell', 'f': (24, 96, 96, 24), 'g2': 10, 'c': 4, 'stress_dim': 10, ...,
         'rank_s': 4, 'dim_span_image': 6}
Runtime: about 2 seconds (single thread).
"""
import sys
import time
from itertools import permutations, product
from sage.all import QQ
from cell24_lib import Poly4, full_test


def cell24():
    s = set()
    for pos in permutations(range(4), 2):
        for sg in product((1, -1), repeat=2):
            v = [0] * 4
            v[pos[0]] = sg[0]
            v[pos[1]] = sg[1]
            s.add(tuple(v))
    return sorted(s)


def big():
    t = time.time()
    P = Poly4(cell24())
    print('24-cell built', P.fvec, 'g2', P.g2, '%.1fs' % (time.time() - t), flush=True)
    r = full_test(P, '24-cell', max_stress=int(sys.argv[2]) if len(sys.argv) > 2 else 2,
                  rank_test=(len(sys.argv) > 3), check_smap=1, verbose=False)
    print(r, '%.1fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    if len(sys.argv) < 2 or sys.argv[1] == 'big':
        big()
