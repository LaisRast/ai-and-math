"""
independent_reduce.py -- p7-thm-one-census with independent code (independent_lib.py): every type with
g_2 = 1 and at most 9 vertices reduces to the class D of the four types with f_0 + f_3 = 15, for
a chosen order of the reducing steps.  Every structure that is met is tested for the necessary
conditions of independent_lib.check.  Library of independent_census_checks.py and
independent_check_g2_2.py (class Reducer).

  python3 independent_reduce.py ORDER [SEED]

ORDER = split (a splitting if there is one, else a move with q >= 1), move (the other way round),
any (all reducing steps; with SEED a random one, else the first).  The five orders:
`split`, `move`, `any 1`, `any 2`, `any 3`.
Needs output/g2_1_facets.pkl (independent_load.py).
Expected output: `g2=1 types with f0+f3=15: [((6, 4), (6, 15, 18, 9)), ((7, 8), (7, 17, 18, 8)),
((8, 5), (8, 18, 17, 7)), ((9, 1), (9, 18, 15, 6))]`, `result {True: 20299}`, `by vertex number
ok: [(6, 1), (7, 11), (8, 371), (9, 19916)]`, `terminal classes: [(4, [((6, 9), 1), ((7, 8), 1),
((8, 7), 1), ((9, 6), 1)])]`, `number bad 0`.
Runtime: about 20 seconds each (single thread).
"""
import sys, pickle, time, random
from independent_lib import *
sys.setrecursionlimit(10000)

checked = {}
def chk(S, origin=''):
    k = canon(S)
    if k not in checked:
        check(S)   # raises Bad
        checked[k] = True
    return k

class Reducer:
    def __init__(self, order='split', seed=None, cap=20000):
        self.order = order; self.rng = random.Random(seed) if seed is not None else None
        self.memo = {}       # canon -> Counter of terminal classes
        self.cls = {}        # canon -> class id (min key) for terminal flip classes
        self.classes = {}    # class id -> set of keys
        self.cap = cap
        self.stats = Counter()
        self.maxbfs = 0

    def reducing(self, S):
        """a reducing step for S, or None: ('split',[P1,P2]) or ('move',T)"""
        cands = []
        def sp():
            return [('split', parts) for _, parts in splittings(S)]
        def mv():
            return [('move', T) for (_, _, q, T) in all_moves(S) if q >= 1]
        if self.order == 'split':
            c = sp() or mv()
        elif self.order == 'move':
            c = mv() or sp()
        else:
            c = sp() + mv()
        if not c: return None
        if self.rng: return self.rng.choice(c)
        return c[0]

    def reduce(self, S):
        k = chk(S)
        if k in self.memo: return self.memo[k]
        if is_simplex(S):
            r = Counter()
        else:
            g = g2(S)
            step = self.reducing(S)
            if step is None:
                # search flip class
                seen = {k: S}; dq = deque([S]); found = None
                while dq and found is None:
                    A = dq.popleft()
                    for (_, _, q, T) in all_moves(A):
                        assert q == 0
                        assert g2(T) == g
                        kt = chk(T)
                        if kt in seen: continue
                        seen[kt] = T
                        if kt in self.memo or self.reducing(T) is not None:
                            found = T; break
                        dq.append(T)
                    if len(seen) > self.cap: raise RuntimeError('flip class cap hit')
                self.maxbfs = max(self.maxbfs, len(seen))
                if found is None:
                    cid = min(seen)
                    self.classes[cid] = set(seen)
                    r = Counter({cid: 1})
                    for kk in seen: self.memo[kk] = r
                    self.stats['terminal classes'] += 1
                else:
                    self.stats['flip searches'] += 1
                    r = self.reduce(found)
            elif step[0] == 'split':
                P1, P2 = step[1]
                assert g2(P1) + g2(P2) == g
                self.stats['splits'] += 1
                r = self.reduce(P1) + self.reduce(P2)
            else:
                T = step[1]
                assert g2(T) == g
                assert len(verts(T)) + len(T) < len(verts(S)) + len(S)
                self.stats['reducing moves'] += 1
                r = self.reduce(T)
        self.memo[k] = r
        return r

if __name__ == '__main__':
    order = sys.argv[1]; seed = int(sys.argv[2]) if len(sys.argv) > 2 else None
    data = pickle.load(open(output_file('g2_1_facets.pkl'), 'rb'))
    t = time.time()
    # the four types
    four = {key: S for key, S in data.items() if key[0] + len(S) == 15}
    print('g2=1 types with f0+f3=15:', sorted((key, fvector(S)) for key, S in four.items()))
    fourkeys = {canon(S) for S in four.values()}
    R = Reducer(order, seed)
    res = Counter(); bad = []
    for i, (key, S) in enumerate(sorted(data.items())):
        r = R.reduce(S)
        ok = (sum(r.values()) == 1 and all(R.classes[c] == fourkeys for c in r))
        res[ok] += 1
        if not ok:
            bad.append((key, sorted(map(sorted, S)), dict(r)))
        if i % 2000 == 0: print(i, key, 'time %.1f' % (time.time()-t), dict(res), flush=True)
    print('order', order, 'seed', seed)
    print('result', dict(res), 'time %.1f' % (time.time()-t))
    print('by vertex number ok:', sorted(Counter(k[0] for k in data if k not in {b[0] for b in bad}).items()))
    print('stats', dict(R.stats), 'max flip-BFS size', R.maxbfs, 'distinct structures checked', len(checked), 'memo', len(R.memo))
    print('terminal classes:', [(len(v), sorted(Counter((len(verts(from_canon(k))), len(k)) for k in v).items())) for v in R.classes.values()])
    print('max f0 seen', max(len(verts(from_canon(k))) for k in checked), 'max f3 seen', max(len(k) for k in checked))
    for b in bad[:50]: print('BAD', b)
    print('number bad', len(bad))
