"""
The classes C_k (Section 2.5): P - E is flag-peelable for a set E of k incidences.
Library part only (class Peeler: flag peeling with the face lattice of P, and a depth-first
search for the smallest k), used by cell24_tower.py.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


class Peeler:
    def __init__(self, nV, nH, inc):
        self.nV, self.nH = nV, nH
        vf = [set() for _ in range(nV)]
        fv = [set() for _ in range(nH)]
        for i, j in inc:
            vf[i].add(j)
            fv[j].add(i)
        self.vf = [frozenset(s) for s in vf]
        self.fv = [frozenset(s) for s in fv]

    def ind_vertices(self, N):
        if len(N) <= 3:
            return True
        if len(N) > 4:
            return False
        for u in N:
            rest = [x for x in N if x != u]
            common = frozenset.intersection(*[self.vf[x] for x in rest])
            join = frozenset.intersection(*[self.fv[j] for j in common])
            if u not in join:
                return True
        return False

    def ind_facets(self, M):
        if len(M) <= 3:
            return True
        if len(M) > 4:
            return False
        for F in M:
            rest = [x for x in M if x != F]
            meet = frozenset.intersection(*[self.fv[x] for x in rest])
            if not meet <= self.fv[F]:
                return True
        return False

    def peel(self, removed):
        """Returns (deletion order, stuck core as (aliveV, aliveH))."""
        rem = set(removed)
        aliveV, aliveH = set(range(self.nV)), set(range(self.nH))
        order = []
        changed = True
        while changed:
            changed = False
            for i in sorted(aliveV):
                if self.ind_facets([j for j in self.vf[i] if j in aliveH and (i, j) not in rem]):
                    aliveV.discard(i)
                    order.append(("v", i))
                    changed = True
            for j in sorted(aliveH):
                if self.ind_vertices([i for i in self.fv[j] if i in aliveV and (i, j) not in rem]):
                    aliveH.discard(j)
                    order.append(("h", j))
                    changed = True
        return order, (aliveV, aliveH)

    def search(self, kmax, removed=(), budget=None):
        """Depth-first search for a set E of at most kmax incidences with P - E peelable.
        Only incidences inside the stuck core can help (peeling is monotone)."""
        if budget is None:
            budget = [20000]
        order, (aV, aH) = self.peel(removed)
        if not aV and not aH:
            return list(removed)
        if kmax == 0 or budget[0] <= 0:
            return None
        cand = [(i, j) for i in sorted(aV) for j in sorted(self.vf[i]) if j in aH and (i, j) not in removed]
        # prefer incidences at nodes that are closest to being removable
        def excess(e):
            i, j = e
            di = len([y for y in self.vf[i] if y in aH and (i, y) not in removed])
            dj = len([y for y in self.fv[j] if y in aV and (y, j) not in removed])
            return min(di, dj)
        cand.sort(key=excess)
        for e in cand:
            if removed and e < removed[-1]:
                continue
            budget[0] -= 1
            r = self.search(kmax - 1, tuple(removed) + (e,), budget)
            if r is not None:
                return r
            if budget[0] <= 0:
                return None
        return None

    def min_k(self, kmax):
        for k in range(kmax + 1):
            E = self.search(k)
            if E is not None:
                return k, E
        return None, None
