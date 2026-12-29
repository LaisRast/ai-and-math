"""
independent_lib.py -- library of the independent re-implementation (it shares no code with removal_moves.py, primes_decompose.py or fast_primes.py, and
uses neither Sage nor a graph library; only paths.py is used, to find Firsching's files).

  parse_line, hull_facets   exact convex hull in Q^4 from Firsching's coordinates (integer
                            arithmetic): the facets as sets of vertex indices
  structures                frozensets of frozensets (the facets); g2, dual, edges, ridges,
                            fvector, check (necessary conditions for a 4-polytope)
  canon                     own canonical form (colour refinement and individualization)
  moves_I, moves_II, moves_II_via_dual, all_moves; missing_tets, split, splittings

Not run directly.  Used by independent_load.py, independent_reduce.py, independent_four.py,
independent_census_checks.py, independent_check_g2_2.py.
"""
import os, re, sys
from fractions import Fraction
from itertools import combinations
from math import lcm
from collections import Counter, deque

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import firsching_file, output_file  # noqa: E402

HEAD = re.compile(r'^\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])\s*$')

def parse_line(line):
    m = HEAD.match(line)
    assert m, line[:80]
    f = tuple(int(m.group(i)) for i in (1, 2, 3, 4))
    f03 = int(m.group(5))
    s = re.sub(r'QQ\((\d+)\)', r'\1', m.group(6))
    assert 'Q' not in s
    pts = []
    for row in s[2:-2].split('], ['):
        pts.append([Fraction(x.strip()) for x in row.split(',')])
        assert len(pts[-1]) == 4
    return f, f03, pts

def det3(a, b, c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0]) + a[2]*(b[0]*c[1]-b[1]*c[0]))

def hull_facets(pts):
    """Exact facets (as frozensets of point indices) of conv of points in Q^4.
    Returns (facets, normals) where normals are (n, c) integer with n.x <= c on P."""
    D = 1
    for p in pts:
        for x in p:
            D = lcm(D, x.denominator)
    P = [[int(x*D) for x in p] for p in pts]
    n = len(P)
    found = {}
    masks = []
    for sub in combinations(range(n), 4):
        sm = 0
        for i in sub: sm |= 1 << i
        if any(sm & m == sm for m in masks):
            continue
        p0 = P[sub[0]]
        a, b, c = ([P[j][k]-p0[k] for k in range(4)] for j in sub[1:])
        nor = []
        for k in range(4):
            idx = [t for t in range(4) if t != k]
            d = det3([a[t] for t in idx], [b[t] for t in idx], [c[t] for t in idx])
            nor.append(d if k % 2 == 0 else -d)
        if not any(nor):
            continue
        c0 = sum(nor[k]*p0[k] for k in range(4))
        pos = neg = False
        zero = []
        for i in range(n):
            s = sum(nor[k]*P[i][k] for k in range(4)) - c0
            if s > 0: pos = True
            elif s < 0: neg = True
            else: zero.append(i)
            if pos and neg: break
        if pos and neg:
            continue
        assert pos or neg, 'points not full-dimensional'
        F = frozenset(zero)
        if F not in found:
            if pos:
                nor = [-x for x in nor]; c0 = -c0
            found[F] = ([Fraction(x) for x in nor], Fraction(c0, D))
            m = 0
            for i in zero: m |= 1 << i
            masks.append(m)
    return found

# ---------- combinatorial structures: frozenset of frozensets ----------

def verts(S):
    return frozenset().union(*S)

def g2(S):
    return sum(len(F) for F in S) - 3*(len(verts(S)) + len(S)) + 10

def dual(S):
    Fs = sorted(S, key=sorted)
    return frozenset(frozenset(i for i, F in enumerate(Fs) if v in F) for v in verts(S))

def is_simplex(S):
    return len(S) == 5 and len(verts(S)) == 5

def edges(S):
    V = sorted(verts(S))
    E = set()
    for u, v in combinations(V, 2):
        cl = None
        for F in S:
            if u in F and v in F:
                cl = F if cl is None else cl & F
                if len(cl) == 2: break
        if cl is not None and len(cl) == 2:
            E.add(frozenset((u, v)))
    return E

def ridges(S):
    R = set()
    for F, G in combinations(S, 2):
        I = F & G
        if len(I) >= 3:
            R.add(I)
    return R

def fvector(S):
    return (len(verts(S)), len(edges(S)), len(ridges(S)), len(S))

class Bad(Exception):
    pass

def check(S):
    """necessary conditions for being the vertex-facet structure of a 4-polytope"""
    Fl = list(S)
    V = verts(S)
    for F in Fl:
        if len(F) < 4: raise Bad('small facet')
    for F, G in combinations(Fl, 2):
        if F <= G or G <= F: raise Bad('nested facets')
    for v in V:
        if sum(v in F for F in Fl) < 4: raise Bad('vertex in <4 facets')
    E = edges(S)
    R = ridges(S)
    for r in R:
        if sum(r <= F for F in Fl) != 2: raise Bad('ridge not in exactly 2 facets')
    for r1, r2 in combinations(R, 2):
        if r1 < r2 or r2 < r1: raise Bad('nested ridges')
    for r in R:
        er = [e for e in E if e <= r]
        if len(er) != len(r): raise Bad('ridge not polygon')
        for v in r:
            if sum(v in e for e in er) != 2: raise Bad('ridge not polygon (deg)')
    for F in Fl:
        rF = [r for r in R if r <= F]
        eF = [e for e in E if e <= F]
        if len(F) - len(eF) + len(rF) != 2: raise Bad('facet Euler')
        for e in eF:
            if sum(e <= r for r in rF) != 2: raise Bad('edge of facet not in 2 ridges of facet')
    for e in E:
        # edge link: facets around an edge form one cycle (count: #facets = #ridges at e)
        if sum(e <= F for F in Fl) != sum(e <= r for r in R): raise Bad('edge link')
        if sum(e <= F for F in Fl) < 3: raise Bad('edge in <3 facets')
    if len(V) - len(E) + len(R) - len(Fl) != 0: raise Bad('Euler')
    return True

# ---------- canonical form ----------
_canon_cache = {}

def canon(S):
    r = _canon_cache.get(S)
    if r is not None: return r
    V = list(verts(S))
    Fl = [tuple(F) for F in S]
    inc = {v: [] for v in V}
    for i, F in enumerate(Fl):
        for v in F: inc[v].append(i)
    def refine(col):
        ncl = len(set(col.values()))
        while True:
            fcol = [tuple(sorted(col[v] for v in F)) for F in Fl]
            sig = {v: (col[v], tuple(sorted(fcol[i] for i in inc[v]))) for v in V}
            rank = {s: i for i, s in enumerate(sorted(set(sig.values())))}
            col = {v: rank[sig[v]] for v in V}
            if len(rank) == ncl: return col
            ncl = len(rank)
    best = [None]
    def search(col):
        col = refine(col)
        cells = {}
        for v, c in col.items(): cells.setdefault(c, []).append(v)
        if len(cells) == len(V):
            form = tuple(sorted(tuple(sorted(col[v] for v in F)) for F in Fl))
            if best[0] is None or form < best[0]: best[0] = form
            return
        c = min((len(vs), c) for c, vs in cells.items() if len(vs) > 1)[1]
        for v in cells[c]:
            col2 = {u: 2*k+1 for u, k in col.items()}
            col2[v] -= 1
            search(col2)
    search({v: 0 for v in V})
    _canon_cache[S] = best[0]
    return best[0]

def from_canon(key):
    return frozenset(frozenset(F) for F in key)

# ---------- moves ----------

def nbrs(S, v, E=None):
    if E is None: E = edges(S)
    return frozenset(u for e in E if v in e for u in e if u != v)

def move_I(S, v, E=None):
    """returns (q, newS). v must lie in exactly 4 facets."""
    at = [F for F in S if v in F]
    assert len(at) == 4
    N = nbrs(S, v, E)
    assert len(N) == 4, 'simple vertex without 4 neighbours'
    assert N not in S
    q = sum(len(F) == 4 for F in at)
    new = set(F for F in S if v not in F)
    for F in at:
        if len(F) > 4: new.add(F - {v})
    assert N not in new
    new.add(N)
    return q, frozenset(new)

def moves_I(S):
    if is_simplex(S): return []
    E = edges(S)
    out = []
    for v in verts(S):
        if sum(v in F for F in S) == 4:
            q, T = move_I(S, v, E)
            out.append(('I', v, q, T))
    return out

def fresh(S):
    return max(verts(S)) + 1

def move_II_direct(S, F):
    assert F in S and len(F) == 4
    adj = [G for G in S if G != F and len(G & F) == 3]
    assert len(adj) == 4
    gone = frozenset(u for u in F if sum(u in G for G in S) == 4)
    w = fresh(S)
    new = set()
    for G in S:
        if G == F: continue
        if G in adj: new.add((G - gone) | {w})
        else:
            assert not (G & gone)
            new.add(G)
    assert len(new) == len(S) - 1
    return len(gone), frozenset(new)

def moves_II(S):
    if is_simplex(S): return []
    return [('II', F) + move_II_direct(S, F) for F in S if len(F) == 4]

def moves_II_via_dual(S):
    D = dual(S)
    return [('II', v, q, dual(T)) for (_, v, q, T) in moves_I(D)]

def all_moves(S):
    return moves_I(S) + moves_II(S)

# ---------- connected sums ----------

def missing_tets(S):
    R = ridges(S)
    tri = [r for r in R if len(r) == 3]
    triset = set(tri)
    out = set()
    for a, b in combinations(tri, 2):
        if len(a & b) == 2:
            T = a | b
            if T in S or T in out: continue
            if all(frozenset(t) in triset for t in combinations(T, 3)):
                out.add(T)
    return out

def split(S, T):
    Tt = set(frozenset(t) for t in combinations(T, 3))
    Fl = list(S)
    comp = {}
    ncomp = 0
    for F in Fl:
        if F in comp: continue
        comp[F] = ncomp
        st = [F]
        while st:
            A = st.pop()
            for B in Fl:
                if B not in comp:
                    I = A & B
                    if len(I) >= 3 and I not in Tt:
                        comp[B] = ncomp; st.append(B)
        ncomp += 1
    assert ncomp == 2, 'splitting does not give 2 components: %d' % ncomp
    parts = []
    for c in (0, 1):
        P = frozenset([F for F in Fl if comp[F] == c] + [T])
        parts.append(P)
    V1, V2 = verts(parts[0]), verts(parts[1])
    assert V1 & V2 == T and (V1 | V2) == verts(S)
    assert g2(parts[0]) + g2(parts[1]) == g2(S)
    return parts

def splittings(S):
    """list of (which, [P1,P2]) for S ('P') and its polar ('D'); summands of the polar are polarised back"""
    out = []
    for T in missing_tets(S):
        out.append(('P', split(S, T)))
    D = dual(S)
    for T in missing_tets(D):
        out.append(('D', [dual(X) for X in split(D, T)]))
    return out
