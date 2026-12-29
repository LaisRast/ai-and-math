"""
Search, not part of any proof (Remark 5.5).
Acnode matroid (15 points, data/acnode-configurations.jsonl) -> Gale diagram with RIGID
helpers (a helper is the intersection of two lines of the configuration and lies on no other
line through two points), no doubled points.  Exact integers.

For every sign pattern with at most MAXNEED untied lines: every untied line lambda gets a helper
h = lambda n mu (mu a forced line not meeting lambda in a point of the configuration) with a sign
such that lambda and mu are tied and carry exactly (#vectors - 2) positive circuits; a helper on
two untied lines serves both.  All new collinear triples must carry no positive circuit.
The cheapest solution is written as JSON for acnode_verify.py.
Usage: python3 acnode_search_build.py INDEX MAXNEED [OUT.json]   (default generated/acnode-INDEX-MAXNEED.json)
The example of Theorem 5.1 (data/acnode-d14.json) is found by INDEX = 310, MAXNEED = 6.
"""
import itertools, json, os, sys, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from search_lib import cross, dot, det, sgn, rich_lines, circuits3, state, line_tables, prim


def main():
    idx = int(sys.argv[1]); maxneed = int(sys.argv[2])
    out = sys.argv[3] if len(sys.argv) > 3 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "generated", "acnode-%d-%d.json" % (idx, maxneed))
    os.makedirs(os.path.dirname(os.path.abspath(out)), exist_ok=True)
    D = json.loads(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "data", "acnode-configurations.jsonl")).read().splitlines()[idx])
    pts = [tuple(p) for p in D["base"]] + [tuple(D["U"])] + [tuple(x) for x in D["X"]]
    n = len(pts); lines = rich_lines(pts); T = line_tables(pts, lines)
    normal = [cross(pts[l[0]], pts[l[1]]) for l in lines]
    ptset = {prim(p) for p in pts}
    # helper candidates
    cand = {}
    for a, b in itertools.combinations(range(len(lines)), 2):
        if set(lines[a]) & set(lines[b]): continue
        h = prim(cross(normal[a], normal[b]))
        if h in ptset: continue
        on = [c for c in range(len(lines)) if dot(normal[c], h) == 0]
        if len(on) != 2: continue                       # rigid and count-neutral: exactly two lines
        cand[h] = on
    t0 = time.time(); best = None
    pats = []
    for bits in range(2**(n-1)):
        code = [1] + [1 if (bits >> q) & 1 else -1 for q in range(n-1)]
        need = [a for a, l in enumerate(lines) if T[a][tuple(code[j] for j in l)] != "tied"]
        if len(need) <= maxneed: pats.append((len(need), code, need))
    pats.sort(key=lambda t: t[0])
    print("patterns with <=", maxneed, "untied lines:", len(pats))

    def vecs_on(a, code, helpers):
        v = [(j, tuple(code[j]*x for x in pts[j])) for j in lines[a]]
        v += [("h%d" % q, hv) for q, (hv, on) in enumerate(helpers) if a in on]
        return v

    def line_ok(a, code, helpers):
        v = vecs_on(a, code, helpers)
        c = circuits3(v, normal[a])
        return state([x[0] for x in v], c) == "tied" and len(c) == len(v) - 2

    def accidental_ok(code, helpers):
        allv = [tuple(code[j]*x for x in pts[j]) for j in range(n)] + [hv for hv, on in helpers]
        m = len(allv)
        for i, j, k in itertools.combinations(range(m), 3):
            if k < n: continue
            if det(allv[i], allv[j], allv[k]) != 0: continue
            # same configuration line?
            nl = cross(allv[i], allv[j])
            if nl == (0, 0, 0): return False
            if any(cross(nl, nn) == (0, 0, 0) for nn in normal): continue
            s = (sgn(det(allv[j], allv[k], nl)), sgn(det(allv[k], allv[i], nl)), sgn(det(allv[i], allv[j], nl)))
            if s[0] == s[1] == s[2] != 0: return False
        return True

    for k, code, need in pats:
        if best is not None and best[0] <= (k + 1)//2: break
        if time.time() - t0 > 70: print("time limit"); break
        sols = []
        def rec(rem, helpers):
            if not rem:
                if accidental_ok(code, helpers): sols.append(list(helpers))
                return
            if sols and len(helpers) + 1 > len(sols[0]): pass
            a = rem[0]
            for h, on in cand.items():
                if a not in on: continue
                if any(cross(h, hv) == (0, 0, 0) for hv, _ in helpers): continue
                for sg in (1, -1):
                    hs = helpers + [(tuple(sg*x for x in h), on)]
                    if all(line_ok(c, code, hs) for c in on):
                        rec([c for c in rem if c not in on], hs)
                        if len(sols) > 3: return
        rec(need, [])
        for s in sols:
            if best is None or len(s) < best[0]:
                best = (len(s), code, s)
    if best is None:
        print("no solution"); return
    cost, code, helpers = best
    gale = [[code[j]*x for x in pts[j]] for j in range(n)] + [list(hv) for hv, on in helpers]
    full_lines = [list(l) + [n + q for q, (hv, on) in enumerate(helpers) if a in on] for a, l in enumerate(lines)]
    nb = len(D["base"])
    bidx = [pts.index(tuple(b)) for b in D["b"]]
    J = {"source_index": idx, "gale": gale, "lines": full_lines, "base": list(range(nb)), "U": nb, "X": [nb+1, nb+2, nb+3],
         "b": bidx, "a": D["a"], "helpers": list(range(n, n + cost))}
    json.dump(J, open(out, "w"), indent=1)
    print("index", idx, "helpers", cost, "-> vertices", n + cost, "dimension", n + cost - 4, "written", os.path.basename(out))


main()
