"""
cut_corank.py -- p2-prop-cut-c, sentence after its proof: the corank c of the incidence
equations is additive under a cut along a section, c(P) = c(Q_1) + c(Q_2), computed in exact
arithmetic for all 889 sections with m >= 1 of the 126 obstructed types of p7-thm-obstructed and of
8-672 and of their polars, at the realizations of [Fir20].  Needs Sage (exact ranks over Q).

  python3 cut_corank.py [START END]

Types: 8-672 and the 126 types of data/02b-leftovers.tsv with corank > 0 (START END: only the
types START..END-1 of this list of 127; then no table is written and the totals are not tested).
For each type P and for its polar P* (realized as the polar of the translate of P with the
barycentre of the vertices at the origin): all sections T (gsec.sections) with their number m
of triangles that are not 2-faces; the pieces Q_k = conv(vertices on side k and T), that is, P
cut by the hyperplane of T; c of P, Q_1, Q_2 = number of incidences minus the rank of the
Jacobian of the equations <H_j, V_i> = 0 (exact rank over Q, Sage).  The facets come from an
exact convex hull (independent_lib.hull_facets).  Tested on the way: c(P) is the corank of
data/02b-leftovers.tsv (0 for 8-672) and c(P*) = c(P); the hull of each piece is the
combinatorial piece of gsec.py (fast_primes.canon) and has T as a facet; g_2 is additive.
A section is essential if both pieces have g_2 >= 1.
Writes output/cut_corank_table.md: one row for each section with m >= 1 (type, f = (f_0, f_3),
g_2, the section, m, essential, c(P), (f_0, f_3), g_2, c of Q_1 and of Q_2, the sum, relation).
Expected output: 127 lines `# n-line done, ...`; `127 types; 893 sections of P and P*, 889 of
them with m >= 1`; the sections with m >= 1 by group: `obstructed, P: 31`, `obstructed, P*:
848`, `8-672, P: 1`, `8-672, P*: 9`; `m = 1: 8`, `m = 2: 9`, `m = 3: 76`, `m = 4: 796`;
`essential: 2 ['8-672', '8-672*']`; `failures of additivity: 0`; last line
`cut_corank.py: c(P) = c(Q_1) + c(Q_2) for all 889 sections with m >= 1 (879 with c(P) = 1,
10 with c(P) = 0): True`.  Exit status 1 if not.
Runtime: about 1 minute.
"""
import sys, time
from collections import Counter
from fractions import Fraction
from sage.all import QQ, matrix
import independent_lib as il, fast_primes as fp, gsec
from paths import data_file, firsching_file, output_file

t0 = time.time()


def corank(pts):
    """(c, facets as frozensets of indices, f03, g2, facet forms) of conv(pts); pts must be the vertices"""
    found = il.hull_facets(pts)
    Fl = sorted(found, key=sorted)
    n = len(pts)
    assert set().union(*Fl) == set(range(n)), "a point is not a vertex"
    V = [list(p) + [Fraction(1)] for p in pts]
    H = [[-x for x in found[F][0]] + [found[F][1]] for F in Fl]
    inc = [(i, j) for j, F in enumerate(Fl) for i in sorted(F)]
    for j, F in enumerate(Fl):
        for i in range(n):
            s = sum(a * b for a, b in zip(H[j], V[i]))
            assert (s == 0) == (i in F) and s >= 0
    nH = len(H)
    ent = {}
    for r, (i, j) in enumerate(inc):
        for k in range(5):
            if H[j][k] != 0: ent[(r, i * 5 + k)] = QQ(H[j][k])
            if V[i][k] != 0: ent[(r, (n + j) * 5 + k)] = QQ(V[i][k])
    J = matrix(QQ, len(inc), (n + nH) * 5, ent, sparse=True)
    c = len(inc) - J.rank()
    return c, Fl, len(inc), len(inc) - 3 * (n + nH) + 10, H


def polar_points(pts, H):
    """vertices of the polar of P - barycentre: for the facet form h = (a, b), a.x + b >= 0, the point -a / (a.z + b)"""
    n = len(pts)
    z = [sum(p[k] for p in pts) / n for k in range(4)]
    out = []
    for h in H:
        b = sum(h[k] * z[k] for k in range(4)) + h[4]
        assert b > 0
        out.append([-h[k] / b for k in range(4)])
    return out


todo = [(8, 672, 0)]
for l in open(data_file("02b-leftovers.tsv")).read().split("\n")[1:]:
    c = l.split("\t")
    if len(c) > 6 and int(c[6]) > 0: todo.append((int(c[0]), int(c[1]), int(c[6])))
ntypes = len(todo)
partial = len(sys.argv) > 2
if partial: todo = todo[int(sys.argv[1]):int(sys.argv[2])]
L = {n: open(firsching_file(n)).read().split("\n") for n in sorted({t[0] for t in todo})}
rows = []
for n, ln, cexp in todo:
    f, f03, pts0 = il.parse_line(L[n][ln - 1])
    c0, Fl0, i0, g0, H0 = corank(pts0)
    assert i0 == f03 and c0 == cexp, (n, ln, c0, cexp)
    for which, pts in (("P", pts0), ("P*", polar_points(pts0, H0))):
        cP, Fl, inc, g, H = corank(pts)
        assert cP == c0 and g == g0
        if which == "P*":
            assert len(pts) == len(Fl0) and len(Fl) == len(pts0)
        S = (len(pts), tuple(sum(1 << v for v in F) for F in Fl))
        adj = gsec.edges(S)
        for sec in gsec.sections(S, adj):
            T, m = sec[0], sec[1]
            assert sec[6] == 2
            comps = gsec.components(S[0], adj, T)
            Tl = [v for v in range(S[0]) if T >> v & 1]
            pc = []
            for side, Qc in zip(comps, (sec[2], sec[3])):
                idx = [v for v in range(S[0]) if (side | T) >> v & 1]
                cq, Fq, incq, gq, _ = corank([pts[v] for v in idx])
                Sq = (len(idx), tuple(sum(1 << v for v in F) for F in Fq))
                assert fp.canon(Sq) == fp.canon(Qc), "the hull of the piece is not the combinatorial piece"
                assert frozenset(idx.index(v) for v in Tl) in Fq
                pc.append(dict(c=cq, f=(len(idx), len(Fq)), g2=gq))
            assert pc[0]["g2"] + pc[1]["g2"] == g
            rows.append(dict(name=f"{n}-{ln}", which=which, f=(S[0], len(S[1])), g2=g, T=Tl, m=m, c=cP, pieces=pc,
                             essential=pc[0]["g2"] >= 1 and pc[1]["g2"] >= 1))
    print(f"# {n}-{ln} done, {time.time()-t0:.0f} s, sections {len(rows)}", flush=True)

head = ("| type | f | g2 | section | m | essential | c(P) | f, g2, c of Q_1 | f, g2, c of Q_2 | c(Q_1) + c(Q_2) | relation |\n"
        "|---|---|---|---|---|---|---|---|---|---|---|\n")
table = [head]
grp, bym, bycp, ess, fails = Counter(), Counter(), Counter(), [], []
sel = [r for r in rows if r["m"] >= 1]
for r in sel:
    p, q = r["pieces"]
    s = p["c"] + q["c"]
    rel = "additive" if s == r["c"] else ("c(P) > sum" if r["c"] > s else "c(P) < sum")
    star = "*" if r["which"] == "P*" else ""
    grp[("8-672" if r["name"] == "8-672" else "obstructed", r["which"])] += 1
    bym[r["m"]] += 1
    bycp[r["c"]] += 1
    if r["essential"]: ess.append(r["name"] + star)
    if s != r["c"]: fails.append((r["name"] + star, r["T"]))
    table.append(f"| {r['name']}{star} | {r['f']} | {r['g2']} | {r['T']} | {r['m']} | {'yes' if r['essential'] else 'no'} "
                 f"| {r['c']} | {p['f']}, {p['g2']}, {p['c']} | {q['f']}, {q['g2']}, {q['c']} | {s} | {rel} |\n")

print(f"{len(todo)} types{' (of %d)' % ntypes if partial else ''}; {len(rows)} sections of P and P*, "
      f"{len(sel)} of them with m >= 1")
print("sections with m >= 1:")
for g in ("obstructed", "8-672"):
    for w in ("P", "P*"):
        print(f"  {g}, {w}: {grp[(g, w)]}")
for m in (1, 2, 3, 4):
    print(f"  m = {m}: {bym[m]}")
print("  c(P) = 1:", bycp[1], "; c(P) = 0:", bycp[0], "; other values:", sum(v for k, v in bycp.items() if k not in (0, 1)))
print(f"  essential: {len(ess)} {ess}")
print(f"  failures of additivity: {len(fails)} {fails if fails else ''}".rstrip())
if partial:
    print(f"cut_corank.py: partial run, types {sys.argv[1]}..{int(sys.argv[2]) - 1}; additive for all "
          f"{len(sel)} sections with m >= 1: {not fails}")
    sys.exit(0 if not fails else 1)
out = output_file("cut_corank_table.md")
open(out, "w").write("".join(table))
print(f"written: output/cut_corank_table.md ({len(sel)} rows); {time.time()-t0:.0f} s")
ok = (not fails and len(sel) == 889 and bycp[1] == 879 and bycp[0] == 10 and ntypes == 127
      and grp[("obstructed", "P")] + grp[("obstructed", "P*")] == 879 and grp[("8-672", "P")] + grp[("8-672", "P*")] == 10)
print(f"cut_corank.py: c(P) = c(Q_1) + c(Q_2) for all {len(sel)} sections with m >= 1 "
      f"({bycp[1]} with c(P) = 1, {bycp[0]} with c(P) = 0): {ok}")
sys.exit(0 if ok else 1)
