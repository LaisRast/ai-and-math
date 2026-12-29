"""
Flag peeling (Section 2.5 and Theorem 3.2 (1)): a combinatorial certificate that the
incidence Jacobian of a 4-polytope has full rank at EVERY realization.  Peel the
vertex-facet incidence graph: a node may be removed if its remaining neighbours N are
independent in every realization, which is guaranteed if |N| <= 3, or |N| = 4 and some u in N
is not in the join (for facets: does not contain the meet) of the other three.
Compared with [RSZ20] Thm 4.4 (remove simple vertices and simplex facets, then peel with
|N| <= 3; column "rsz").

For each n the script runs over all types of Firsching's list with n vertices (see firsching.py)
and counts: types, types to which [RSZ20] Thm 4.4 applies, flag-peelable types.  For n <= 8 it
also computes the rank of J at the realization of the list ("full_rank") and counts the peelable
types without full rank ("bad", must be 0).  The labels n/line of the types that are not
flag-peelable are written to generated/not-flag-peelable-<n>.txt.

Usage: python3 flag_peeling.py 5 6 7 8 [9]
       python3 flag_peeling.py 9 FIRST LAST     (only lines FIRST..LAST of the 9-vertex file)
       python3 flag_peeling.py merge 9          (adds up the pieces FIRST..LAST, which must cover
                                                    the file exactly)
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from sage.all import QQ, Polyhedron  # noqa: E402
from polytope_lib import homogeneous_data, jacobian  # noqa: E402
import firsching  # noqa: E402


def peel(nV, nH, inc, rule):
    vf = [set() for _ in range(nV)]
    fv = [set() for _ in range(nH)]
    for i, j in inc:
        vf[i].add(j)
        fv[j].add(i)
    full_vf = [frozenset(s) for s in vf]
    full_fv = [frozenset(s) for s in fv]

    def ok_vertices(N):          # N: remaining vertices of a facet
        if len(N) <= 3:
            return True
        if len(N) > 4 or rule == "rsz":
            return False
        for u in N:
            rest = [x for x in N if x != u]
            common = frozenset.intersection(*[full_vf[x] for x in rest])      # facets containing the join
            join = frozenset.intersection(*[full_fv[j] for j in common])
            if u not in join:
                return True
        return False

    def ok_facets(M):
        if len(M) <= 3:
            return True
        if len(M) > 4 or rule == "rsz":
            return False
        for F in M:
            rest = [x for x in M if x != F]
            meet = frozenset.intersection(*[full_fv[x] for x in rest])
            if not meet <= full_fv[F]:
                return True
        return False

    aliveV, aliveH = set(range(nV)), set(range(nH))
    if rule == "rsz":
        aliveV = {i for i in aliveV if len(full_vf[i]) > 4}
        aliveH = {j for j in aliveH if len(full_fv[j]) > 4}
    changed = True
    while changed:
        changed = False
        for i in list(aliveV):
            if ok_facets([j for j in full_vf[i] if j in aliveH]):
                aliveV.discard(i)
                changed = True
        for j in list(aliveH):
            if ok_vertices([i for i in full_fv[j] if i in aliveV]):
                aliveH.discard(j)
                changed = True
    return not aliveV and not aliveH


def merge(n):
    import glob
    import re
    chunks = []
    for fn in glob.glob(os.path.join(HERE, "generated", f"flag-stats-{n}-*-*.json")):
        a, b = map(int, re.search(rf"flag-stats-{n}-(\d+)-(\d+)\.json$", fn).groups())
        chunks.append((a, b, fn))
    chunks.sort()
    nlines = sum(1 for l in open(firsching.path(n)) if l.strip())
    covered = [a for a, b, _ in chunks] == [1] + [b + 1 for a, b, _ in chunks[:-1]] and chunks[-1][1] >= nlines
    print("chunks:", len(chunks), "; cover lines 1 ..", nlines, "exactly:", covered)
    assert covered
    tot = {}
    notflag = []
    for a, b, fn in chunks:
        for k, v in json.load(open(fn)).items():
            tot[k] = tot.get(k, 0) + v
        notflag += [l.strip() for l in open(os.path.join(HERE, "generated", f"not-flag-peelable-{n}-{a}-{b}.txt")) if l.strip()]
    with open(os.path.join(HERE, "generated", f"not-flag-peelable-{n}.txt"), "w") as fh:
        fh.write("\n".join(notflag) + "\n")
    print(n, tot, flush=True)
    print(n, "not flag-peelable:", len(notflag), "(list in generated/)", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "merge":
        merge(int(sys.argv[2]))
        sys.exit()
    os.makedirs(os.path.join(HERE, "generated"), exist_ok=True)
    args = list(map(int, sys.argv[1:]))
    rng = None
    if len(args) == 3 and args[0] == 9:
        args, rng = [9], (args[1], args[2])
    for n in args:
        stats = dict(types=0, rsz=0, flag=0, flag_not_rsz=0)
        if n <= 8:
            stats.update(full_rank=0, bad=0)
        notflag = []
        for ln, l in enumerate(open(firsching.path(n))):
            if not l.strip():
                continue
            if rng and not rng[0] <= ln + 1 <= rng[1]:
                continue
            f, f03, pts = firsching.parse(l)
            P = Polyhedron(vertices=[[QQ(x) for x in p] for p in pts], base_ring=QQ)
            V, H, inc = homogeneous_data(P)
            assert (len(V), len(H), len(inc)) == (f[0], f[3], f03)
            a, b = peel(len(V), len(H), inc, "rsz"), peel(len(V), len(H), inc, "flag")
            stats["types"] += 1
            stats["rsz"] += a
            stats["flag"] += b
            stats["flag_not_rsz"] += b and not a
            if n <= 8:
                full = jacobian(V, H, inc).rank() == len(inc)
                stats["full_rank"] += full
                stats["bad"] += (a or b) and not full
            if not b:
                notflag.append(f"{n}/{ln + 1}")
            if n >= 9 and stats["types"] % 20000 == 0:
                print("  ...", n, stats, flush=True)
        suffix = f"-{rng[0]}-{rng[1]}" if rng else ""
        with open(os.path.join(HERE, "generated", f"not-flag-peelable-{n}{suffix}.txt"), "w") as fh:
            fh.write("\n".join(notflag) + ("\n" if notflag else ""))
        with open(os.path.join(HERE, "generated", f"flag-stats-{n}{suffix}.json"), "w") as fh:
            json.dump(stats, fh)
        print(n, ("lines %d-%d" % rng) if rng else "", stats, flush=True)
        print(n, "not flag-peelable:", len(notflag), notflag if len(notflag) <= 10 else "(list in generated/)", flush=True)
