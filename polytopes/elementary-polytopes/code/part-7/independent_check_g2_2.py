"""
independent_check_g2_2.py -- p7-thm-two with independent code (independent_lib.py,
independent_reduce.py; exact hulls, own canonical form): the outcome of all types with outcome
`D + D` (127), of all with outcome P1 = E (17), and of NRANDOM random further types whose class
has at most 700 members, compared with the table of outcomes TYPES_TSV.  Compared: the number of
prime classes, the g_2 of each and the size of its flip class (sizes from p7-tab-classes).

  python3 independent_check_g2_2.py [NRANDOM=300] [SEED=1] [TYPES_TSV=data/28-types.tsv.xz]

(use output/types.tsv for the table written by classes_tables.py).
Expected output: `checked 444 of which D + D 127 E 17 random 300 bad 0 time .. s stats
{'terminal classes': 14, 'splits': 126, 'flip searches': 192, 'reducing moves': 494} max flip
search 946`
(the numbers after `stats` depend on the random sample: with the default SEED = 1 they are 119 splits, 225 flip searches, 500
reducing moves, max flip search 1013).
Runtime: about 15 seconds.
"""
import lzma
import sys, random, time
from independent_lib import *
from independent_reduce import Reducer
from paths import data_file
SIZE = {}  # class sizes from the report table
for row in """P1 2;P2 28;P3 182;P4 40;P5 216;P6 184;P7 292;P8 19;P9 640;P10 612;P11 124;P12 76;P13 50;
P17 192;P18 156;P19 43;P20 43;P24 80;P25 537;P27 537;P32 26;P33 192""".replace('\n', '').split(';'):
    a, b = row.split(); SIZE[a] = int(b)
NRANDOM = int(sys.argv[1]) if len(sys.argv) > 1 else 300
SEED = int(sys.argv[2]) if len(sys.argv) > 2 else 1
TYPES = sys.argv[3] if len(sys.argv) > 3 else data_file('28-types.tsv.xz')
rows = [l.rstrip('\n').split('\t') for l in lzma.open(TYPES, 'rt')][1:]
rng = random.Random(SEED)
dd = [r for r in rows if r[3] == 'D + D']
e = [r for r in rows if r[3] == 'P1']
rest = [r for r in rows if r[3] in SIZE and r[3] != 'P1']
sample = rng.sample(rest, NRANDOM)
want = {r[0]: r[3] for r in dd + e + sample}
lines = {}
for n in (7, 8, 9):
    need = {int(k.split('-')[1]) for k in want if k.startswith('%d-' % n)}
    with open(firsching_file(n)) as fh:
        for ln, line in enumerate(fh, 1):
            if ln in need: lines[(n, ln)] = line
R = Reducer('split'); t = time.time(); bad = 0; done = 0
for name, out in sorted(want.items()):
    n, ln = map(int, name.split('-'))
    f, f03, pts = parse_line(lines[(n, ln)])
    S = frozenset(hull_facets(pts).keys())
    assert fvector(S) == f and f03 - 3 * (f[0] + f[3]) + 10 == 2, name
    r = R.reduce(S)
    got = sorted((g2(from_canon(c)), len(R.classes[c]), m) for c, m in r.items())
    if out == 'D + D': ok = got == [(1, 4, 2)]
    else: ok = got == [(2, SIZE[out], 1)]
    done += 1
    if not ok: bad += 1; print('BAD', name, out, got, flush=True)
print('checked', done, 'of which D + D', len(dd), 'E', len(e), 'random', len(sample), 'bad', bad,
      'time %.0f s' % (time.time() - t), 'stats', dict(R.stats), 'max flip search', R.maxbfs)
