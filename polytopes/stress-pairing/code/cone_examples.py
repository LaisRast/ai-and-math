"""
The cone formula (cone_formula.py) against the cellular definition (lk_random.py) for 23 polytopes (seven
named examples, the 16 types with at most 7 vertices and g_2 >= 1) with 3 charts and apexes each.

  python3 cone_examples.py                (8 seconds; needs gmpy2 and the downloaded lists)
"""
import re, time, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paths
from lk_random import *
from cone_formula import check
from examples import EXAMPLES
HEAD = re.compile(r'^\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])\s*$')
t=time.time(); allr=[]; npol=0
for name,f in EXAMPLES: allr+=check(name, f()); npol+=1
for n in (6,7):
    for ln,line in enumerate(open(paths.firsching_file(n)),1):
        m=HEAD.match(line); f=[int(m.group(i)) for i in (1,2,3,4)]; f03=int(m.group(5))
        if f03-3*(f[0]+f[3])+10<1: continue
        s = re.sub(r'QQ\((\d+)\)', r'\1', m.group(6))
        pts = [[Q(x.strip()) for x in row.split(',')] for row in s[2:-2].split('], [')]
        allr+=check('%d-%d'%(n,ln), cone_from_points(pts)); npol+=1
print('signs', {k: allr.count(k) for k in set(allr)}, 'time %.1f'%(time.time()-t))
ok = len(allr)>0 and allr.count('+')==len(allr)
print('cone_examples: %d polytopes, %d charts, sign + in %d: %s' % (npol, len(allr), allr.count('+'), ok))
sys.exit(0 if ok else 1)
