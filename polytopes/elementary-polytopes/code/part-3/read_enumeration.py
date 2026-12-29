"""read_enumeration.py FILE NAME_PREFIX > list.txt

Reads a list of 4-polytopes from the enumeration of Firsching [Fir20] and writes, for each polytope, a name, the
number of vertices and the facets as hexadecimal vertex masks. The data are not included here. They are available from
the author of [Fir20] at https://firsching.ch/polytopes and https://github.com/mo271/polytope-data .
Each line of an input file has the form  (f0, f1, f2, f3) f03 [[x, y, z, t], ...]  with rational coordinates.
The facets are computed from the coordinates in exact arithmetic."""
import re, sys
from fractions import Fraction as Fr
from hull import facets

for k, line in enumerate(open(sys.argv[1])):
    m = re.match(r'\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])', line.strip())
    f0, f1, f2, f3, f03 = map(int, m.groups()[:5])
    pts = [[Fr(x.strip().strip("'\"")) for x in r.split(',')] for r in re.findall(r'\[([^\[\]]+)\]', m.group(6))]
    F = facets(pts, 4)
    assert len(F) == f3 and sum(bin(x).count('1') for x in F) == f03, k
    print(f'{sys.argv[2]}{k + 1}', f0, *[format(x, 'x') for x in F])
