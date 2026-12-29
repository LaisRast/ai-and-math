import sys; sys.path.insert(0,'.')
from exact_values import *
for h in H:
    q=val(H[h],V['c1']).inv(); H[h]=[a*q for a in H[h]]
def f4(v):
    if v.z(): return "0"
    d=float(v); assert v.sgn()==(1 if d>0 else -1)
    from math import floor,log10
    e=floor(log10(abs(d))); return f"{d:.{max(0,3-e)}f}"
N=lambda n: "vb(w)" if n=='w' else {'a':'va','b':'vB','c':'vc','d':'vd','v':'vv'}[n[0]]+f"({n[1:]})"
# which extra points are cut off, and by which form
for p,q,h in(('a0','b1','h0'),('b1','c2','h0'),('a2','d2','h0'),('b3','a4','h2')):
    y,_=meet(p,q,H[h]); print('point of',h,'on',p,q,'negative for',[g for g in H if val(H[g],y).sgn()<0],file=sys.stderr)
out='''#import "../preamble.typ": *

#heading(numbering: none)[Appendix: the signs in @lem-X0]

This appendix lists the numbers whose signs are used in the proof of @lem-X0. We scale the five forms such that $h_j (vc(1)) = 1$, and the new points such that they are the sums in @tab-new-points. @tab-form-values gives the values of the forms. The last rows contain the four negative values in @eq-negative. All numbers lie in $QQ(xi)$. The signs were determined exactly, and the tables show the numbers rounded to four significant digits. A zero in the table is an exact zero; these are the $35$ incidences in @tab-X0.

#figure(
  table(columns: 6, align: left, inset: (x: 7pt, y: 3pt), stroke: none, table.hline(stroke: 0.5pt),
    [point], [$t$], [point], [$t$], [point], [$t$], table.hline(stroke: 0.3pt),
'''
o=['v0','v1','v2','v3','w','v4','v5','v6','v7','v8','v9','v10']
for r in range(4):
    out+='    '+' '.join(f"${N(n)} = {N(T[n][0])} + t {N(T[n][1])}$, ${f4(T[n][2])}$," for n in(o[r],o[r+4],o[r+8]))+'\n'
out+='''    table.hline(stroke: 0.5pt)),
  kind: table,
  caption: [The new points. The vectors $va(i), vB(i), vc(i), vd(i)$ are scaled as in @eq-points.],
) <tab-new-points>

#figure(
  {
    set text(size: 8.8pt)
    table(columns: 12, column-gutter: (0pt,) * 5 + (14pt,) + (0pt,) * 5, align: (x, y) => if x == 0 or x == 6 { left } else { right }, inset: (x: 4.6pt, y: 2.8pt), stroke: none, table.hline(stroke: 0.5pt),
    [], $h_0$, $h_1$, $h_2$, $h_3$, $h_4$, [], $h_0$, $h_1$, $h_2$, $h_3$, $h_4$, table.hline(stroke: 0.3pt),
'''
names=[n for n in V if n not in('a2','b1','b3','w')]
names=[n for c in 'abcdv' for n in names if n[0]==c]; assert len(names)==29
rows=[(n,[f4(val(H[h],V[n])) for h in H]) for n in names]
rows+=[(n,[f4(val(H[h],V[n])) if (h,n) in{('h0','a2'),('h0','b1'),('h2','b3'),('h4','w')} else '' for h in H]) for n in('a2','b1','b3','w')]
def cell(r): return f"${N(r[0])}$, "+' '.join(f"${c}$," if c else "[]," for c in r[1])
L=rows[:17];R=rows[17:]
for i in range(17):
    if i==12: out+='    table.hline(start: 6, stroke: 0.2pt),\n'
    out+='    '+cell(L[i])+' '+(cell(R[i]) if i<len(R) else '[], [], [], [], [], [],')+'\n'
out+='''    table.hline(stroke: 0.5pt))
  },
  kind: table,
  caption: [The values of $h_0, ..., h_4$ at the $29$ vertices of $X_0$, and the negative values at the points that are cut off.],
) <tab-form-values>
'''
open(sys.argv[1],'w').write(out)
