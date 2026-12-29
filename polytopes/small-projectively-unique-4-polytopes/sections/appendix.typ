#import "../preamble.typ": *

#heading(numbering: none)[Appendix: the signs in @lem-X0]

This appendix lists the numbers whose signs are used in the proof of @lem-X0. We scale the five forms such that $h_j (vc(1)) = 1$, and the new points such that they are the sums in @tab-new-points. @tab-form-values gives the values of the forms. The last rows contain the four negative values in @eq-negative. All numbers lie in $QQ(xi)$. The signs were determined exactly, and the tables show the numbers rounded to four significant digits. A zero in the table is an exact zero; these are the $35$ incidences in @tab-X0.

#figure(
  table(columns: 6, align: left, inset: (x: 7pt, y: 3pt), stroke: none, table.hline(stroke: 0.5pt),
    [point], [$t$], [point], [$t$], [point], [$t$], table.hline(stroke: 0.3pt),
    $vv(0) = va(1) + t vB(1)$, $4.096$, $vb(w) = va(2) + t vc(2)$, $78.34$, $vv(7) = vb(w) + t vc(2)$, $5639$,
    $vv(1) = va(1) + t va(2)$, $2.566$, $vv(4) = va(3) + t vB(3)$, $5.395$, $vv(8) = vb(w) + t vd(2)$, $0.02139$,
    $vv(2) = va(2) + t vB(2)$, $0.3051$, $vv(5) = vB(3) + t vc(2)$, $97.47$, $vv(9) = vb(w) + t vv(0)$, $15.35$,
    $vv(3) = vB(1) + t vc(0)$, $9.192$, $vv(6) = vB(3) + t vd(0)$, $0.06159$, $vv(10) = vb(w) + t vv(2)$, $244.2$,
    table.hline(stroke: 0.5pt)),
  kind: table,
  caption: [The new points. The vectors $va(i), vB(i), vc(i), vd(i)$ are scaled as in @eq-points.],
) <tab-new-points>

#figure(
  {
    set text(size: 8.8pt)
    table(columns: 12, column-gutter: (0pt,) * 5 + (14pt,) + (0pt,) * 5, align: (x, y) => if x == 0 or x == 6 { left } else { right }, inset: (x: 4.6pt, y: 2.8pt), stroke: none, table.hline(stroke: 0.5pt),
    [], $h_0$, $h_1$, $h_2$, $h_3$, $h_4$, [], $h_0$, $h_1$, $h_2$, $h_3$, $h_4$, table.hline(stroke: 0.3pt),
    $va(0)$, $1.658$, $0$, $24.59$, $17.53$, $1.584$, $vd(2)$, $44.22$, $42.56$, $0$, $4.043$, $44.01$,
    $va(1)$, $2.433$, $2.433$, $10.44$, $9.116$, $2.449$, $vv(0)$, $0$, $0$, $116.9$, $87.92$, $0.06132$,
    $va(3)$, $0$, $3.761$, $6.364$, $4.043$, $0.08778$, $vv(1)$, $0$, $2.433$, $8.006$, $9.606$, $0$,
    $va(4)$, $11.56$, $12.21$, $0.7588$, $0$, $11.52$, $vv(2)$, $0$, $1.250$, $0$, $1.425$, $0.003855$,
    $va(5)$, $9.841$, $6.015$, $7.598$, $4.567$, $9.609$, $vv(3)$, $0$, $0$, $68.25$, $49.35$, $0$,
    $vB(0)$, $6.788$, $2.433$, $14.79$, $10.03$, $6.550$, $vv(4)$, $0$, $12.31$, $0$, $0$, $0$,
    $vB(2)$, $3.108$, $4.096$, $3.108$, $4.043$, $3.141$, $vv(5)$, $1.180$, $1.585$, $0$, $6.458$, $0$,
    $vB(4)$, $4.243$, $7.535$, $10.21$, $6.340$, $4.300$, $vv(6)$, $0.6867$, $1.735$, $0$, $0$, $0.6283$,
    $vB(5)$, $14.73$, $13.07$, $3.304$, $1.928$, $14.59$, $vv(7)$, $68.25$, $0$, $68.25$, $423.0$, $0$,
    $vc(0)$, $0.06463$, $0.06463$, $4.599$, $3.276$, $0.06343$, $vv(8)$, $0.9458$, $0.9104$, $0$, $6.071$, $0$,
    $vc(1)$, $1.000$, $1.000$, $1.000$, $1.000$, $1.000$, $vv(9)$, $0$, $0$, $1794$, $1356$, $0$,
    $vc(2)$, $0.01210$, $0$, $0.01210$, $0.07395$, $0.0001669$, $vv(10)$, $0$, $305.2$, $0$, $354.0$, $0$,
    table.hline(start: 6, stroke: 0.2pt),
    $vc(3)$, $0.01506$, $0.6612$, $2.307$, $1.548$, $0.03181$, $va(2)$, $-0.9482$, [], [], [], [],
    $vc(4)$, $2.243$, $2.243$, $0$, $0$, $2.231$, $vB(1)$, $-0.5941$, [], [], [], [],
    $vc(5)$, $1.304$, $0.6460$, $1.304$, $0.8016$, $1.263$, $vB(3)$, [], [], $-1.180$, [], [],
    $vd(0)$, $11.15$, $2.433$, $19.15$, $12.17$, $10.47$, $vb(w)$, [], [], [], [], $-0.9414$,
    $vd(1)$, $0$, $10.09$, $90.92$, $63.75$, $0.3126$, [], [], [], [], [], [],
    table.hline(stroke: 0.5pt))
  },
  kind: table,
  caption: [The values of $h_0, ..., h_4$ at the $29$ vertices of $X_0$, and the negative values at the points that are cut off.],
) <tab-form-values>
