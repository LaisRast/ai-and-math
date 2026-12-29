#import "../preamble.typ": *
// Schlegel diagrams of the four types of facets. Every region is a 2-face and carries the name of the
// other facet that contains it; the outer region is a 2-face, too.
#let schlegel(pts, faces, outer, title) = cetz.canvas(length: 0.62cm, {
  import cetz.draw: *
  for (vs, name) in faces {
    let ps = vs.map(k => pts.at(k).at(0))
    line(..ps, close: true, stroke: 0.6pt, fill: rgb("#f2f6fb"))
    let c = (ps.map(p => p.at(0)).sum() / ps.len(), ps.map(p => p.at(1)).sum() / ps.len())
    content(c, text(size: 7pt, fill: rgb("#2b5c94"), name))
  }
  for (k, v) in pts {
    let (p, lab, anc) = v
    circle(p, radius: 0.07, fill: black)
    content(p, box(fill: white, inset: 0.8pt, radius: 1pt, text(size: 8pt, lab)), anchor: anc, padding: 0.18)
  }
  content((3, -1.15), text(size: 8.5pt)[#title, outer region: #outer])
})
#let penta(n1, n2, n3, n4, n5) = (
  p1: ((3, 6), n1, "south"), p2: ((0, 3.5), n2, "east"), p3: ((1, 0), n3, "north-east"), p4: ((5, 0), n4, "north-west"), p5: ((6, 3.5), n5, "west"))
#figure(
  grid(columns: 2, column-gutter: 1.6em, row-gutter: 1.2em,
    schlegel((
      a0: ((0, 0), va(0), "north-east"), b1: ((6, 0), vB(1), "north-west"), c2: ((6, 6), vc(2), "south-west"), d0: ((0, 6), vd(0), "south-east"),
      c0: ((3, 3), vc(0), "south"),
    ), ((("a0", "c0", "d0"), $Q_0$), (("c0", "c2", "d0"), $Q_3$), (("b1", "c0", "c2"), $S_1$), (("a0", "b1", "c0"), $S_5$)), $R_0$, $T_0$),
    schlegel((
      ..penta(va(0), vB(0), vc(5), vc(3), vc(0)), d0: ((3, 2.8), vd(0), "north-west"),
    ), ((("p1", "p5", "d0"), $T_0$), (("p3", "p4", "d0"), $T_3$), (("p4", "p5", "d0"), $Q_3$), (("p1", "p2", "d0"), $R_0$), (("p2", "p3", "d0"), $S_0$)), $S_4$, $Q_0$),
    schlegel((
      ..penta(va(1), vB(0), vd(0), vc(2), va(2)), a0: ((2, 2.8), va(0), "north-west"), b1: ((4, 2.8), vB(1), "north-east"),
    ), ((("p1", "p2", "a0"), $R_5$), (("p1", "a0", "b1"), $S_5$), (("p1", "p5", "b1"), $R_1$), (("p5", "b1", "p4"), $S_1$), (("a0", "b1", "p4", "p3"), $T_0$), (("a0", "p2", "p3"), $Q_0$)), $S_0$, $R_0$),
    schlegel((
      ..penta(va(1), vB(0), vd(0), vc(2), va(2)), b2: ((3.8, 4), vB(2), "north"), c1: ((2.2, 3.6), vc(1), "north-west"), c5: ((2.3, 1.8), vc(5), "west"),
    ), ((("p1", "p5", "b2"), $R_1$), (("p1", "b2", "c1"), $T_1$), (("p5", "b2", "c1", "c5", "p4"), $Q_2$), (("p2", "c1", "c5"), $T_5$), (("p2", "c5", "p3"), $Q_0$), (("p1", "p2", "c1"), $R_5$), (("p4", "c5", "p3"), $S_3$)), $R_0$, $S_0$),
  ),
  caption: [Schlegel diagrams of the four types of facets of $P$. Each region is a $2$-face, and it carries the name of the other facet that contains it. The facets $T_i$ and $Q_i$ are pyramids over a quadrilateral and over a pentagon.],
) <fig-facets>
