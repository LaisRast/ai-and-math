#import "notation.typ": *
#let fig-cut() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#cfdcf0")
    let add(p, q) = (p.at(0) + q.at(0), p.at(1) + q.at(1))
    let panel(x0, merged) = {
      let o = (x0, 0)
      let s1 = add(o, (-1.65, 0.12))      // the three vertices of the triangle; s2 is in front
      let s2 = add(o, (if merged { -0.4 } else { 0.4 }, -0.72))
      let s3 = add(o, (1.6, 0.3))
      let top = add(o, (0.0, 1.95))
      let bot = add(o, (0.1, -2.1))
      line(s1, s2, s3, close: true, fill: blue, stroke: none)
      line(s1, s3, stroke: (paint: luma(110), thickness: 0.5pt, dash: "dashed"))
      line(top, s1, bot, s3, close: true, stroke: 0.6pt)
      line(top, s2, bot, stroke: 0.6pt)
      line(s1, s2, stroke: 0.6pt)
      if merged {
        line(s2, s3, stroke: (paint: black, thickness: 0.7pt, dash: "dotted"))
      } else {
        line(s2, s3, stroke: 0.6pt)
      }
      for p in (s1, s2, s3, top, bot) { circle(p, radius: 0.05, fill: black, stroke: none) }
      content(add(o, (1.25, 1.25)), text(size: 9pt, $Q_1$))
      content(add(o, (1.3, -1.25)), text(size: 9pt, $Q_2$))
      content(add(o, (0, -2.6)), text(size: 8pt, if merged { $m = 1$ } else { $m = 0$ }))
    }
    panel(0, false)
    panel(6.4, true)
  }),
  caption: [A cut, one dimension lower: a $3$-polytope $P$ and three of its vertices, every
    two in a common face and the three in no common face. Their plane meets $P$ in a triangle
    (blue) and cuts $P$ into $Q_1$ and $Q_2$. Left: the edges of the triangle are edges of
    $P$, and $P$ is a connected sum of $Q_1$ and $Q_2$. Right: one edge of the triangle
    (dotted) is not an edge of $P$ but a diagonal of a quadrilateral face, which is cut into
    two triangles. The dashed edge is hidden. In dimension $4$ the triangle is a tetrahedron,
    and $m$ counts its triangles that are not $2$-faces of $P$.],
)
