#import "notation.typ": *
#let fig-flip() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#cfdcf0")
    let pt(r, a) = (r * calc.cos(a * 1deg), r * calc.sin(a * 1deg))
    let add(p, q) = (p.at(0) + q.at(0), p.at(1) + q.at(1))
    let panel(x0, removed) = {
      let o = (x0, 0)
      let n = (210, 330, 90).map(a => add(o, pt(1.3, a)))      // n_1, n_2, n_3
      let a = (270, 30, 150).map(a => add(o, pt(1.7, a)))      // the further vertices of the three faces
      let out = (270, 30, 150).map(a => add(o, pt(2.2, a)))
      if removed { line(..n, close: true, fill: blue, stroke: none) }
      for i in range(3) {
        line(a.at(i), out.at(i), stroke: 0.6pt)
      }
      line(n.at(0), a.at(0), n.at(1), a.at(1), n.at(2), a.at(2), close: true, stroke: 0.6pt)
      if removed {
        line(..n, close: true, stroke: 0.9pt)
        content(o, text(size: 9pt, $T$))
      } else {
        line(..n, close: true, stroke: (paint: gray, thickness: 0.4pt, dash: "dashed"))
        for p in n { line(o, p, stroke: 0.9pt) }
        circle(o, radius: 0.07, fill: black, stroke: none)
        content(add(o, (0.24, 0.16)), text(size: 9pt, $v$))
      }
      for p in n + a { circle(p, radius: 0.05, fill: black, stroke: none) }
      content(add(n.at(0), (-0.3, 0.12)), text(size: 8pt, $n_1$))
      content(add(n.at(1), (0.32, 0.12)), text(size: 8pt, $n_2$))
      content(add(n.at(2), (0, 0.27)), text(size: 8pt, $n_3$))
    }
    panel(0, false)
    panel(7.4, true)
    line((2.75, 0.18), (4.65, 0.18), stroke: 0.8pt, mark: (end: ">", fill: black))
    line((4.65, -0.18), (2.75, -0.18), stroke: 0.8pt, mark: (end: ">", fill: black))
    content((3.7, 0.46), text(size: 8pt)[type I])
    content((3.7, -0.47), text(size: 8pt)[type II])
  }),
  caption: [A flip, one dimension lower. Left: a vertex $v$ of degree three of a $3$-polytope,
    none of whose three faces is a triangle; the rest of the polytope is cut off. Right: the
    convex hull of the other vertices. The triangle $T$ with the vertices $n_1, n_2, n_3$ (blue)
    is a new face, the three faces through $v$ have lost a vertex, and the $n_i$ have one edge
    more than before; one vertex is replaced by one face. In dimension $4$ the vertex $v$ has
    four neighbours and four facets, none of them a tetrahedron, and $T$ is a tetrahedron.],
)
