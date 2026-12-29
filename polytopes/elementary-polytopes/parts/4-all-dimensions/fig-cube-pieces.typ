#import "notation.typ": *
#let fig-cube-pieces() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let s = 2.1
    let pr(o, i, j, k) = (o.at(0) + s * (i + 0.5 * j), o.at(1) + s * (k + 0.28 * j))
    let thin = (paint: luma(150), thickness: 0.5pt)
    let hid = (paint: luma(150), thickness: 0.5pt, dash: "dashed")
    let cube(o) = {
      let P(i, j, k) = pr(o, i, j, k)
      line(P(0, 0, 0), P(0, 1, 0), P(1, 1, 0), stroke: hid)
      line(P(0, 1, 0), P(0, 1, 1), stroke: hid)
      line(P(0, 0, 0), P(1, 0, 0), P(1, 0, 1), P(0, 0, 1), close: true, stroke: thin)
      line(P(1, 0, 0), P(1, 1, 0), P(1, 1, 1), P(1, 0, 1), stroke: thin)
      line(P(0, 0, 1), P(0, 1, 1), P(1, 1, 1), stroke: thin)
    }
    let hd = (paint: acc, thickness: 0.7pt, dash: "dashed")
    let o = (0, 0)
    let P(i, j, k) = pr(o, i, j, k)
    let (a, b, c, d) = (P(1, 0, 0), P(0, 1, 0), P(0, 0, 1), P(1, 1, 1))
    line(a, c, d, close: true, fill: lightblue, stroke: none)
    cube(o)
    line(a, c, d, close: true, stroke: 0.9pt + acc)
    for q in (a, c, d) { line(b, q, stroke: hd) }
    for q in (a, b, c, d) { vtx(q, fill: acc) }
    for q in (P(0, 0, 0), P(1, 1, 0), P(1, 0, 1), P(0, 1, 1)) { vtx(q) }
    content((1.55, -0.6), text(size: 9pt)[(a) five simplices])
    let o = (5.6, 0)
    let P(i, j, k) = pr(o, i, j, k)
    let (a, b, c) = (P(1, 0, 0), P(0, 1, 0), P(0, 0, 1))
    let (e, f, g) = (P(1, 1, 0), P(1, 0, 1), P(0, 1, 1))
    line(a, e, g, c, close: true, fill: lightblue, stroke: none)
    cube(o)
    line(a, c, f, close: true, stroke: 0.9pt + acc)
    line(e, f, g, close: true, stroke: 0.9pt + acc)
    line(a, e, stroke: 0.9pt + acc)
    line(c, g, stroke: 0.9pt + acc)
    for q in (a, c, e, g) { line(b, q, stroke: hd) }
    for q in (a, b, c, e, f, g) { vtx(q, fill: acc) }
    for q in (P(0, 0, 0), P(1, 1, 1)) { vtx(q) }
    content((7.15, -0.6), text(size: 9pt)[(b) two simplices and an octahedron])
  }),
  caption: [Two decompositions of the $3$-cube (@p4-prop-sharp). (a) Four corners, at vertices that are pairwise not adjacent, are cut off, and a tetrahedron (red) remains. (b) Two opposite corners are cut off, and an octahedron (red) remains.],
)
