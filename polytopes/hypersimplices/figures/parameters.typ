// (a) the real (g_2, g_3)-plane, (b) the family near G_0 (schematic).
#import "../preamble.typ": *

#let parameters = grid(columns: 2, column-gutter: 1.4cm, align: horizon,
  cetz.canvas(length: 0.72cm, {
    import cetz.draw: *
    let pts(sign) = range(0, 22).map(i => { let t = i / 20; (2.9 * t * t, sign * 1.9 * t * t * t) })
    line(..pts(1), ..pts(-1).rev(), close: true, fill: luma(232), stroke: none)
    line((-2.1, 0), (3.9, 0), mark: (end: ">", fill: black), stroke: 0.5pt)
    line((0, -2.5), (0, 2.5), mark: (end: ">", fill: black), stroke: 0.5pt)
    content((3.9, 0), $g_2$, anchor: "west", padding: 0.1)
    content((0, 2.5), $g_3$, anchor: "south", padding: 0.1)
    line(..pts(1), stroke: 1.1pt + blue.darken(20%))
    line(..pts(-1), stroke: 1.1pt + blue.darken(20%))
    line((2.45, 0.3), (2.95, 0.8), stroke: 0.4pt)
    content((3.05, 1.3), text(size: 8pt)[elliptic,], anchor: "west")
    content((3.05, 0.92), text(size: 8pt)[three real roots], anchor: "west")
    content((2.0, 1.75), text(size: 8pt, fill: blue.darken(20%))[$sin$], anchor: "east", padding: 0.1)
    content((2.0, -1.75), text(size: 8pt, fill: blue.darken(20%))[$sinh$], anchor: "east", padding: 0.1)
    content((-0.15, 1.5), text(size: 8pt)[elliptic,], anchor: "east")
    content((-0.15, 1.15), text(size: 8pt)[one real root], anchor: "east")
    vtx((0, 0), name: [rational], anchor: "north-east", fill: red)
    content((1.2, -3.0), text(size: 8pt)[(a) the plane of $(g_2, g_3)$])
  }),
  cetz.canvas(length: 0.72cm, {
    import cetz.draw: *
    let ends = ((3.0, 1.9), (3.3, 1.0), (3.4, 0.1), (3.3, -0.8), (3.0, -1.7))
    for (i, e) in ends.enumerate() {
      bezier((0, 0), e, (1.6, 0.75 * e.at(1) - 0.25), stroke: 0.8pt + blue.darken(20%))
      vtx(e, fill: white)
    }
    vtx((0, 0), name: $G_0$, anchor: "east", fill: red)
    content((3.55, 1.0), text(size: 8pt)[$Gamma(vb(x), epsilon, g)$], anchor: "west")
    content((1.15, -1.72), text(size: 8pt)[$epsilon$], anchor: "north")
    line((0.8, -1.65), (1.5, -1.65), mark: (end: ">", fill: black), stroke: 0.5pt)
    content((1.8, -3.0), text(size: 8pt)[(b) the family near $G_0$])
  }),
)
