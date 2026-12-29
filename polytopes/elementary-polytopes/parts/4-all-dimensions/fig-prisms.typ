#import "notation.typ": *
#let fig-prisms() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let thick = 0.75pt
    let new = (paint: blue.darken(25%), thickness: 0.75pt)
    let base(o) = {
      let P(x, y) = (o.at(0) + x, o.at(1) + y)
      (a1: P(0, 2.1), b1: P(0, 0), a3: P(1.1, 2.9), b3: P(1.1, 0.8), a2: P(-1.7, 2.9), b2: P(-1.7, 0.8))
    }
    let drawA(v) = {
      line(v.a1, v.b1, v.b3, v.a3, close: true, fill: lightblue, stroke: thick)
      line(v.a2, v.b2, stroke: thick)
      line(v.a2, v.a1, stroke: thick)
      line(v.a2, v.a3, stroke: thick)
      line(v.b2, v.b1, stroke: thick)
      line(v.b2, v.b3, stroke: (paint: luma(110), thickness: 0.5pt, dash: "dashed"))
      line(v.a1, v.b3, stroke: 1.1pt + acc)
    }
    let names(v, b3) = {
      vtx(v.a1, name: $a_1$, anchor: "north-east")
      vtx(v.b1, name: $b_1$, anchor: "north")
      vtx(v.a3, name: $a_3$, anchor: "south")
      vtx(v.b3, name: $b_3$, anchor: b3)
      vtx(v.a2, name: $a_2$, anchor: "south")
      vtx(v.b2, name: $b_2$, anchor: "north")
    }
    let v = base((0, 0))
    let p = (2.7, 2.35)
    let q = (2.7, 0.25)
    drawA(v)
    for (s, t) in ((v.a1, p), (v.a3, p), (v.b1, q), (v.b3, q), (p, q)) { line(s, t, stroke: new) }
    names(v, "south-west")
    vtx(p, name: $p$, anchor: "west", fill: blue.darken(25%))
    vtx(q, name: $q$, anchor: "west", fill: blue.darken(25%))
    content((0.4, -0.85), text(size: 9pt)[(a) parallel position])
    let v = base((6.4, 0))
    let p = (6.4 + 2.35, 0.3)
    let q = (6.4 + 2.9, 1.95)
    drawA(v)
    for (s, t) in ((v.a1, p), (v.b1, p), (v.a3, q), (v.b3, q), (p, q)) { line(s, t, stroke: new) }
    names(v, "north-west")
    vtx(p, name: $p$, anchor: "north-west", fill: blue.darken(25%))
    vtx(q, name: $q$, anchor: "west", fill: blue.darken(25%))
    content((6.8, -0.85), text(size: 9pt)[(b) crossed position])
    let o = (11.9, 1.45)
    let R(k) = (o.at(0) + 1.25 * calc.cos((90 + 72 * k) * 1deg), o.at(1) + 1.25 * calc.sin((90 + 72 * k) * 1deg))
    line(R(0), R(1), R(2), R(3), R(4), close: true, stroke: thick)
    line(R(0), R(2), stroke: 1.1pt + acc)
    line(R(0), R(3), stroke: 1.1pt + acc)
    vtx(R(0), name: $q$, anchor: "south", fill: blue.darken(25%))
    vtx(R(1), name: $a_3$, anchor: "east")
    vtx(R(2), name: $a_2$, anchor: "north-east")
    vtx(R(3), name: $b_2$, anchor: "north-west")
    vtx(R(4), name: $b_1$, anchor: "west")
    content((11.9, -0.85), text(size: 9pt)[(c) link of $a_1 b_3$])
  }),
  caption: [The proof of @p4-lem-prisms. (a), (b) The prism $A$ (black) and the prism $A_2$, which contains the quadrilateral $a_1 b_1 b_3 a_3$ (light blue) and the vertices $p$, $q$ (blue), in the two positions. The pictures show only the graphs.
    The chosen diagonal $a_1 b_3$ is red. (c) In both positions the link of $a_1 b_3$ in the triangulation $Tr$ is this pentagon. The two diagonals drawn in red are the only ones that can be edges of $Tr$.],
)
