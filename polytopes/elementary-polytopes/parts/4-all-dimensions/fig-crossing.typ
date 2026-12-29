#import "notation.typ": *
#let fig-crossing() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let dash = (paint: luma(120), thickness: 0.5pt, dash: "dashed")
    let bl = blue.darken(25%)
    let R = ((0, 1.1), (0.75, 2.45), (2.2, 2.55), (2.95, 1.3), (2.1, 0.1), (0.7, 0.05))
    line(..R, close: true, fill: rgb("#f3f6fb"), stroke: 0.7pt)
    line(R.at(0), R.at(3), stroke: 1.1pt + acc)
    line(R.at(1), R.at(4), stroke: 1.1pt + bl)
    vtx(R.at(0), name: $x$, anchor: "east", fill: acc)
    vtx(R.at(3), name: $y$, anchor: "west", fill: acc)
    vtx(R.at(1), name: $u$, anchor: "south", fill: bl)
    vtx(R.at(4), name: $v$, anchor: "north", fill: bl)
    vtx(R.at(2)); vtx(R.at(5))
    content((2.05, 1.95), text(size: 8pt)[$R$])
    content((1.47, -0.95), text(size: 9pt)[(a) the $2$-face $R$])
    let prism(o, which, lab) = {
      let P(x, y) = (o.at(0) + x, o.at(1) + y)
      let v = (x: P(0, 1.55), u: P(2.55, 1.55), v: P(0.95, 2.45), y: P(3.5, 2.45), a: P(0.55, 0), c: P(3.1, 0))
      if which == 1 { line(v.x, v.y, v.a, close: true, fill: acc.lighten(75%), stroke: none) } else {
        line(v.u, v.v, v.c, close: true, fill: lightblue, stroke: none)
      }
      line(v.v, v.a, stroke: dash)
      line(v.x, v.u, v.y, v.v, close: true, stroke: 0.7pt)
      line(v.x, v.a, v.c, v.u, stroke: 0.7pt)
      line(v.c, v.y, stroke: 0.7pt)
      if which == 1 {
        line(v.x, v.y, stroke: 1.1pt + acc)
        line(v.y, v.a, stroke: (paint: acc, thickness: 0.9pt, dash: "dashed"))
      } else {
        line(v.u, v.v, stroke: 1.1pt + bl)
        line(v.v, v.c, stroke: (paint: bl, thickness: 0.9pt, dash: "dashed"))
      }
      vtx(v.x, name: $x$, anchor: "east", fill: acc)
      vtx(v.y, name: $y$, anchor: "west", fill: acc)
      vtx(v.a, name: $a_1$, anchor: "north-east", fill: acc)
      vtx(v.u, name: $u$, anchor: "north-east", fill: bl)
      vtx(v.v, name: $v$, anchor: "south", fill: bl)
      vtx(v.c, name: $c_1$, anchor: "north-west", fill: bl)
      content(P(1.8, -0.95), text(size: 9pt, lab))
    }
    prism((4.7, 0.05), 1, [(b) the section $Sigma' = {x, y, a_1}$])
    prism((9.9, 0.05), 2, [(c) the section $Sigma = {u, v, c_1}$])
  }),
  caption: [Crossing sections. (a) By @p4-lem-crossing the sections $Sigma'$ (red) and $Sigma$ (blue) meet a common $2$-face $R$ in crossing diagonals. (b), (c) Case 2 in the proof of @p4-thm-unique for $d = 3$: a prism with the triangles $x v a_1$ and $u y c_1$, and $R$ on top. Here $m = 2$ for both sections, and
    $W_v = {v, x, a_1}$ and $W_y = {y, u, c_1}$ are the vertex sets of the two triangles. The cut along $Sigma'$ gives a tetrahedron and the pyramid $Z_1$ with apex $y$ over the quadrilateral $x u c_1 a_1$; the cut along $Sigma$ gives a tetrahedron and the pyramid $Z_2$ with apex $v$ over the same quadrilateral.],
)
