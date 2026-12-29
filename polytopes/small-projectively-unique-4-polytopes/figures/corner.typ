#import "../preamble.typ": *
// vertex figures at f and g: a point is an edge (named by its other end), a region is a facet
#let vfig(pts, faces, outer, title) = cetz.canvas(length: 0.62cm, {
  import cetz.draw: *
  for (vs, name, at) in faces {
    let ps = vs.map(k => pts.at(k).at(0))
    line(..ps, close: true, stroke: 0.6pt, fill: rgb("#f2f6fb"))
    content(at, text(size: 8.5pt, fill: rgb("#2b5c94"), name))
  }
  for (k, v) in pts {
    let (p, lab, anc) = v
    circle(p, radius: 0.07, fill: black)
    content(p, box(fill: white, inset: 0.8pt, radius: 1pt, text(size: 8.5pt, lab)), anchor: anc, padding: 0.2)
  }
  content((3, -1.2), text(size: 8.5pt)[#title, outer region: #outer])
})
#figure(
    grid(columns: 2, column-gutter: 2.4em,
      vfig((
        u: ((0, 0), $vb(u)$, "north-east"), g: ((6, 0), $vb(f)_1$, "north-west"), z: ((6, 6), $vb(y)_1$, "south-west"), kb: ((0, 6), $vb(k)_0$, "south-east"),
        y: ((4, 3), $vb(y)_0$, "south"), kd: ((1, 4), $vb(l)_0$, "north-west"),
      ), (
        (("u", "y", "g"), $U_1$, (3.3, 1)), (("u", "y", "kd"), $V_0$, (1.7, 2.4)), (("u", "kb", "kd"), $W_0$, (0.38, 3.3)),
        (("y", "z", "kb", "kd"), $N_0$, (3, 4.7)), (("y", "g", "z"), $N_1$, (5.3, 3)),
      ), $U_0$, [at $vb(f)_0$]),
      vfig((
        z: ((0, 0), $vb(y)_1$, "north-east"), f: ((6, 0), $vb(f)_0$, "north-west"), kc: ((6, 6), $vb(k)_1$, "south-west"), ka: ((0, 6), $vb(l)_1$, "south-east"),
        u: ((3, 3), $vb(u)$, "south"),
      ), (
        (("u", "z", "ka"), $V_1$, (1, 3)), (("u", "z", "f"), $U_0$, (3, 1)), (("u", "f", "kc"), $U_1$, (5, 3)), (("u", "ka", "kc"), $W_1$, (3, 5)),
      ), $N_1$, [at $vb(f)_1$]),
    ),
    caption: [The corner with number $0$, seen from $vb(f)_0$ and from $vb(f)_1$. A point stands for an edge and has the name of its other end; a region stands for a facet. For example, the edge $vb(f)_0 vb(y)_0$ lies in the facets $U_1, V_0, N_0, N_1$.],
  ) <fig-corner>
