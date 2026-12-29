#import "notation.typ": *
#let fig-bending() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let pr(o, p) = (o.at(0) + p.at(0) + 0.5 * p.at(1), o.at(1) + p.at(2) + 0.32 * p.at(1))
    let hid = (paint: luma(140), thickness: 0.5pt, dash: "dashed")
    let body(o, up, lab) = {
      let s = 2.4
      let h = 1.7
      let B(i, j) = pr(o, (s * i, s * j, 0))
      let T(i, j) = pr(o, (s * i, s * j, h + (if i != j { up } else { 0 })))
      if up > 0 {
        line(T(0, 0), T(1, 0), T(0, 1), close: true, fill: lightblue, stroke: none)
        line(T(1, 1), T(1, 0), T(0, 1), close: true, fill: rgb("#e6eef9"), stroke: none)
      } else {
        line(T(0, 0), T(1, 0), T(1, 1), T(0, 1), close: true, fill: lightblue, stroke: none)
      }
      line(B(0, 0), B(0, 1), stroke: hid)
      line(B(0, 1), B(1, 1), stroke: hid)
      line(B(0, 1), T(0, 1), stroke: hid)
      line(B(0, 0), B(1, 0), B(1, 1), stroke: 0.7pt)
      line(B(0, 0), T(0, 0), stroke: 0.7pt)
      line(B(1, 0), T(1, 0), stroke: 0.7pt)
      line(B(1, 1), T(1, 1), stroke: 0.7pt)
      line(T(0, 0), T(1, 0), T(1, 1), T(0, 1), close: true, stroke: 0.7pt)
      line(T(1, 0), T(0, 1), stroke: if up > 0 { 1.1pt + acc } else { (paint: acc, thickness: 0.8pt, dash: "dotted") })
      vtx(T(1, 0), name: $x$, anchor: "north-west", fill: acc)
      vtx(T(0, 1), name: $y$, anchor: "south-east", fill: acc)
      vtx(T(0, 0), name: $p$, anchor: "east")
      vtx(T(1, 1), name: $q$, anchor: "west")
      for (i, j) in ((0, 0), (1, 0), (0, 1), (1, 1)) { vtx(B(i, j)) }
      if up > 0 {
        content(pr(o, (0.4, 0.95, h + up * 0.5)), text(size: 8.5pt)[$F'$])
        let t = pr(o, (1.75, 1.85, h + up * 0.45))
        line(t, (t.at(0) + 0.35, t.at(1) + 0.75), stroke: 0.4pt + luma(90))
        content((t.at(0) + 0.35, t.at(1) + 0.75), text(size: 8.5pt)[$F''$], anchor: "south", padding: 0.05)
      } else {
        content(pr(o, (1.75, 1.3, h)), text(size: 8pt)[$F$])
      }
      content(pr(o, (s / 2, 0, -0.45)), text(size: 9pt, lab))
    }
    body((0, 0), 0, [(a) $P$])
    body((5.6, 0), 0.5, [(b) $Ph$])
  }),
  caption: [Bending a facet, drawn for a cube, so for $d = 3$. (a) The facet $F$ is cut by the line through $x$ and $y$ into two parts, with the vertex sets $F' = {x, y, p}$ and $F'' = {x, y, q}$.
    (b) After a small motion of the vertices, here of $x$ and $y$ upwards, $F'$ and $F''$ span two facets, and the other facets have the same vertices as before. In this section $d >= 4$, the segment
    $x y$ is replaced by the simplex $conv Sigma$ of a section $Sigma$ of $F$, and the independence of the incidence equations shows that such a motion exists for elementary polytopes.],
)
