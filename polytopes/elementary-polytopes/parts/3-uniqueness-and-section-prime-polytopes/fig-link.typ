#import "notation.typ": *
#let fig-link() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let add(p, q) = (p.at(0) + q.at(0), p.at(1) + q.at(1))
    let dash = (paint: luma(110), thickness: 0.5pt, dash: "dashed")
    let red = (paint: acc, thickness: 0.9pt)
    let r = 6
    let o = (0, 0)
    let u = add(o, (0, -1.9))
    let v = add(o, (0, 1.9))
    let w(i) = add(o, (2.1 * calc.cos((i * 60 - 110) * 1deg), 0.62 * calc.sin((i * 60 - 110) * 1deg)))
    line(u, w(0), v, w(1), close: true, fill: lightblue, stroke: none)
    for i in range(r) {
      let back = (i == 2 or i == 3 or i == 4)
      let st = if back { dash } else { 0.6pt }
      line(u, w(i), stroke: st)
      line(v, w(i), stroke: st)
    }
    for i in range(r) {
      let back = (i == 2 or i == 3)
      line(w(i), w(calc.rem(i + 1, r)), stroke: if back { dash } else { 0.6pt })
    }
    line(u, v, stroke: 1.1pt)
    for i in range(r) { circle(w(i), radius: 0.05, fill: black, stroke: none) }
    circle(u, radius: 0.06, fill: black, stroke: none)
    circle(v, radius: 0.06, fill: black, stroke: none)
    content(add(u, (0, -0.25)), text(size: 8pt, $u$))
    content(add(v, (0, 0.25)), text(size: 8pt, $v$))
    content(add(w(0), (-0.12, -0.25)), text(size: 8pt, $w_1$))
    content(add(w(1), (0.22, -0.22)), text(size: 8pt, $w_2$))
    content(add(o, (0, -2.75)), text(size: 8pt)[(a) the tetrahedra around $u v$])
    let c = (6.6, 0)
    let p(i) = add(c, (1.9 * calc.cos((i * 60 - 120) * 1deg), 1.9 * calc.sin((i * 60 - 120) * 1deg)))
    line(c, p(0), p(1), close: true, fill: lightblue, stroke: none)
    for i in range(r) {
      line(c, p(i), stroke: (paint: luma(120), thickness: 0.5pt))
      line(p(i), p(calc.rem(i + 1, r)), stroke: 0.6pt)
    }
    for (i, j) in ((0, 2), (2, 4), (4, 0)) { line(p(i), p(j), stroke: red) }
    for i in range(r) {
      circle(p(i), radius: 0.05, fill: black, stroke: none)
      let d = (0.3 * calc.cos((i * 60 - 120) * 1deg), 0.3 * calc.sin((i * 60 - 120) * 1deg))
      content(add(p(i), d), text(size: 8pt, $w_#(i + 1)$))
    }
    circle(c, radius: 0.07, fill: black, stroke: none)
    content(add(c, (0.33, 0.12)), text(size: 8pt, $u v$))
    content(add(c, (0, -2.75)), text(size: 8pt)[(b) the link of $u v$ and the chords])
  }),
  caption: [The situation of @p3-thm-two-stars for $r = 6$. (a) The tetrahedra
    $u v w_i w_(i+1)$ of the local triangulation around the edge $u v$; one of them is
    shaded. (b) The same seen along $u v$: the link of $u v$ is the cycle $w_1, ..., w_6$,
    and the six tetrahedra appear as the triangles at the centre. Exactly $r - 3 = 3$ chords
    ${w_i, w_j}$ (red) are such that $u w_i w_j$ and $v w_i w_j$ are triangles of the
    triangulation; each gives a missing tetrahedron ${u, v, w_i, w_j}$, which is a section
    of $P$, and the chords do not cross, so they triangulate the hexagon. Which three
    chords occur depends on the polytope.],
)
