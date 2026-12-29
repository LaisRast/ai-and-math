#import "@preview/cetz:0.4.0"
#import "notation.typ": *
#let picture(lost, below) = cetz.canvas(length: 0.95cm, {
  import cetz.draw: *
  let b = (0, 0)
  let a = (0, 2)
  let right = if lost { ((1.0, 2.35), (1.9, 1.2), (1.2, 0)) } else { ((1.1, 2.1), (1.9, 1.0), (1.1, -0.2)) }
  let left = if lost { ((-1.0, 1.65), (-1.5, 0.75), (-1.2, 0)) } else { ((-1.1, 2.0), (-1.7, 1.0), (-1.1, -0.1)) }
  line(b, a, ..right, close: true, fill: lightblue, stroke: none)
  line(b, a, ..left, close: true, fill: luma(235), stroke: none)
  line(a, ..right, b, stroke: 0.8pt)
  line(a, ..left, b, stroke: 0.8pt)
  line(a, b, stroke: (paint: acc, thickness: 0.9pt, dash: "dashed"))
  for q in right + left { vtx(q) }
  vtx(a, name: $rho union {a}$, fill: if lost { white } else { black })
  vtx(b, name: $rho union {b}$, anchor: "north", fill: if lost { white } else { black })
  content((0.95, 1.0), text(size: 9pt)[$Psi_2 \/ Theta$])
  content((-0.85, 1.0), text(size: 9pt)[$Psi_1 \/ Theta$])
  content((0.1, -1.05), below)
})
#let fig-polygons() = figure(placement: top,
  grid(columns: 2, gutter: 2cm, align: bottom, picture(false, [(a) both ends retained]), picture(true, [(b) both ends lost])),
  caption: [Case (e) in the proof of @p6-thm-polygon-numbers: the polygon $Psi \/ Theta$ is the union of $Psi_1 \/ Theta$ and $Psi_2 \/ Theta$. (a) Two pentagons give an octagon, $5 = 2 + 2 + 1$. (b) Both ends are lost, that is, they are not vertices of the union, and two pentagons give a hexagon, $3 = 2 + 2 + 1 - 2$.],
)
