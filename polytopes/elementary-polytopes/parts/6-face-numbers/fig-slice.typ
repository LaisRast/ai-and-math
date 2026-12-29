#import "@preview/cetz:0.4.0"
#import "notation.typ": *
#let slice(z, top) = cetz.canvas(length: 0.42cm, {
  import cetz.draw: *
  line((0, 0), (10.6, 0), mark: (end: ">"), stroke: 0.5pt)
  line((0, 0), (0, 8.6), mark: (end: ">"), stroke: 0.5pt)
  content((11.2, 0), $x$); content((0, 9.2), $y$)
  for p in range(0, 10) { for q in range(0, 8) {
    if calc.rem(p + q, 2) == 0 {
      let missing = if z == 0 { calc.rem(p, 2) == 1 } else { p == 0 and q == 0 }
      circle((p, q), radius: 0.17, fill: if missing { white } else { black }, stroke: 0.6pt)
    }
  } }
  content((3, -0.8), text(size: 8pt)[$9$]); content((6, -0.8), text(size: 8pt)[$18$]); content((-0.7, 3), text(size: 8pt)[$9$]); content((-0.7, 6), text(size: 8pt)[$18$])
  content((5, -2), top)
})
#let fig-slice() = figure(
  grid(columns: 2, gutter: 1.6cm, slice(0, [(a) $z = 0$]), slice(6, [(b) $z = 6$])),
  caption: [The integer points of the cone in two planes. Black points are $f$-vectors of elementary $4$-polytopes, white points are not. For $z = 0$ every second row and column is missing; for $z = 6$ only the point $x = y = 0$ is missing.],
)
