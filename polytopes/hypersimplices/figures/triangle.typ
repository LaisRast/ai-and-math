// The equations of the fibre for three old points and the new point m + 1 (schematic).
#import "../preamble.typ": *

#let triangle = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let blue = blue.darken(20%)
  let R = 2.8
  let ang = (210deg, 330deg, 90deg)
  let V = ang.map(t => (R * calc.cos(t), R * calc.sin(t)))
  let C = (0, 0)
  // the triangle 1, 2, 3 of old points with the entries a_(ij)
  line(..V, close: true, stroke: 0.9pt)
  let el = ($a_(1 2)$, $a_(2 3)$, $a_(3 1)$)
  let ea = ("north", "south-west", "south-east")
  for e in range(3) {
    let (p, q) = (V.at(e), V.at(calc.rem(e + 1, 3)))
    let mid = ((p.at(0) + q.at(0)) / 2, (p.at(1) + q.at(1)) / 2)
    content(mid, text(size: 8pt, el.at(e)), anchor: ea.at(e), padding: 0.1)
  }
  // the new point m + 1 and its entries y_i = a_(i, m+1)
  for (i, p) in V.enumerate() {
    line(C, p, stroke: (paint: blue, thickness: 0.8pt))
  }
  let yl = ($y_1$, $y_2$, $y_3$)
  let ya = ("south-east", "south-west", "west")
  for (i, p) in V.enumerate() {
    let q = (0.66 * p.at(0), 0.66 * p.at(1))
    content(q, text(size: 8pt, fill: blue, yl.at(i)), anchor: ya.at(i), padding: 0.06)
  }
  // the Möbius maps phi_1: y_1 -> y_2, phi_2: y_2 -> y_3, phi_3: y_3 -> y_1
  let r = 0.78
  let arcs = ((222deg, 318deg), (342deg, 438deg), (102deg, 198deg))
  let pl = ($phi_1$, $phi_2$, $phi_3$)
  for (e, (a, b)) in arcs.enumerate() {
    arc(C, start: a, stop: b, radius: r, anchor: "origin", stroke: 0.6pt,
      mark: (end: ">", fill: black, scale: 0.6))
    let m = (a + b) / 2
    content((1.08 * calc.cos(m), 1.08 * calc.sin(m)), text(size: 7.5pt, pl.at(e)))
  }
  let vl = ($1$, $2$, $3$)
  let va = ("north-east", "north-west", "south")
  for (i, p) in V.enumerate() { vtx(p, name: vl.at(i), anchor: va.at(i), r: 0.065) }
  vtx(C, fill: blue, r: 0.065)
  content((0, -0.1), text(size: 8pt)[$m + 1$], anchor: "north", padding: 0.06)
})
