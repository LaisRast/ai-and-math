#import "notation.typ": *
#let fig-lens() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let red = (paint: acc, thickness: 1pt)
    let blu = (paint: rgb("#2c5aa0"), thickness: 1pt)
    let gre = (paint: rgb("#3a7d44"), thickness: 1pt)
    let lab(p, t) = content(p, text(size: 8pt, t))
    let tri(ox, s) = {
      let L(phi, off, st) = {
        let (cx, sx) = (calc.cos(phi * 1deg), calc.sin(phi * 1deg))
        let n = (-sx * off * s, cx * off * s)
        line((ox + n.at(0) - 1.25 * cx, n.at(1) - 1.25 * sx), (ox + n.at(0) + 1.25 * cx, n.at(1) + 1.25 * sx), stroke: st)
      }
      let r = 0.42
      let p(t) = (ox + r * calc.cos(t * 1deg), r * calc.sin(t * 1deg))
      let sh = if s == 1 { 0 } else { 180 }
      line(p(90 + sh), p(210 + sh), p(330 + sh), close: true, fill: lightblue, stroke: none)
      L(0, -0.21, red)
      L(60, 0.21, blu)
      L(120, -0.21, gre)
      for t in (90, 210, 330) { circle(p(t + sh), radius: 0.05, fill: black, stroke: none) }
    }
    tri(0, 1)
    line((1.45, 0), (2.05, 0), mark: (end: ">", fill: black), stroke: 0.7pt)
    tri(3.5, -1)
    lab((1.75, -1.75), [(a)])
    let X = (6.0, 0)
    let Y = (12.4, 0)
    let up(t) = (6.0 + 6.4 * t, 5.2 * t * (1 - t))
    let dn(t) = (6.0 + 6.4 * t, -5.2 * t * (1 - t))
    let c1 = (up(0.32), dn(0.62))
    let c2 = (up(0.50), dn(0.42))
    let c3 = (up(0.72), dn(0.80))
    let meet(p, q) = {
      let (a, b) = p
      let (c, d) = q
      let r = (b.at(0) - a.at(0), b.at(1) - a.at(1))
      let s = (d.at(0) - c.at(0), d.at(1) - c.at(1))
      let den = r.at(0) * s.at(1) - r.at(1) * s.at(0)
      let t = ((c.at(0) - a.at(0)) * s.at(1) - (c.at(1) - a.at(1)) * s.at(0)) / den
      (a.at(0) + t * r.at(0), a.at(1) + t * r.at(1))
    }
    let m = meet(c1, c2)
    let arc = range(0, 13).map(i => up(0.32 + 0.18 * i / 12))
    line(..arc, m, close: true, fill: lightblue, stroke: none)
    let N = 40
    line((5.55, -0.42), ..range(0, N + 1).map(i => up(i / N)), (12.85, -0.42), stroke: red)
    line((5.55, 0.42), ..range(0, N + 1).map(i => dn(i / N)), (12.85, 0.42), stroke: blu)
    let ext(p) = {
      let (a, b) = p
      let r = (b.at(0) - a.at(0), b.at(1) - a.at(1))
      line((a.at(0) - 0.16 * r.at(0), a.at(1) - 0.16 * r.at(1)), (b.at(0) + 0.16 * r.at(0), b.at(1) + 0.16 * r.at(1)), stroke: 0.7pt)
    }
    ext(c1)
    ext(c2)
    ext(c3)
    for p in (X, Y, m, c1.at(0), c1.at(1), c2.at(0), c2.at(1), c3.at(0), c3.at(1)) { circle(p, radius: 0.05, fill: black, stroke: none) }
    lab((5.72, 0), $x$)
    lab((12.68, 0), $y$)
    lab((10.0, 1.42), $alpha$)
    lab((7.35, -1.05), $beta$)
    lab((7.62, 1.5), $h$)
    lab((9.42, 1.62), $h'$)
    lab((11.15, 0.0), $h''$)
    lab((8.68, 0.82), $nabla$)
    lab((9.2, -1.75), [(b)])
  }),
  caption: [(a) A step with $q = 0$, seen in the medial graph: the three nodes of a triangular face are replaced by the triangle on the other side; the strands stay the same up to the
    order in which each meets the other two. (b) A lens with the corners $x$, $y$, the sides $alpha$, $beta$ and three chords $h$, $h'$, $h''$. The triangle $nabla = nabla(h, h')$ is bounded by $alpha$, $h$ and $h'$, and it is a face, because $h$ and
    $h'$ are the first chords that cross each other, seen from $alpha$. The triangle move at $nabla$ takes the crossing of $h$ and $h'$ out of the lens.],
)
