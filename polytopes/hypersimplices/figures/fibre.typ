// The two points of a fibre with tau = tau_0: on the cubic, and as fixed points of phi_tau.
#import "../preamble.typ": *

#let fibre = {
  // g = (4, 0), the cubic Y^2 = 4X^3 - 4X, three points P_1, P_2, P_3 on it, the point (a, s) of
  // the fibre equations, s_ij = a_ij^2 - s_i - s_j, and phi_tau = phi_3 phi_2 phi_1. Everything
  // below is computed from these formulas (checked in code/hand_checks.py).
  let cub(X) = 4 * X * X * X - 4 * X
  let P = ((1.25, 1), (1.6, -1), (2.1, 1)).map(((X, e)) => (X, e * calc.sqrt(cub(X))))
  let aa(i, j) = (P.at(i).at(1) + P.at(j).at(1)) / (2 * (P.at(i).at(0) - P.at(j).at(0)))
  let sij(i, j) = calc.pow(aa(i, j), 2) - P.at(i).at(0) - P.at(j).at(0)
  let edges = ((0, 1), (1, 2), (2, 0))
  let phim(tau, y) = {
    let v = y
    for (i, j) in edges { v = -aa(i, j) + (tau - sij(i, j)) / (v - aa(i, j)) }
    v
  }
  let tau0 = 2.4
  let tau1 = 0.5
  let Y0 = calc.sqrt(cub(tau0))
  let fix = (1, -1).map(e => (P.at(0).at(1) + e * Y0) / (2 * (P.at(0).at(0) - tau0)))
  let blue = blue.darken(20%)
  let red = red.darken(10%)
  grid(columns: 2, column-gutter: 1.0cm, align: bottom,
    cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let (sx, sy) = (1.45, 0.29)
      let T((X, Y)) = (sx * X, sy * Y)
      line(T((-1.45, 0)), T((2.75, 0)), mark: (end: ">", fill: black), stroke: 0.5pt)
      line(T((0, -8.3)), T((0, 8.6)), mark: (end: ">", fill: black), stroke: 0.5pt)
      content(T((2.75, 0)), $X$, anchor: "west", padding: 0.08)
      content(T((0, 8.6)), $Y$, anchor: "south", padding: 0.08)
      for X in (-1, 1) {
        line(T((X, 0)), (sx * X, -0.07), stroke: 0.5pt)
      }
      content((sx * -1, -0.1), text(size: 7pt)[$-1$], anchor: "north-east", padding: 0.02)
      content((sx * 1 - 0.04, -0.1), text(size: 7pt)[$1$], anchor: "north-east", padding: 0.02)
      // the oval -1 <= X <= 0 and the branch X >= 1, parametrized by Y >= 0 halves
      let half(X0, X1, N) = range(0, N + 1).map(i => {
        let t = i / N
        let X = X0 + (X1 - X0) * (1 - calc.cos(calc.pi * t)) / 2
        (X, calc.sqrt(calc.max(cub(X), 0)))
      })
      let oval = half(-1, 0, 60)
      line(..(oval + oval.rev().map(((X, Y)) => (X, -Y))).map(T), close: true, stroke: 0.9pt + blue)
      let br = range(0, 81).map(i => { let t = i / 80; let X = 1 + 1.62 * t * t; (X, calc.sqrt(cub(X))) })
      line(..(br.rev().map(((X, Y)) => (X, -Y)) + br).map(T), stroke: 0.9pt + blue)
      // the line X = tau_0
      line(T((tau0, -8.0)), T((tau0, 8.0)), stroke: (paint: gray, dash: "dashed", thickness: 0.6pt))
      content((sx * tau0 + 0.03, -0.1), text(size: 7pt)[$tau_0$], anchor: "north-west", padding: 0.02)
      // the points P_1, P_2, P_3 and (tau_0, +-Y)
      let an = ("north-west", "north-east", "south-east")
      for (i, p) in P.enumerate() {
        vtx(T(p), name: $P_#(i + 1)$, anchor: an.at(i), r: 0.055)
      }
      vtx(T((tau0, Y0)), name: $(tau_0, Y)$, anchor: "west", fill: red, r: 0.055)
      vtx(T((tau0, -Y0)), name: $(tau_0, -Y)$, anchor: "west", fill: red, r: 0.055)
      content((sx * 0.6, -3.05), text(size: 8pt)[(a) the cubic $Y^2 = 4 X^3 - 4 X$])
    }),
    cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let (x0, x1, v0, v1) = (-6.5, 5.5, -6.5, 7.0)
      let sc = 0.3
      let T((u, v)) = (sc * u, sc * v)
      line(T((x0, 0)), T((x1 + 0.5, 0)), mark: (end: ">", fill: black), stroke: 0.5pt)
      line(T((0, v0)), T((0, v1 + 0.5)), mark: (end: ">", fill: black), stroke: 0.5pt)
      content(T((x1 + 0.5, 0)), $y_1$, anchor: "west", padding: 0.08)
      content(T((0, v1 + 0.5)), $phi_tau (y_1)$, anchor: "south", padding: 0.08)
      line(T((calc.max(x0, v0), calc.max(x0, v0))), T((calc.min(x1, v1), calc.min(x1, v1))),
        stroke: (paint: gray, thickness: 0.6pt))
      // graph of phi_tau, cut at the pole and clipped to the window
      let graph(tau, st) = {
        let N = 900
        let seg = ()
        let prev = none
        for i in range(0, N + 1) {
          let y = x0 + (x1 - x0) * i / N
          let v = phim(tau, y)
          let inside = v >= v0 and v <= v1
          if inside and (prev == none or calc.abs(v - prev) < 3) {
            seg.push((y, v))
          } else {
            if seg.len() > 1 { line(..seg.map(T), stroke: st) }
            seg = if inside { ((y, v),) } else { () }
          }
          prev = v
        }
        if seg.len() > 1 { line(..seg.map(T), stroke: st) }
      }
      graph(tau1, (paint: luma(110), dash: "dashed", thickness: 0.8pt))
      graph(tau0, 0.9pt + blue)
      for y in fix { vtx(T((y, y)), fill: red, r: 0.055) }
      content(T((0, -9.0)), text(size: 8pt)[(b) the map $phi_tau = phi_3 phi_2 phi_1$])
    }),
  )
}
