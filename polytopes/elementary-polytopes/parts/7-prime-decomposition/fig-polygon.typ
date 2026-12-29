#import "notation.typ": *
#let fig-polygon() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let blue = rgb("#cfdcf0")
    let lab(p, body, size: 8pt, ..args) = content(p, text(size: size, body), ..args)
    let x(s) = 2.25 + 0.92 * (s - 1)
    let xl = 0.75        // the path before
    let xr = x(11) + 1.6 // the path after
    let steps = (
      ("II", 0, "w1"), ("II", 0, "w2"), ("I", 0, "p-1"), ("II", 0, "w4"), ("I", 1, "p-2"), ("II", 0, "w6"),
      ("I", 1, "p-3"), ("I", 0, "w4"), ("II", 0, "w9"), ("I", 1, "p0"), ("I", 1, "w2"),
    )
    let dy = 0.4
    let rows = ("p-4", "p-3", "w6", "p-2", "w4", "w1", "p-1", "w2", "w9", "p0", "p1")
    let y(r) = -dy * rows.position(n => n == r)
    let names = (
      "p-4": $p_(-4)$, "p-3": $p_(-3)$, "p-2": $p_(-2)$, "p-1": $p_(-1)$, "p0": $p_0$, "p1": $p_1$,
      "w1": $w_1$, "w2": $w_2$, "w4": $w_4$, "w6": $w_6$, "w9": $w_9$,
    )
    let ybot = y("p1")
    for s in range(1, 12) {
      line((x(s), 0.45), (x(s), ybot - 0.15), stroke: (paint: gray, thickness: 0.3pt, dash: "dotted"))
    }
    let yb = 1.05
    for s in range(1, 12) {
      let (kind, q, r) = steps.at(s - 1)
      rect((x(s) - 0.4, yb - 0.42), (x(s) + 0.4, yb + 0.42), stroke: 0.6pt, radius: 0.08,
        fill: if q >= 1 { blue } else { white })
      lab((x(s), yb + 0.16), size: 9pt, kind)
      lab((x(s), yb - 0.19), $q = #q$)
      lab((x(s), yb + 0.66), size: 7.5pt, str(s))
    }
    lab((xl, yb + 0.66), size: 7.5pt)[step]
    lab((xl, yb + 0.16))[type]
    let bend(r, side) = side * 0.5 * calc.pow(calc.abs(y(r) - ybot / 2) / (ybot / 2), 2)
    let pl(r) = (xl + bend(r, 1), y(r))
    let pr(r) = (xr - 0.5 + bend(r, 1), y(r))
    let before = ("p-4", "p-3", "p-2", "p-1", "p0", "p1")
    let after = ("p-4", "w6", "w1", "w9", "p1")
    let ext(a, b, t) = (a.at(0) + t * (a.at(0) - b.at(0)), a.at(1) + t * (a.at(1) - b.at(1)))
    for (pp, path) in ((pl, before), (pr, after)) {
      line(..path.map(pp), stroke: 0.9pt)
      let n = path.len()
      let d = 0.45 / calc.sqrt(calc.pow(pp(path.at(0)).at(0) - pp(path.at(1)).at(0), 2) + calc.pow(pp(path.at(0)).at(1) - pp(path.at(1)).at(1), 2))
      line(pp(path.at(0)), ext(pp(path.at(0)), pp(path.at(1)), d), stroke: (thickness: 0.9pt, dash: "dotted"))
      line(pp(path.at(n - 1)), ext(pp(path.at(n - 1)), pp(path.at(n - 2)), d), stroke: (thickness: 0.9pt, dash: "dotted"))
    }
    let born = (:)
    let dead = (:)
    for s in range(1, 12) {
      let (kind, q, r) = steps.at(s - 1)
      if kind == "II" { born.insert(r, s) } else { dead.insert(r, s) }
    }
    for r in rows {
      let a = if r in born { (x(born.at(r)), y(r)) } else { pl(r) }
      let b = if r in dead { (x(dead.at(r)), y(r)) } else { pr(r) }
      line(a, b, stroke: 0.6pt)
      if r in born {
        circle(a, radius: 0.06, fill: white, stroke: 0.6pt)
        if r in dead { lab((a.at(0) - 0.27, a.at(1)), names.at(r)) }
      }
      if r in dead {
        line((b.at(0) - 0.07, b.at(1) - 0.07), (b.at(0) + 0.07, b.at(1) + 0.07), stroke: 0.8pt)
        line((b.at(0) - 0.07, b.at(1) + 0.07), (b.at(0) + 0.07, b.at(1) - 0.07), stroke: 0.8pt)
      }
    }
    for r in before {
      circle(pl(r), radius: 0.06, fill: black, stroke: none)
      lab((pl(r).at(0) - 0.12, y(r)), names.at(r), anchor: "east")
    }
    for r in after {
      circle(pr(r), radius: 0.06, fill: if r in born { white } else { black }, stroke: 0.6pt)
      lab((pr(r).at(0) + 0.14, y(r)), names.at(r), anchor: "west")
    }
    lab((xl + 0.1, ybot - 0.62))[$k$-gon]
    lab((xr - 0.2, ybot - 0.62))[$(k - 1)$-gon]
  }),
  caption: [The eleven moves of @p7-tab-eleven from $S_k$ to $S_(k-1)$, $k >= 7$. Left and right:
    the path $p_(-4), ..., p_1$ of the $k$-gon and the path $p_(-4), w_6, w_1, w_9, p_1$ that
    replaces it. A move of type II creates the vertex $w_s$ (circle) and a move of type I
    removes a vertex (cross); the horizontal line of a vertex shows the steps at which it is
    present. The seven flips are white and the four moves with $q = 1$ blue. The vertices
    $t_0, t_1, t_2$ of the triangle are not shown.],
)
