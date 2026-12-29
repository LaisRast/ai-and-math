#import "../preamble.typ": *
#let ngG = ((0,0,1),(0,1,-2),(0,1,0),(0,-1,-1),(1,-1,-1),(1,-1,1),(-1,0,1),(-1,0,0),(1,1,0),
  (-1,-1,-1),(-2,-3,2),(-8,-7,3),(-1,-2,0),(7,8,3),(-2,2,-3),(1,0,-3),(4,1,1),(0,3,1))
#let ngLines = ((0,1,2,3,17),(0,4,5,14),(0,6,7,15),(0,8,9),(1,5,6),(1,8,10),(2,4,6,10),(2,5,9),
  (2,7,8,12),(3,4,7,9,16),(3,6,8),(4,11,12,17),(8,11,13,15),(9,10,13),(10,11,14,16),(12,13,14))
#let ngdot(a, p) = a.at(0) * p.at(0) + a.at(1) * p.at(1) + a.at(2) * p.at(2)
// the point w(a, b) of the real branch of the cubic on the line through U in direction (a, b, 0)
#let ngbranch(t) = {
  let (a, b) = (calc.cos(t), calc.sin(t))
  let c = 5 * a * a * a - 4 * a * a * b - 5 * a * b * b + 4 * b * b * b
  let q = -35 * a * a + 65 * a * b - 35 * b * b
  (-8 * c - q * a, -7 * c - q * b, 3 * c)
}
// draws the branch in the affine chart p -> chart(p), where den(p) = 0 is the line at infinity
#let ngcurve(chart, den, box, n: 1500) = {
  import cetz.draw: line
  let seg = ()
  for k in range(n + 1) {
    let w = ngbranch(calc.pi * k / n)
    let ok = false
    if calc.abs(den(w)) > 1e-9 {
      let p = chart(w)
      if p.at(0) > box.at(0) and p.at(0) < box.at(1) and p.at(1) > box.at(2) and p.at(1) < box.at(3) {
        ok = true
        seg.push(p)
      }
    }
    if not ok or k == n {
      if seg.len() > 1 { line(..seg, stroke: 1.1pt + acc) }
      seg = ()
    }
  }
}

#let fig-configuration = cetz.canvas(length: 2.45cm, {
    import cetz.draw: *
    let L = (5, -1, -2)
    let chart(p) = {
      let d = ngdot(L, p)
      (ngdot((0.167, 2.466, 0.508), p) / d, ngdot((-0.987, 0.671, -2.998), p) / d)
    }
    let pts = ngG.map(chart)
    let box = (-2.6, 1.95, -2.25, 2.4)
    line(chart((1, 0, -1)), chart((1, 1, -1)), chart((1, 1, 0)), close: true, fill: luma(225), stroke: none)
    for l in ngLines {
      let ps = l.map(i => pts.at(i))
      let far = (0, 1, 0)
      for i in range(ps.len()) { for j in range(i) {
        let dd = calc.pow(ps.at(i).at(0) - ps.at(j).at(0), 2) + calc.pow(ps.at(i).at(1) - ps.at(j).at(1), 2)
        if dd > far.at(2) { far = (i, j, dd) }
      } }
      let (p, q) = (ps.at(far.at(0)), ps.at(far.at(1)))
      let e = 0.1 / calc.sqrt(far.at(2))
      let st = if l.contains(11) { 0.9pt + black } else if l == (12, 13, 14) {
        (paint: black, thickness: 0.9pt, dash: "dashed") } else { 0.5pt + luma(130) }
      line((p.at(0) + e * (p.at(0) - q.at(0)), p.at(1) + e * (p.at(1) - q.at(1))),
        (q.at(0) + e * (q.at(0) - p.at(0)), q.at(1) + e * (q.at(1) - p.at(1))), stroke: st)
    }
    ngcurve(chart, w => ngdot(L, w), box)
    let an = ("south-east", "south", "east", "south-east", "north-east", "north-east", "south-west",
      "north-east", "north", "west", "west", "south-west", "west", "west", "east",
      "south-east", "north-west", "south")
    for (i, p) in pts.enumerate() {
      let fl = if i == 11 { acc } else if i >= 15 { white } else { black }
      let nm = if i == 11 { text(fill: acc)[$vb(U)$] } else { [#i] }
      vtx(p, name: nm, fill: fl, anchor: an.at(i))
    }
  })

#let fig-triangle = cetz.canvas(length: 2.3cm, {
    import cetz.draw: *
    let box = (-1.75, 2.45, -2.0, 0.75)
    line((0, -1), (1, -1), (1, 0), close: true, fill: luma(225), stroke: none)
    let st = 0.6pt + luma(110)
    line((-1.75, -1), (2.45, -1), stroke: st)
    line((1, -2.0), (1, 0.75), stroke: st)
    line((-1.0, -2.0), (1.75, 0.75), stroke: st)
    ngcurve(w => (w.at(1) / w.at(0), w.at(2) / w.at(0)), w => w.at(0), box)
    vtx((0, -1), name: $vb(c)_1$, anchor: "north-west")
    vtx((1, -1), name: $vb(c)_2$, anchor: "north-west")
    vtx((1, 0), name: $vb(c)_3 = vb(z)_2$, anchor: "east")
    vtx((7 / 8, -3 / 8), name: text(fill: acc)[$vb(U)$], anchor: "east", fill: acc)
    vtx((1.5, -1), name: $vb(z)_3$, anchor: "south-west")
    vtx((-1, -1), name: $vb(z)_1$, anchor: "south-east")
    content((2.45, -1), text(size: 8pt)[$x + z = 0$], anchor: "south-east", padding: 0.1)
    content((1, -1.95), text(size: 8pt)[$x = y$], anchor: "south-west", padding: 0.1)
    content((-1.0, -2.0), text(size: 8pt)[$-x + y - z = 0$], anchor: "south-west", padding: (left: 0.25))
    content((0.67, -0.72), text(size: 8pt)[$Delta$])
  })
