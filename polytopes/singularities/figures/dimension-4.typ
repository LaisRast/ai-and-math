#import "../preamble.typ": *
#let nmsub(a, b) = (a.at(0) - b.at(0), a.at(1) - b.at(1), a.at(2) - b.at(2))
#let nmdot(a, b) = a.at(0) * b.at(0) + a.at(1) * b.at(1) + a.at(2) * b.at(2)
#let nmcross(a, b) = (a.at(1) * b.at(2) - a.at(2) * b.at(1), a.at(2) * b.at(0) - a.at(0) * b.at(2),
  a.at(0) * b.at(1) - a.at(1) * b.at(0))
// orthogonal projection; d is the direction towards the viewer
#let nmview(phi, theta) = {
  let (cp, sp, ct, st) = (calc.cos(phi), calc.sin(phi), calc.cos(theta), calc.sin(theta))
  (d: (cp * ct, sp * ct, st),
   pr: p => (-sp * p.at(0) + cp * p.at(1), -cp * st * p.at(0) - sp * st * p.at(1) + ct * p.at(2)))
}
// is the face f (cyclic list of indices) of a polytope with 0 in its interior turned to the viewer?
#let nmfront(V, f, d) = {
  let n = nmcross(nmsub(V.at(f.at(1)), V.at(f.at(0))), nmsub(V.at(f.at(2)), V.at(f.at(0))))
  nmdot(n, d) * nmdot(n, V.at(f.at(0))) > 0
}
// all edges of the polytope; hidden ones dashed; the edges listed in `marked` in the accent colour
#let nmskel(V, F, view, marked: ()) = {
  import cetz.draw: line
  let vis = (:)
  for f in F {
    let front = nmfront(V, f, view.d)
    for k in range(f.len()) {
      let (a, b) = (f.at(k), f.at(calc.rem(k + 1, f.len())))
      let key = str(calc.min(a, b)) + "-" + str(calc.max(a, b))
      vis.insert(key, vis.at(key, default: false) or front)
    }
  }
  for (key, v) in vis {
    let ab = key.split("-").map(int)
    let col = if marked.contains(key) { acc } else { black }
    let th = if marked.contains(key) { 1.1pt } else { 0.7pt }
    line((view.pr)(V.at(ab.at(0))), (view.pr)(V.at(ab.at(1))),
      stroke: if v { (paint: col, thickness: th) } else { (paint: col, thickness: 0.6pt, dash: "dashed") })
  }
}
#let nmfill(V, F, view, col) = {
  import cetz.draw: line
  for f in F {
    if nmfront(V, f, view.d) { line(..f.map(i => (view.pr)(V.at(i))), close: true, fill: col, stroke: none) }
  }
}
// label anchor that puts the label on the side of p away from the centre of the drawing
#let nmanchor(p) = {
  let k = calc.rem(int(calc.round(calc.atan2(p.at(0), p.at(1)).deg() / 45)) + 8, 8)
  ("west", "south-west", "south", "south-east", "east", "north-east", "north", "north-west").at(k)
}
// gyrobifastigium: q_1..q_4, s_+, s_-, t_+, t_-
#let nmG = ((1, 1, 0), (-1, 1, 0), (-1, -1, 0), (1, -1, 0), (1, 0, 1), (-1, 0, 1), (0, 1, -1), (0, -1, -1))
#let nmGup = ((0, 1, 5, 4), (2, 3, 4, 5), (0, 3, 4), (1, 2, 5))
#let nmGlo = ((0, 3, 7, 6), (1, 2, 7, 6), (0, 1, 6), (2, 3, 7))
// T_5: p_0..p_4, s_1..s_3, t_1..t_3
#let nmT = ((2, -2, 0), (4, 0, 0), (0, 4, 0), (-4, 0, 0), (-2, -2, 0),
  (2, 0, 2), (0, 1, 3), (-2, 0, 2), (2, 0, -2), (0, 1, -3), (-2, 0, -2))
#let nmTup = ((0, 1, 5), (1, 2, 6, 5), (2, 3, 7, 6), (3, 4, 7), (4, 0, 5, 6, 7))
#let nmTlo = ((0, 1, 8), (1, 2, 9, 8), (2, 3, 10, 9), (3, 4, 10), (4, 0, 8, 9, 10))
// K: (0,1,2), (0,-1,2), (0,1,-1), (0,-1,-1), (1,0,1), (-1,0,1), (1,0,-2), (-1,0,-2);
// quadrilaterals Q_1..Q_4 in the planes y1 + y2 = 1, y1 - y2 = 1, -y1 - y2 = 1, -y1 + y2 = 1
#let nmK = ((0, 1, 2), (0, -1, 2), (0, 1, -1), (0, -1, -1), (1, 0, 1), (-1, 0, 1), (1, 0, -2), (-1, 0, -2))
#let nmKq = ((0, 4, 6, 2), (4, 1, 3, 6), (1, 5, 7, 3), (5, 0, 2, 7))
#let nmKt = ((0, 1, 4), (0, 1, 5), (2, 6, 7), (3, 6, 7))

#let fig-two-polytopes = grid(columns: (1fr, 1fr), align: center + horizon,
    cetz.canvas(length: 1.05cm, {
      import cetz.draw: *
      let view = nmview(-46deg, 17deg)
      let pr = view.pr
      nmfill(nmG, nmGup.slice(0, 2), view, luma(205))
      nmfill(nmG, nmGlo.slice(0, 2), view, luma(232))
      line(..range(4).map(i => pr(nmG.at(i))), close: true, fill: acc.transparentize(85%), stroke: none)
      nmskel(nmG, nmGup + nmGlo, view, marked: ("0-1", "1-2", "2-3", "0-3"))
      let nm = ($vb(q)_1$, $vb(q)_2$, $vb(q)_3$, $vb(q)_4$, $vb(s)_+$, $vb(s)_-$, $vb(t)_+$, $vb(t)_-$)
      let an = ("west", "south-west", "east", "north-west", "south", "south", "north", "north")
      for i in range(8) { vtx(pr(nmG.at(i)), name: nm.at(i), anchor: an.at(i)) }
    }),
    cetz.canvas(length: 0.45cm, {
      import cetz.draw: *
      let view = nmview(-80deg, 14deg)
      let pr = view.pr
      nmfill(nmT, nmTup, view, luma(215))
      nmfill(nmT, nmTlo, view, luma(238))
      line(..range(5).map(i => pr(nmT.at(i))), close: true, fill: acc.transparentize(90%), stroke: none)
      nmskel(nmT, nmTup + nmTlo, view, marked: ("0-1", "1-2", "2-3", "3-4", "0-4"))
      let nm = ($vb(p)_0$, $vb(p)_1$, $vb(p)_2$, $vb(p)_3$, $vb(p)_4$, $vb(s)_1$, $vb(s)_2$, $vb(s)_3$, $vb(t)_1$, $vb(t)_2$, $vb(t)_3$)
      for i in range(11) {
        let an = if i == 0 { "south-east" } else if i == 4 { "south-west" } else { nmanchor(pr(nmT.at(i))) }
        vtx(pr(nmT.at(i)), name: nm.at(i), anchor: an, r: 0.13, pad: 0.24)
      }
    }),
  )

#let fig-two-sheets = cetz.canvas(length: 0.95cm, {
    import cetz.draw: *
    let o(dx, x, y, z) = (dx + x - 0.42 * y, 0.3 * y + z)
    let dotr(p) = circle(p, radius: 0.055, fill: acc, stroke: none)
    // (a) flat, hinge locked
    line(o(0, -1.7, -1, 0), o(0, 0.6, -1, 0), o(0, 0.6, 1, 0), o(0, -1.7, 1, 0), close: true,
      fill: luma(205), stroke: 0.7pt)
    line(o(0, -0.6, -1, 0), o(0, 1.7, -1, 0), o(0, 1.7, 1, 0), o(0, -0.6, 1, 0), close: true,
      fill: luma(232).transparentize(35%), stroke: 0.7pt)
    for p in ((-0.35, -0.6), (0.35, -0.35), (-0.3, 0.3), (0.3, 0.7)) { dotr(o(0, p.at(0), p.at(1), 0)) }
    content(o(0, -1.35, -0.55, 0), text(size: 8pt)[$A$])
    content(o(0, 1.35, 0.55, 0), text(size: 8pt)[$A'$])
    content((0.1, -1.2), text(size: 8pt)[(a) $A = A'$, hinge locked])
    // (b) bent, hinge open
    let c = calc.cos(38deg)
    let s = calc.sin(38deg)
    line(o(5, 0, -1, 0), o(5, 1.7, -1, 0), o(5, 1.7, 1, 0), o(5, 0, 1, 0),
      stroke: (paint: luma(120), thickness: 0.5pt, dash: "dotted"))
    line(o(5, -1.7, -1, 0), o(5, 0, -1, 0), o(5, 0, 1, 0), o(5, -1.7, 1, 0), close: true,
      fill: luma(205), stroke: 0.7pt)
    line(o(5, 0, -1, 0), o(5, 1.7 * c, -1, 1.7 * s), o(5, 1.7 * c, 1, 1.7 * s), o(5, 0, 1, 0), close: true,
      fill: luma(232), stroke: 0.7pt)
    line(o(5, 0, -1, 0), o(5, 0, 1, 0), stroke: 1.1pt + acc)
    for y in (-0.6, -0.2, 0.2, 0.6) { dotr(o(5, 0, y, 0)) }
    line(..range(2, 18).map(k => o(5, 1.35 * calc.cos(k * 2deg), -1, 1.35 * calc.sin(k * 2deg))),
      stroke: 0.5pt + luma(90), mark: (end: ">", scale: 0.5))
    content(o(5, -1.35, -0.55, 0), text(size: 8pt)[$A$])
    content(o(5, 1.35 * c, 0.55, 1.35 * s), text(size: 8pt)[$A'$])
    content((5.1, -1.2), text(size: 8pt)[(b) $A != A'$, hinge open])
    // (c) the two sheets
    line(o(10, 0, -1, -0.55), o(10, 0, 1, -0.55), o(10, 0, 1, 0), o(10, 0, -1, 0), close: true,
      fill: luma(232), stroke: 0.7pt)
    line(o(10, -1.4, -1, 0), o(10, 1.4, -1, 0), o(10, 1.4, 1, 0), o(10, -1.4, 1, 0), close: true,
      fill: luma(205).transparentize(20%), stroke: 0.7pt)
    line(o(10, 0, -1, 0), o(10, 0, -1, 0.95), o(10, 0, 1, 0.95), o(10, 0, 1, 0), close: true,
      fill: luma(232), stroke: 0.7pt)
    line(o(10, 0, -1, 0), o(10, 0, 1, 0), stroke: 1.1pt + acc)
    vtx(o(10, 0, 0, 0), name: $vb(x)_0$, anchor: "west")
    content(o(10, -1.05, -0.55, 0), text(size: 8pt)[$F$])
    content(o(10, 0, 0.55, 0.65), text(size: 8pt)[$B$])
    content((10.1, -1.2), text(size: 8pt)[(c) $R0(cal(P))$ near $vb(x)_0$])
  })

#let fig-polytope-K = grid(columns: (1fr, 1fr), align: center + horizon,
    cetz.canvas(length: 0.95cm, {
      import cetz.draw: *
      let view = nmview(-18.4deg, 24deg)
      let pr = view.pr
      nmfill(nmK, nmKq, view, luma(222))
      nmskel(nmK, nmKq + nmKt, view, marked: ("4-6", "1-3", "5-7", "0-2"))
      for i in range(8) { vtx(pr(nmK.at(i)), r: 0.05) }
      for (a, b, nm) in ((4, 6, $r_1$), (1, 3, $r_2$), (5, 7, $r_3$), (0, 2, $r_4$)) {
        let (p, q) = (pr(nmK.at(a)), pr(nmK.at(b)))
        let m = (0.7 * p.at(0) + 0.3 * q.at(0), 0.7 * p.at(1) + 0.3 * q.at(1))
        content(m, text(size: 8pt, fill: acc, nm), anchor: if m.at(0) > 0 { "west" } else { "east" }, padding: 0.08)
      }
    }),
    cetz.canvas(length: 1.2cm, {
      import cetz.draw: *
      let c = ((1, 0), (0, -1), (-1, 0), (0, 1))
      line(..c, close: true, fill: luma(222), stroke: 0.7pt)
      line((0, 1), (0, -1), stroke: 0.7pt)
      line((1, 0), (-1, 0), stroke: (thickness: 0.6pt, dash: "dashed"))
      for p in c { circle(p, radius: 0.07, fill: acc, stroke: none) }
      let rn = (($r_1$, "west"), ($r_2$, "north"), ($r_3$, "east"), ($r_4$, "south"))
      for (k, p) in c.enumerate() {
        content(p, text(size: 8pt, fill: acc, rn.at(k).at(0)), anchor: rn.at(k).at(1), padding: 0.14)
      }
      let qn = (($Q_1$, "south-west"), ($Q_2$, "north-west"), ($Q_3$, "north-east"), ($Q_4$, "south-east"))
      for (k, (nm, an)) in qn.enumerate() {
        let (p, q) = (c.at(calc.rem(k + 3, 4)), c.at(k))
        content(((p.at(0) + q.at(0)) / 2, (p.at(1) + q.at(1)) / 2), text(size: 8pt, nm), anchor: an, padding: 0.1)
      }
    }),
  )
