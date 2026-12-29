#import "notation.typ": *
#let fig-pushed() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let red = (paint: acc, thickness: 0.9pt)
    let dash = (paint: luma(110), thickness: 0.5pt, dash: "dashed")
    let lab(p, d, t) = content((p.at(0) + d.at(0), p.at(1) + d.at(1)), text(size: 8pt, t))
    let mix(p, q, t) = (p.at(0) * (1 - t) + q.at(0) * t, p.at(1) * (1 - t) + q.at(1) * t)
    let L(ox) = (
      p: (ox + 0.0, 0.45),
      o: (ox + 0.95, -0.55),
      o1: (ox + 3.0, -0.55),
      r: (ox + 3.9, 0.45),
      z: (ox + 1.9, 1.15),
      a: (ox + 1.95, 3.6),
    )
    let A = L(0)
    line(A.p, A.o, A.o1, A.r, A.z, close: true, fill: luma(238), stroke: none)
    line(A.p, A.z, A.r, stroke: dash)
    line(A.a, A.z, stroke: dash)
    line(A.p, A.o, A.o1, A.r, stroke: 0.6pt)
    for q in (A.p, A.o, A.o1, A.r) { line(A.a, q, stroke: 0.6pt) }
    for q in (A.p, A.o, A.o1, A.r, A.z, A.a) { circle(q, radius: 0.055, fill: black, stroke: none) }
    let e = mix(A.o, A.o1, 0.5)
    circle(e, radius: 0.055, fill: white, stroke: 0.6pt)
    for (q, t) in ((A.o, 0.3), (A.o1, 0.3)) {
      line(q, mix(q, A.a, t), stroke: (paint: acc, thickness: 1.2pt), mark: (end: ">", fill: acc, scale: 0.7))
    }
    lab(A.a, (0, 0.24), $a$)
    lab(A.o, (-0.1, -0.24), $o$)
    lab(A.o1, (0.1, -0.24), $o'$)
    lab(e, (0, -0.25), $v_e$)
    lab((1.95, 0.35), (0, 0), $L$)
    lab(e, (0, -0.85), [(a)])
    let B = L(6.2)
    let eb = mix(B.o, B.o1, 0.5)
    let s = mix(B.o, B.a, 0.3)
    let s1 = mix(B.o1, B.a, 0.3)
    line(B.p, eb, B.r, B.z, close: true, fill: luma(238), stroke: none)
    line(B.p, B.z, B.r, stroke: dash)
    line(B.a, B.z, stroke: dash)
    line(s, B.p, eb, close: true, fill: lightblue, stroke: none)
    line(s1, eb, B.r, close: true, fill: lightblue, stroke: none)
    line(B.p, eb, B.r, stroke: 0.6pt)
    line(B.p, s, eb, s1, B.r, stroke: 0.6pt)
    for q in (B.p, s, s1, B.r) { line(B.a, q, stroke: 0.6pt) }
    line(B.p, B.o, B.o1, B.r, stroke: (paint: luma(150), thickness: 0.5pt, dash: "dotted"))
    for q in (B.p, eb, B.r, B.z, B.a) { circle(q, radius: 0.055, fill: black, stroke: none) }
    for q in (s, s1) { circle(q, radius: 0.06, fill: acc, stroke: none) }
    lab(B.a, (0, 0.24), $a$)
    lab(s, (0.27, 0.08), $s_o$)
    lab(s1, (-0.27, 0.1), $s_(o')$)
    lab(eb, (0, -0.25), $v_e$)
    lab((7.38, 0.2), (0, 0), $S_o$)
    lab((8.98, 0.2), (0, 0), $S_(o')$)
    lab((8.17, 0.15), (0, 0), $K$)
    lab(eb, (0, -0.85), [(b)])
  }),
  caption: [A pushed pyramid, one dimension lower. (a) The pyramid over a pentagon $L$ with $D = {o, o'}$; the points of $D$ are pushed towards the apex $a$, as the arrows indicate, and on the edge $o o'$ a
    point $v_e$ is chosen. (b) The result: the base $K$ is the convex hull of $v_e$ and of the vertices outside $D$, at every pushed vertex there is a new simplex facet $S_o$ (blue), and the
    face over the edge $o o'$ has become the quadrilateral $a s_o v_e s_(o')$.],
)
