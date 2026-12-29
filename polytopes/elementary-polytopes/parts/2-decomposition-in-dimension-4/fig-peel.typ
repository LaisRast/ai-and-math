#import "notation.typ": *
#let fig-peel() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let lab(p, t) = content(p, text(size: 8pt, t))
    let blk = 0.6pt
    let dash = (paint: luma(110), thickness: 0.5pt, dash: "dashed")
    let dot(p) = circle(p, radius: 0.055, fill: black, stroke: none)
    let red = (paint: acc, thickness: 1pt)
    let node(p, t, fl: white, st: blk) = { circle(p, radius: 0.3, fill: fl, stroke: st); lab(p, t) }
    let deg = (paint: acc, thickness: 1pt, dash: "densely-dashed")
    let b0 = (1.9, 3.9)
    let b1 = (0.95, 2.7)
    let b2 = (2.85, 2.7)
    let b3 = (0.1, 1.4)
    let b4 = (1.6, 1.4)
    let b5 = (2.85, 1.4)
    let b6 = (1.6, 0.1)
    for (p, q) in ((b0, b2), (b2, b5), (b0, b1)) { line(p, q, stroke: blk) }
    for (p, q) in ((b1, b3), (b1, b4), (b4, b6)) { line(p, q, stroke: 1.6pt) }
    node(b0, $B_0$)
    node(b1, $B_1$, fl: lightblue, st: 1.6pt)
    node(b2, $B_2$)
    node(b3, $B_3$, fl: lightblue)
    node(b4, $B_4$, fl: lightblue, st: deg)
    node(b5, $B_5$)
    node(b6, $B_6$, fl: lightblue)
    lab((2.6, 4.05), [root])
    lab((0.0, 2.9), [top of $G$])
    let o = 4.3
    let p1 = (o + 0.1, 1.5)
    let p2 = (o + 0.75, 3.1)
    let p3 = (o + 2.2, 3.35)
    let p4 = (o + 3.4, 2.2)
    let p5 = (o + 2.6, 0.75)
    let p6 = (o + 0.9, 0.6)
    line(p1, p2, p3, p4, p5, p6, close: true, fill: lightblue, stroke: 0.8pt)
    line(p2, p6, stroke: blk)
    line(p3, p5, stroke: red)
    for p in (p1, p2, p3, p4, p5, p6) { dot(p) }
    lab((o + 0.5, 1.7), $B_3$)
    lab((o + 1.55, 2.0), $B_1$)
    lab((o + 2.87, 2.05), $B_6$)
    lab((o + 2.72, 3.55), $sigma = G inter B_4$)
    lab((o + 1.5, 0.3), $G$)
    lab((3.4, -0.75), [(a)])
    let w = 9.4
    let q0 = (w + 0, 0.6)
    let q4 = (w + 2.2, 0.35)
    let q5 = (w + 3.3, 1.35)
    let q6 = (w + 1.1, 1.6)
    let q2 = (w + 1.65, 3.6)
    line(q2, q4, q6, close: true, fill: lightblue, stroke: none)
    line(q0, q6, stroke: dash)
    line(q6, q5, stroke: dash)
    line(q2, q6, stroke: dash)
    line(q0, q4, q5, stroke: blk)
    for q in (q0, q4, q5) { line(q2, q, stroke: blk) }
    line(q4, q6, stroke: (paint: acc, thickness: 1pt, dash: "dashed"))
    for q in (q0, q4, q5, q6, q2) { dot(q) }
    lab((q0.at(0) - 0.2, q0.at(1)), $0$)
    lab((q4.at(0) + 0.05, q4.at(1) - 0.24), $4$)
    lab((q5.at(0) + 0.2, q5.at(1)), $5$)
    lab((q6.at(0) - 0.17, q6.at(1) + 0.17), $6$)
    lab((q2.at(0), q2.at(1) + 0.24), $2$)
    lab((w + 1.65, -0.75), [(b)])
  }),
  caption: [(a) A tree of pieces with the root $B_0$, and a facet $G$ that meets four of them, one dimension lower. The pieces of $supp(G) = {B_1, B_3, B_4, B_6}$ are blue; they are connected in the tree, and the one nearest to the root, $B_1$, is the top of $G$. The parts of $G$ are named after the pieces. The two sections that give the seams of $B_4$ on the
    path from $B_1$ to $B_6$ meet $G$ in the same triangle $sigma$ (red), so $G$ is degenerate at $B_4$. (b) The facet $02456$ of @p2-ex-degenerate, a pyramid with the apex $2$ over a quadrilateral. The triangle $246$ (blue) is all that the piece in the middle of the path has in common with it.],
)
