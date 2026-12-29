#import "notation.typ": *
#let fig-pyramid() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let add(p, q) = (p.at(0) + q.at(0), p.at(1) + q.at(1))
    let dash = (paint: luma(110), thickness: 0.5pt, dash: "dashed")
    let thin = (paint: luma(165), thickness: 0.4pt)
    let red = (paint: acc, thickness: 0.8pt)
    let pr(p) = (p.at(0) + 0.4 * p.at(1), p.at(2) + 0.25 * p.at(1))
    let p1 = pr((0, 0, 0))
    let p2 = pr((2.4, 0, 0))
    let p3 = pr((1.2, 1.7, 0))
    let q1 = pr((0, 0, 1.9))
    let q2 = pr((2.4, 0, 1.9))
    let q3 = pr((1.2, 1.7, 1.9))
    let a = (5.6, 1.5)
    line(q2, q3, p1, close: true, fill: lightblue, stroke: none)
    for p in (p1, p2, p3, q1, q2, q3) { line(a, p, stroke: thin) }
    for (s, t) in ((p1, p3), (p2, p3), (p3, q3)) { line(s, t, stroke: dash) }
    line(p1, p2, q2, q1, close: true, stroke: 0.6pt)
    line(q1, q3, q2, stroke: 0.6pt)
    line(q2, q3, stroke: red)
    line(q2, p1, stroke: (paint: acc, thickness: 0.8pt, dash: "dotted"))
    line(q3, p1, stroke: (paint: acc, thickness: 0.8pt, dash: "dotted"))
    for p in (q2, q3, p1) { line(a, p, stroke: red) }
    for p in (p2, p3, q1) { circle(p, radius: 0.05, fill: black, stroke: none) }
    for p in (q2, q3, p1, a) { circle(p, radius: 0.06, fill: acc, stroke: none) }
    content(add(q1, (-0.2, 0.12)), text(size: 8pt, $v$))
    content(add(q2, (0.17, -0.2)), text(size: 8pt, $x$))
    content(add(q3, (0.0, 0.22)), text(size: 8pt, $y$))
    content(add(p1, (-0.2, -0.08)), text(size: 8pt, $z$))
    content(add(a, (0.25, 0.0)), text(size: 8pt, $a$))
    content(add(p2, (-0.6, -0.3)), text(size: 9pt, $K$))
  }),
  caption: [A section of a pyramid. The base $K$ is a triangular prism, drawn with the apex
    $a$ of $pyr(K)$ beside it (grey: the edges at $a$). The neighbours $x$, $y$, $z$ of the
    vertex $v$ are a triangular section of $K$ (blue): $x y$ is an edge of $K$, and $x z$ and
    $y z$ (dotted) are diagonals of squares, so $nu = 2$. Then ${a, x, y, z}$ (red) is a
    section of $pyr(K)$ with $m = 1 + nu = 3$: the triangle $a x y$ is a $2$-face, and the
    triangles $x y z$, $a x z$, $a y z$ are not. The pieces are the pyramids over the
    tetrahedron $v x y z$ and over the square pyramid that remains.],
)
