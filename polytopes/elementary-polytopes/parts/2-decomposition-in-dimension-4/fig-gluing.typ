#import "notation.typ": *
#let fig-gluing() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let add(p, q) = (p.at(0) + q.at(0), p.at(1) + q.at(1))
    let dash = (paint: luma(110), thickness: 0.5pt, dash: "dashed")
    let thin = (paint: luma(150), thickness: 0.4pt)
    let pr(o, p) = (o.at(0) + p.at(0) + 0.4 * p.at(1), o.at(1) + p.at(2) + 0.25 * p.at(1))
    let x = (0, 0, 0)
    let y = (2.4, 0, 0)
    let z = (1.4, 1.8, 0)
    let up(p, h) = (p.at(0), p.at(1), p.at(2) + h)
    let panel(o, glued) = {
      let q(p) = pr(o, p)
      let (x1, y1, z1) = (up(x, 1.3), up(y, 1.5), up(z, 1.1))
      let (x2, y2, z2) = if glued {
        ((0.6, 0, -1.1), (1.8, 0, -1.1), (1.3, 0.9, -1.1))
      } else {
        (up(x, -1.2), up(y, -1.0), up(z, -1.3))
      }
      line(q(x), q(y), q(z), close: true, fill: lightblue, stroke: none)
      if glued {
        let oo = (1.2, 0, -2.2)
        for p in (x2, y2, z2) { line(q(p), q(oo), stroke: thin) }
        circle(q(oo), radius: 0.04, fill: luma(120), stroke: none)
        content(add(q(oo), (0.3, -0.05)), text(size: 8pt, $vb(o)'$))
        circle(q((1.2, 0, 0)), radius: 0.035, fill: black, stroke: none)
        content(add(q((1.2, 0, 0)), (0.05, -0.2)), text(size: 8pt, $vb(xi)_0$))
      }
      for (a, b) in ((x, z), (y, z), (z, z1), (z, z2), (x2, z2), (y2, z2)) { line(q(a), q(b), stroke: dash) }
      line(q(x1), q(y1), q(z1), close: true, stroke: 0.6pt)
      line(q(x), q(x1), stroke: 0.6pt)
      line(q(y), q(y1), stroke: 0.6pt)
      line(q(x), q(x2), q(y2), q(y), stroke: 0.6pt)
      if glued {
        line(q(x), q(y), stroke: (paint: black, thickness: 0.7pt, dash: "dotted"))
      } else {
        line(q(x), q(y), stroke: 0.6pt)
      }
      for p in (x, y, z, x1, y1, z1, x2, y2, z2) { circle(q(p), radius: 0.045, fill: black, stroke: none) }
      content(add(q(x), (-0.2, 0.0)), text(size: 8pt, $x$))
      content(add(q(y), (0.2, 0.0)), text(size: 8pt, $y$))
      content(add(q(z), (0.2, 0.08)), text(size: 8pt, $z$))
      content(add(q(x1), (0.9, -0.55)), text(size: 9pt, $Q_1$))
      content(add(q(x2), (0.55, 0.5)), text(size: 9pt, if glued { $psi(Q_2)$ } else { $Q_2$ }))
    }
    panel((0, 0), false)
    panel((6.2, 0), true)
    content((1.5, -2.75), text(size: 8pt)[(a) both pieces in tent form])
    content((7.7, -2.75), text(size: 8pt)[(b) $Q_1 union psi(Q_2)$ for $M = {x y}$])
  }),
  caption: [The proof of @p2-thm-gluing, one dimension lower: two $3$-polytopes are glued
    along triangular faces (blue), and $M$ is a set of edges of the triangle. (a) In tent form
    the faces of $Q_1$ and of $Q_2$ at the three edges of the triangle lie in three vertical
    walls. The union is convex, all three edges are merged, and here $x$, $y$, $z$ stop being
    vertices, because each of them has degree $3$ in both pieces: the vertex condition fails
    for $M = {x y, y z, z x}$. (b) The projective map $psi$ with $vb(xi)_0$ in the relative
    interior of the edge $x y$ fixes the plane of the triangle and sends the vertical
    direction to the point $vb(o)'$ below $vb(xi)_0$. The wall of $x y$ is mapped to itself,
    so the two faces at $x y$ form one face, of which $x y$ (dotted) is a diagonal; the
    walls of $y z$ and $z x$ are tilted, so these two edges remain edges.],
)
