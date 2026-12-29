#import "notation.typ": *
#let fig-section() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let add(p, q) = (p.at(0) + q.at(0), p.at(1) + q.at(1))
    let dash = (paint: luma(110), thickness: 0.5pt, dash: "dashed")
    let pr(p) = (p.at(0) + 0.45 * p.at(1), p.at(2) + 0.3 * p.at(1))
    let c(i, j, k) = pr((1.9 * i, 1.9 * j, 1.9 * k))
    let cube(o, what) = {
      let P(i, j, k) = add(o, c(i, j, k))
      let x = P(0, 1, 1)
      let y = P(1, 0, 1)
      let z = P(1, 1, 0)
      if what == "all" or what == "big" {
        line(x, y, z, close: true, fill: lightblue, stroke: none)
        line(P(0, 0, 0), P(0, 1, 0), stroke: dash)
        line(P(0, 1, 0), P(1, 1, 0), stroke: dash)
        line(P(0, 1, 0), P(0, 1, 1), stroke: dash)
        line(P(0, 0, 0), P(1, 0, 0), P(1, 0, 1), P(0, 0, 1), close: true, stroke: 0.6pt)
        line(P(1, 0, 0), P(1, 1, 0), stroke: 0.6pt)
        line(P(0, 0, 1), P(0, 1, 1), stroke: 0.6pt)
      }
      if what == "all" {
        line(P(1, 1, 0), P(1, 1, 1), P(0, 1, 1), stroke: 0.6pt)
        line(P(1, 0, 1), P(1, 1, 1), stroke: 0.6pt)
        line(x, y, stroke: (paint: black, thickness: 0.7pt, dash: "dotted"))
        line(y, z, stroke: (paint: black, thickness: 0.7pt, dash: "dotted"))
        line(z, x, stroke: (paint: luma(110), thickness: 0.7pt, dash: "dotted"))
        for p in (P(0, 0, 0), P(1, 0, 0), P(0, 1, 0), P(0, 0, 1), P(1, 1, 1)) {
          circle(p, radius: 0.05, fill: black, stroke: none)
        }
        content(add(P(1, 1, 1), (0.22, 0.12)), text(size: 8pt, $v$))
      }
      if what == "big" {
        line(x, y, stroke: 0.6pt)
        line(y, z, stroke: 0.6pt)
        line(z, x, stroke: dash)
        for p in (P(0, 0, 0), P(1, 0, 0), P(0, 1, 0), P(0, 0, 1)) {
          circle(p, radius: 0.05, fill: black, stroke: none)
        }
        content(add(P(0, 0, 0), (0.42, 1.2)), text(size: 9pt, $Q_2$))
      }
      if what == "tet" {
        line(x, y, z, close: true, fill: lightblue, stroke: none)
        line(x, y, stroke: 0.6pt)
        line(y, z, stroke: 0.6pt)
        line(z, x, stroke: dash)
        line(x, P(1, 1, 1), stroke: 0.6pt)
        line(y, P(1, 1, 1), stroke: 0.6pt)
        line(z, P(1, 1, 1), stroke: 0.6pt)
        circle(P(1, 1, 1), radius: 0.05, fill: black, stroke: none)
        content(add(P(1, 1, 1), (0.22, 0.12)), text(size: 8pt, $v$))
        content(add(P(1, 1, 1), (0.35, -0.75)), text(size: 9pt, $Q_1$))
      }
      for (p, n, d) in ((x, $x$, (-0.2, 0.12)), (y, $y$, (0.05, 0.22)), (z, $z$, (0.22, -0.05))) {
        circle(p, radius: 0.06, fill: acc, stroke: none)
        content(add(p, d), text(size: 8pt, n))
      }
    }
    cube((0, 0), "all")
    cube((5.6, 0), "big")
    cube((6.6, 0.45), "tet")
    content((1.4, -0.55), text(size: 8pt)[(a) $P$ and the section ${x, y, z}$])
    content((7.4, -0.55), text(size: 8pt)[(b) the pieces $Q_1$ and $Q_2$])
  }),
  caption: [A section and the cut for $d = 3$. (a) In the cube $P$ the three neighbours
    $x$, $y$, $z$ of the vertex $v$ lie pairwise in a common face, and no face contains all three.
    The plane $h$ of $x$, $y$, $z$ meets the cube in the triangle $x y z$ (blue). None of its three edges
    (dotted) is an edge of the cube: each is a diagonal of a square, so $m = 3$. (b) The
    plane cuts the cube into the pieces $Q_1$, a tetrahedron, and $Q_2$, which has seven vertices;
    the three squares at $v$ are cut. Without $x$, $y$, $z$ the graph of the cube has two components, one of them the vertex $v$. In dimension $d$ the triangle is a $(d-1)$-simplex, and
    $m <= d$ counts its ridges that are not faces of $P$.],
)
