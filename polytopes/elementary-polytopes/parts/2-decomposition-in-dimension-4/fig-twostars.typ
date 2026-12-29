#import "notation.typ": *
#let fig-twostars() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let red = (paint: acc, thickness: 1.3pt)
    let u = (-1.3, 0)
    let v = (1.3, 0)
    let w = (0, 1.25)
    let y = (0, 2.6)
    let l1 = (-2.0, 2.5)
    let l2 = (-3.0, 1.3)
    let m1 = (2.0, 2.5)
    let m2 = (3.0, 1.3)
    let k1 = (-1.0, -1.35)
    let k2 = (0.9, -1.35)
    let p = (-3.3, -1.0)
    let q = (-1.8, -2.5)
    let q2 = (0.6, -2.6)
    let t = (3.1, -1.1)
    line(u, v, w, close: true, fill: lightblue, stroke: none)
    line(u, v, k2, k1, close: true, fill: lightblue, stroke: none)
    line(u, w, y, l1, l2, close: true, fill: luma(238), stroke: 0.6pt)
    line(v, w, y, m1, m2, close: true, fill: luma(238), stroke: 0.6pt)
    line(u, l2, p, close: true, stroke: 0.6pt)
    line(u, p, q, k1, close: true, stroke: 0.6pt)
    line(v, m2, t, close: true, stroke: 0.6pt)
    line(v, t, (2.2, -2.5), q2, k2, close: true, stroke: 0.6pt)
    line(k1, k2, stroke: 0.6pt)
    line(u, w, v, stroke: 0.6pt)
    line(u, v, stroke: 1.4pt)
    line(w, y, stroke: red)
    let dot(P) = circle(P, radius: 0.055, fill: black, stroke: none)
    for P in (u, v, w, y, l1, l2, m1, m2, k1, k2, p, q, q2, t, (2.2, -2.5)) { dot(P) }
    content((-1.5, -0.4), text(size: 8pt, $u$))
    content((1.5, -0.42), text(size: 8pt, $v$))
    content((0, 0.97), text(size: 8pt, $w$))
    content((0, 2.86), text(size: 8pt, $y$))
    content((0.05, 0.42), text(size: 8pt, $F_1$))
    content((0, -0.7), text(size: 8pt, $F_2$))
    content((-1.5, 1.6), text(size: 8pt, $Z'$))
    content((1.5, 1.6), text(size: 8pt, $Z''$))
    content((0.75, 2.25), text(size: 8pt, fill: acc)[extra])
  }),
  caption: [The facets at $u$ and at $v$, one dimension lower: facets are polygons, and bars are their
    edges. The facets $F_1$, $F_2$ that contain $u v$ are shaded blue. The facets $Z' in.rev u$ and $Z'' in.rev v$
    (grey) meet away from $u v$, in the vertex $y in Y$ and in the bar $w y$ (red). This bar lies in
    $Fw_u inter Fw_v$ and not in $Ed_(u v)$, so it is extra. For $4$-polytopes @p2-prop-star-count
    bounds the number of extra bars from below by $r - 3$ plus twice the number of vertices such as $y$, and @p2-lem-extra-bars bounds it from above.],
)
