#import "notation.typ": *
#let fig-crossing-sections() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let red = (paint: acc, thickness: 1pt)
    let blu = (paint: rgb("#2c5aa0"), thickness: 1pt)
    let redf = rgb("#c0392b").transparentize(80%)
    let bluf = rgb("#2c5aa0").transparentize(82%)
    let dot(p, c: black) = circle(p, radius: 0.06, fill: c, stroke: none)
    let lab(p, d, t) = content((p.at(0) + d.at(0), p.at(1) + d.at(1)), text(size: 8pt, t))
    let x = (0.0, 0.0)
    let v = (1.25, 0.95)
    let y = (4.3, 0.75)
    let u = (3.2, -0.55)
    let a = (1.55, 2.35)
    let c = (2.95, 2.35)
    let b = (1.6, -2.15)
    let d = (2.95, -2.15)
    line(x, v, y, u, close: true, fill: luma(232), stroke: 0.7pt)
    line(x, y, a, close: true, fill: redf, stroke: none)
    line(x, y, b, close: true, fill: redf, stroke: none)
    line(u, v, c, close: true, fill: bluf, stroke: none)
    line(u, v, d, close: true, fill: bluf, stroke: none)
    line(x, a, y, stroke: red)
    line(x, b, y, stroke: red)
    line(u, c, v, stroke: blu)
    line(u, d, v, stroke: blu)
    line(x, v, y, u, close: true, stroke: 0.7pt)
    line(x, y, stroke: red)
    line(u, v, stroke: blu)
    for p in (x, y, u, v, a, b, c, d) { dot(p) }
    lab(x, (-0.22, 0.0), $x$)
    lab(y, (0.22, 0.05), $y$)
    lab(v, (-0.12, 0.24), $v$)
    lab(u, (0.2, -0.18), $u$)
    lab(a, (0, 0.24), $a$)
    lab(c, (0, 0.24), $c$)
    lab(b, (0, -0.24), $b$)
    lab(d, (0, -0.24), $d$)
    content((4.35, 0.12), text(size: 9pt, $R$))
    line((4.17, 0.17), (3.62, 0.33), stroke: 0.4pt)
    content((4.35, 1.95), text(size: 9pt, $G$))
    content((4.35, -1.7), text(size: 9pt, $G'$))
    content((2.15, -3.0), text(size: 8pt)[(a)])
    let ox = 8.6
    let P(t, r: 1.75) = (ox + r * calc.cos(t * 1deg), 0.1 + 0.42 * r * calc.sin(t * 1deg))
    let h = (P(10), P(65), P(118), P(185), P(242), P(300))
    let A = (ox, 2.35)
    let B = (ox, -2.15)
    let dash = (paint: luma(120), thickness: 0.5pt, dash: "dashed")
    for p in (h.at(1), h.at(2)) { line(A, p, stroke: dash) }
    line(..h, close: true, fill: luma(232), stroke: none)
    line(h.at(0), h.at(1), h.at(2), h.at(3), stroke: 0.6pt)
    line(h.at(3), h.at(4), h.at(5), h.at(0), stroke: 0.6pt)
    for p in (h.at(0), h.at(3), h.at(4), h.at(5)) { line(A, p, stroke: 0.6pt) }
    for p in (h.at(0), h.at(3), h.at(4), h.at(5)) { line(B, p, stroke: 0.6pt) }
    for p in (h.at(1), h.at(2)) { line(B, p, stroke: dash) }
    line(h.at(3), h.at(0), stroke: red)
    line(h.at(4), h.at(1), stroke: blu)
    for p in h { dot(p) }
    dot(A)
    dot(B)
    lab(A, (0, 0.24), $a$)
    lab(B, (0, -0.24), $b$)
    lab(h.at(3), (-0.22, 0), $x$)
    lab(h.at(0), (0.22, 0), $y$)
    lab(h.at(4), (-0.14, -0.2), $u$)
    lab(h.at(1), (0.14, 0.22), $v$)
    content((ox, -3.0), text(size: 8pt)[(b)])
  }),
  caption: [(a) Two crossing sections ${x, y, a, b}$ (red) and ${u, v, c, d}$ (blue) near the $2$-face $R$ (grey), drawn in the boundary of $P$: the facet $G$ is above $R$
    and the facet $G'$ below. Of each section only the two triangles are drawn that contain a diagonal of $R$; they lie in $G$ and in $G'$ and are not $2$-faces. The points $a$, $c$ may
    coincide, and so may $b$, $d$. (b) The case $a = c$, $b = d$, here with a hexagon in $R$ instead of a quadrilateral: the hexagon lies in the $2$-face $R$, and every diagonal of it forms a section with $a$ and $b$ if
    the triangles over its ends and $a b$ are $2$-faces. The edge $a b$ is not drawn.],
)
