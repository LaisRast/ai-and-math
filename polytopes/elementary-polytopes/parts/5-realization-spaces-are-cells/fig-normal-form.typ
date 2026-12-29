#import "notation.typ": *
#let fig-normal-form() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let mix(p, q, t) = (p.at(0) * (1 - t) + q.at(0) * t, p.at(1) * (1 - t) + q.at(1) * t)
    let dash = (paint: luma(110), thickness: 0.5pt, dash: "dashed")
    let thin = (paint: luma(130), thickness: 0.45pt, dash: "dotted")
    let lab(p, d, t) = content((p.at(0) + d.at(0), p.at(1) + d.at(1)), text(size: 8pt, t))
    let a1 = (0.9, 2.7)
    let a2 = (0, 0.35)
    let a3 = (1.5, -0.8)
    let z = (6.0, 0.35)
    let b1 = mix(a1, z, 0.5)
    let b2 = mix(a2, z, 0.38)
    let b3 = mix(a3, z, 0.44)
    line(a1, b2, b3, close: true, fill: lightblue, stroke: none)
    line(b1, z, stroke: thin)
    line(b2, z, stroke: thin)
    line(b3, z, stroke: thin)
    line(a2, b2, stroke: dash)
    line(b1, b2, b3, stroke: dash)
    line(a1, b2, stroke: dash)
    line(a1, b3, stroke: (paint: black, thickness: 0.7pt, dash: "dotted"))
    line(a1, a2, a3, close: true, stroke: 0.6pt)
    line(a1, b1, b3, a3, stroke: 0.6pt)
    for p in (a2, a3) { circle(p, radius: 0.05, fill: black, stroke: none) }
    for p in (a1, b2, b3) { circle(p, radius: 0.06, fill: acc, stroke: none) }
    circle(b1, radius: 0.06, fill: black, stroke: none)
    circle(z, radius: 0.055, fill: white, stroke: 0.6pt)
    lab(a1, (0, 0.24), $a_1 = n_1$)
    lab(a2, (-0.24, 0), $a_2$)
    lab(a3, (-0.05, -0.24), $a_3$)
    lab(b1, (0.42, 0.2), $b_1 = vb(z)_2$)
    lab(b2, (-0.12, -0.24), $b_2$)
    lab(b3, (0.2, -0.24), $b_3$)
    lab(z, (0.3, 0), $vb(z)_1$)
    content((2.9, -1.55), text(size: 8pt)[(a) the prism, $M = {2, 3}$])
    let o = 8.4
    let n1 = (o + 0.7, 2.6)
    let n2 = (o + 0.0, 0.2)
    let n3 = (o + 1.5, -0.75)
    let y = (o + 4.6, 0.5)
    line(n1, n2, n3, close: true, fill: lightblue, stroke: none)
    line(n2, y, stroke: dash)
    line(n1, n2, n3, close: true, stroke: 0.6pt)
    line(n1, y, n3, stroke: 0.6pt)
    let bary(..c) = {
      let c = c.pos()
      let s = c.sum()
      let q = (y, n1, n2, n3)
      (range(4).map(i => c.at(i) * q.at(i).at(0)).sum() / s, range(4).map(i => c.at(i) * q.at(i).at(1)).sum() / s)
    }
    for p in (n1, n2, n3) { circle(p, radius: 0.06, fill: acc, stroke: none) }
    circle(y, radius: 0.07, fill: black, stroke: none)
    let e = bary(1, 0.85, 0, 0)
    let f = bary(1, 0.45, 0, 0.55)
    let g = bary(1, 0.75, 1.5, 0.5)
    for p in (e, f, g) { circle(p, radius: 0.06, fill: black, stroke: none) }
    lab(n1, (0, 0.24), $n_1$)
    lab(n2, (-0.24, 0), $n_2$)
    lab(n3, (0, -0.24), $n_3$)
    lab(y, (0.05, 0.48), $m = 3$)
    lab(y, (0.05, 0.24), $vb(z)_1$)
    lab(e, (0.42, 0.2), $m = 2$)
    lab(f, (0.45, -0.06), $m = 1$)
    lab(g, (0.3, 0.22), $m = 0$)
    content((o + 2.2, -1.55), text(size: 8pt)[(b) the positions of the pole $vb(z)_2$])
  }),
  caption: [The normal form of a gluing for $d = 3$, drawn in an affine chart. (a) The section $Sigma = {a_1, b_2, b_3}$ (red) cuts the prism into the pyramid $Q_1$ with the apex $a_1$ over the square $a_2 a_3 b_3 b_2$ and the
    tetrahedron $Q_2$ with the fourth vertex $b_1$. The planes of the three faces of $Q_1$ adjacent to $conv Sigma$ (blue) meet in the pole $vb(z)_1$; the pole of the tetrahedron $Q_2$ is its vertex $b_1$. Two edges of
    $conv Sigma$ are not edges of the prism; so $c_2 = c_3 = 0$, and $b_1$ lies on the open segment between $vb(z)_1$ and $n_1$. (b) For a fixed piece $Q_1$ the pole $vb(z)_2$ of the other piece lies in the open face of the
    simplex $conv(Sigma union {vb(z)_1})$ that is spanned by $vb(z)_1$ and the $n_i$ with $i in.not M$. The labels show one possible position for each $m = abs(M)$. For $m = 3$ the two poles coincide.],
)
