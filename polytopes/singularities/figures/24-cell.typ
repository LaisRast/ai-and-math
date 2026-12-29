#import "../preamble.typ": *

#let fig-cone = cetz.canvas(length: 1.25cm, {
    import cetz.draw: *
    // oblique projection of R^3; the cone x^2 + y^2 = z^2 between z = -1 and z = 1
    let pr(p) = (p.at(0) + 0.4 * p.at(1), p.at(2) + 0.25 * p.at(1))
    let gen(t, z) = pr((z * calc.cos(t), z * calc.sin(t), z))
    let circ(z, t0, t1) = range(61).map(k => {
      let t = t0 + (t1 - t0) * k / 60
      pr((calc.cos(t), calc.sin(t), z))
    })
    // silhouette generators: 0.4 cos t - sin t = 0.25
    let phi = calc.atan2(0.4, 1.0)
    let dl = calc.acos(0.25 / calc.sqrt(1.16))
    let ta = dl - phi
    let tb = -dl - phi
    let t0 = 75deg
    let d = (calc.cos(t0), calc.sin(t0))
    let pl(a, z) = pr((a * d.at(0), a * d.at(1), z))
    // the plane of the reflection
    line(pl(-1.45, -1.3), pl(1.45, -1.3), pl(1.45, 1.3), pl(-1.45, 1.3), close: true,
      fill: gray.lighten(80%), stroke: (paint: gray, thickness: 0.5pt))
    // the cone
    line(..circ(-1, tb, ta), stroke: (dash: "dashed", thickness: 0.6pt))
    line(..circ(-1, ta, tb + 360deg), stroke: 0.8pt)
    line(..circ(1, 0deg, 360deg), stroke: 0.8pt)
    line(gen(ta, 1), gen(ta, -1), stroke: 0.8pt)
    line(gen(tb, 1), gen(tb, -1), stroke: 0.8pt)
    // the two lines of fixed points
    line(gen(t0, 1.25), gen(t0, -1.25), stroke: 1.1pt + acc)
    line(gen(t0 + 180deg, 1.25), gen(t0 + 180deg, -1.25), stroke: 1.1pt + acc)
    for z in (1, -1) {
      for t in (t0, t0 + 180deg) { circle(gen(t, z), radius: 0.055, fill: acc, stroke: none) }
    }
    vtx((0, 0), name: $vb(x)_0$, anchor: "west")
    content(pl(1.45, 1.3), text(size: 8pt, fill: gray.darken(40%))[plane of the reflection], anchor: "south-west", padding: 0.06)
    content(gen(ta, 0.62), text(size: 8pt)[$C$], anchor: "west", padding: 0.12)
    content((3.1, 1.0), anchor: "north-west", box(width: 6.3cm, text(size: 8.5pt)[
      #set par(justify: false)
      drawn: the cone $x^2 + y^2 = z^2$ in $bb(R)^3$ \
      meant: $C subset bb(R)^28$, of dimension $24$, cut out by four quadrics, one of
      signature $(14, 14)$ \
      red: the fixed points of a reflection; in the $24$-cell, the directions of the two
      curves of @lem-c24-sym
    ]))
  })
