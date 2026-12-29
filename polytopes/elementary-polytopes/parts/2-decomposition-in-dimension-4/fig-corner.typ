#import "notation.typ": *
#let fig-corner() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let red = (paint: acc, thickness: 1pt)
    let blu = (paint: rgb("#2c5aa0"), thickness: 1pt)
    let lab(p, t) = content(p, text(size: 8pt, t))
    let dot(p) = circle(p, radius: 0.055, fill: black, stroke: none)
    let bez(a, c1, c2, b) = t => {
      let s = 1 - t
      let f(i) = s * s * s * a.at(i) + 3 * s * s * t * c1.at(i) + 3 * s * t * t * c2.at(i) + t * t * t * b.at(i)
      (f(0), f(1))
    }
    let N = 48
    let pts(g, t0, t1) = range(0, N + 1).map(i => g(t0 + (t1 - t0) * i / N))
    let x = (0, 0)
    let y = (4.6, 0)
    let al = bez(x, (-2.6, 2.6), (2.6, 3.0), y)
    let be = bez(x, (-2.6, -2.6), (2.6, -3.0), y)
    let tz = 0.6
    let z = be(tz)
    let ap = bez(x, (0.75, -0.75), (z.at(0) - 0.25, z.at(1) + 0.9), z)
    let zu = al(tz)
    let bp = bez(x, (0.75, 0.75), (zu.at(0) - 0.25, zu.at(1) - 0.9), zu)
    line(..pts(al, 0, 1), ..pts(be, 0, 1).rev(), close: true, fill: luma(242), stroke: none)
    line(..pts(ap, 0, 1), ..pts(be, 0, tz).rev(), close: true, fill: lightblue, stroke: none)
    line(..pts(al, 0, 1), (5.05, -0.5), stroke: red)
    line(..pts(be, 0, 1), (5.05, 0.5), stroke: blu)
    line(..pts(ap, 0, 1), (z.at(0) + 0.12, z.at(1) - 0.45), stroke: (paint: acc, thickness: 1pt, dash: "dashed"))
    line(..pts(bp, 0, 0.62), stroke: (paint: rgb("#2c5aa0"), thickness: 1pt, dash: "dashed"))
    for p in (x, y, z) { dot(p) }
    lab((-0.25, 0), $x$)
    lab((4.88, 0), $y$)
    lab((z.at(0) + 0.24, z.at(1) - 0.2), $z$)
    lab((0.6, 2.35), $alpha$)
    lab((-0.55, -1.98), $beta$)
    lab((1.18, -0.82), $alpha'$)
    lab((1.18, 0.82), $beta'$)
    lab((0.08, 0.45), [1])
    lab((0.5, 0), [2])
    lab((0.08, -0.45), [3])
    lab((3.1, 0.35), $frak(L)$)
  }),
  caption: [Step (b) of the proof of @p2-lem-rooted: a disc $frak(L)$ (grey and blue) with the sides $alpha$, $beta$ that contains three of the four sectors at the corner $x$, those with the numbers $1$, $2$, $3$. The straight continuations $alpha'$ of $alpha$ and $beta'$ of $beta$ enter $frak(L)$.
    In the case shown $alpha'$ meets $beta$ at $z$; then $alpha'$ and the part of $beta$ from $x$ to $z$ bound the smaller lens (blue), with the corners $x$ and $z$.],
)
