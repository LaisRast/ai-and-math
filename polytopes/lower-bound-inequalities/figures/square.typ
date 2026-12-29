#import "../preamble.typ": *

// Figure: the cone over a square, in the affine slice z = 1. Left: the generator q; right: a plane T, seen as a line.
#let fig-square() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let sq(ox) = {
      line((ox - 1.3, -1.3), (ox + 1.3, -1.3), (ox + 1.3, 1.3), (ox - 1.3, 1.3), close: true, fill: lightblue, stroke: 0.7pt)
    }
    // left
    sq(0)
    for (p, v, a) in (((1.3, 1.3), $1$, "south-west"), ((-1.3, 1.3), $-1$, "south-east"), ((-1.3, -1.3), $1$, "north-east"), ((1.3, -1.3), $-1$, "north-west")) {
      circle(p, radius: 0.055, fill: black, stroke: none)
      content(p, text(size: 9pt, v), anchor: a, padding: 0.1)
    }
    content((0, 1.3), text(size: 9pt, $q = x$), anchor: "south", padding: 0.12)
    content((0, -1.3), text(size: 9pt, $q = -x$), anchor: "north", padding: 0.12)
    content((1.3, 0), text(size: 9pt, $q = y$), anchor: "west", padding: 0.12)
    content((-1.3, 0), text(size: 9pt, $q = -y$), anchor: "east", padding: 0.12)
    // right
    let ox = 6.6
    sq(ox)
    // side lines, prolonged
    let thin = (paint: luma(120), thickness: 0.4pt, dash: "dashed")
    line((ox - 2.9, 1.3), (ox + 2.9, 1.3), stroke: thin)
    line((ox - 2.9, -1.3), (ox + 2.9, -1.3), stroke: thin)
    line((ox - 1.3, -1.9), (ox - 1.3, 1.9), stroke: thin)
    line((ox + 1.3, -1.9), (ox + 1.3, 1.9), stroke: thin)
    // the line T: y = 0.62 x + 0.1
    let t(x) = (ox + x, 0.62 * x + 0.1)
    line(t(-2.8), t(2.8), stroke: 1pt + acc)
    for x in (-1.3, 1.3, (1.3 - 0.1) / 0.62, (-1.3 - 0.1) / 0.62) {
      circle(t(x), radius: 0.065, fill: acc, stroke: none)
    }
    content(t(2.8), text(size: 9pt, fill: acc, $T$), anchor: "west", padding: 0.1)
  }),
  caption: [The cone over a square, seen in the plane $z = 1$. Left: the values of the generator $q$ on the four rays, and $q$ on the four facets. Right: a generic plane $T$ appears as a line; it meets the spans of the four facets in four lines, here four points.],
)
