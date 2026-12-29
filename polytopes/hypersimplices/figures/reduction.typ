// The induction scheme (6,3) => (n,3) => (n,n-3) => (n,k).
#import "../preamble.typ": *

#let reduction = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let (dx, dy) = (1.2, 0.72)
  let P(n, k) = ((n - 6) * dx, (k - 3) * dy)
  let N = 11
  let blue = blue.darken(20%)
  // axes
  line((-0.5, -0.45), ((N - 6) * dx + 0.9, -0.45), mark: (end: ">", fill: black), stroke: 0.5pt)
  line((-0.5, -0.45), (-0.5, (N - 6) * dy + 0.5), mark: (end: ">", fill: black), stroke: 0.5pt)
  content(((N - 6) * dx + 0.9, -0.45), $n$, anchor: "west", padding: 0.08)
  content((-0.5, (N - 6) * dy + 0.5), $k$, anchor: "south", padding: 0.08)
  for n in range(6, N + 1) {
    content((P(n, 3).at(0), -0.45), text(size: 7.5pt)[$#n$], anchor: "north", padding: 0.08)
  }
  for k in range(3, N - 2) {
    content((-0.5, P(6, k).at(1)), text(size: 7.5pt)[$#k$], anchor: "east", padding: 0.08)
  }
  // the line k = n/2 of the symmetry k <-> n - k
  line(P(6, 3), P(N + 0.6, (N + 0.6) / 2), stroke: (paint: gray, dash: "dotted", thickness: 0.6pt))
  // restriction T(n-1, k) => T(n, k): rows, starting at (k + 3, k)
  for k in range(3, N - 2) {
    for n in range(k + 4, N + 1) {
      line(P(n - 1, k), P(n, k), stroke: 0.7pt + blue, mark: (end: ">", fill: blue, scale: 0.6),
        shorten: (0.1, 0.1))
    }
    if k + 3 < N { line(P(N, k), (P(N, k).at(0) + 0.55, P(N, k).at(1)), stroke: (paint: blue, dash: "dotted", thickness: 0.7pt)) }
  }
  // inversion T(n, 3) <=> T(n, n - 3)
  for n in range(7, N + 1) {
    let (a, b) = (P(n, 3), P(n, n - 3))
    let bend = 0.3
    bezier(a, b, ((a.at(0) - bend - 0.25, a.at(1) + 0.15 * (b.at(1) - a.at(1)))),
      ((a.at(0) - bend - 0.25, a.at(1) + 0.85 * (b.at(1) - a.at(1)))),
      stroke: (paint: luma(90), dash: "dashed", thickness: 0.6pt),
      mark: (end: ">", fill: luma(90), scale: 0.6), shorten: (0.1, 0.1))
  }
  for n in range(6, N + 1) {
    for k in range(3, n - 2) {
      vtx(P(n, k), fill: if (n, k) == (6, 3) { red } else { white }, r: 0.065)
    }
  }
})
