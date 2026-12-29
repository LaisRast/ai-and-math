#import "/common/layout.typ": *
#import "@preview/cetz:0.4.0"

// Vectors and points are bold upright: vb(w)_i, vb(x).
#let vb(x) = math.upright(math.bold(x))
// Combinatorial types are calligraphic (cal(P)), realizations roman (P).
#let R0 = $cal(R)_vb(0)$
#let NG = $"NG"$
#let corank = math.op("corank")
#let rk = math.op("rank")
#let conv = math.op("conv")
#let diag = math.op("diag")
#let OO = $cal(O)$
#let cov = $lt.dot$

// Drawing
#let accent = rgb("#c0392b")
#let vtx(p, name: none, anchor: "south", fill: black, r: 0.06) = {
  let an = anchor
  import cetz.draw: circle, content
  circle(p, radius: r, fill: fill, stroke: 0.6pt)
  if name != none { content(p, text(size: 8pt, name), anchor: an, padding: 0.12) }
}
