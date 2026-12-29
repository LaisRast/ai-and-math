#import "/common/layout.typ": *
#import "@preview/cetz:0.4.0"

// Vectors and points are bold upright, combinatorial types calligraphic, realizations roman.
#let vb(x) = math.upright(math.bold(x))
#let R0 = $cal(R)_vb(0)$
#let RR = $cal(R)$
#let NG = $"NG"$
#let corank = math.op("corank")
#let rk = math.op("rank")
#let conv = math.op("conv")
#let triv = $frak(t)$
#let Ell = math.op("Ell")
#let coker = math.op("coker")
#let res = math.op("res")
#let diag = math.op("diag")
#let dd = $upright(d)$
#let Qt = $tilde(cal(Q))$
#let TT(n, k) = $cal(T)(#n, #k)$

// Additions to the common layout: short inline formulas are not broken across lines,
// and a few more words keep their hyphen on the same line ("$2$-cochain", "$k$-minor").
#let formula-rules(body) = {
  show math.equation.where(block: false): it => context {
    if measure(it).width < 4.5cm { box(it) } else { it }
  }
  show regex("-(cochains?|minors?|vectors?|function|th)\\b"): it => "\u{2011}" + it.text.slice(1)
  body
}

// a point in a drawing, with an optional name
#let vtx(p, name: none, anchor: "south", fill: black, r: 0.06) = {
  let an = anchor
  import cetz.draw: circle, content
  circle(p, radius: r, fill: fill, stroke: 0.6pt)
  if name != none { content(p, text(size: 8pt, name), anchor: an, padding: 0.12) }
}
