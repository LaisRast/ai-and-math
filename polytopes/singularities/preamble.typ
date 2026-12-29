#import "/common/layout.typ": *
#import "@preview/cetz:0.4.0"

// ---------- notation ----------
// Vectors and points (in R^d and R^(d+1)) are bold upright: vb(w)_i, vb(x).
// Combinatorial types are calligraphic (cal(P)), realizations roman (P), points of R0 are x.
#let vb(x) = math.upright(math.bold(x))
#let RR = $cal(R)$
#let R0 = $cal(R)_vb(0)$
#let Rpr = $cal(R)_"pr"$
#let NG = $"NG"$
#let triv = $frak(t)$
#let corank = math.op("corank")
#let rk = math.op("rank")
#let spn = math.op("span")
#let conv = math.op("conv")
#let relint = math.op("relint")
#let bipyr = math.op("bipyr")
#let pyr = math.op("pyr")
#let Aff = math.op("Aff")
#let Spec = math.op("Spec")

// ---------- drawing helpers ----------
#let acc = rgb("#c0392b")
#let vtx(p, name: none, anchor: "south", fill: black, r: 0.06, pad: 0.12) = {
  let an = anchor
  import cetz.draw: circle, content
  circle(p, radius: r, fill: fill, stroke: 0.6pt)
  if name != none { content(p, text(size: 8pt, name), anchor: an, padding: pad) }
}
