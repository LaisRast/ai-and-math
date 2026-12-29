// the notation of this part
#import "../../preamble.typ": *
// Vectors and points (in R^d and R^(d+1)) are bold upright, as in [RSZ20]: vb(w)_i, vb(x).
#let vb(x) = math.upright(math.bold(x))
// Combinatorial types are calligraphic (cal(P)), realizations roman (P), points of R0 are x.
#let R0 = $cal(R)_vb(0)$
#let RR = $cal(R)$
#let NG = $"NG"$
#let corank = math.op("corank")
#let rk = math.op("rank")
#let spn = math.op("span")
#let conv = math.op("conv")
#let bipyr = math.op("bipyr")
#let pyr = math.op("pyr")

#let Rpr = $cal(R)_"pr"$
#let XX = $cal(X)$
#let Hom = math.op("Hom")
#let triv = $frak(t)$
#let relint = math.op("relint")
#let acc = rgb("#c0392b")
