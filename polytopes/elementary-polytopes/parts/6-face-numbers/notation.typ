// the notation of this part
#import "../../preamble.typ": *
// Vectors and points (in R^d and R^(d+1)) are bold upright, as in [RSZ20]: vb(w)_i, vb(x).
// A vertex as a combinatorial object is italic (v, a, x); its position is bold (vb(v), vb(a), vb(x)).
#let vb(x) = math.upright(math.bold(x))
// Combinatorial types are calligraphic (cal(P)), realizations roman (P).
#let rk = math.op("rank")
#let spn = math.op("span")
#let conv = math.op("conv")
#let pyr = math.op("pyr")
#let aff = math.op("aff")
#let vert = math.op("vert")

#let acc = rgb("#c0392b")
#let lightblue = rgb("#cfdcf0")

#let cl = math.op("cl")             // smallest face containing a set
#let hyp = $Delta(5, 2)$            // hypersimplex, d = 4
#let hs(m) = $Delta(#m, 2)$         // hypersimplex of dimension m - 1
#let cost = math.op("cost")
#let LL = $cal(L)$                  // the lattice of the points (x, y, z)
#let HH = $cal(H)$                  // the points that occur, up to four exceptions
#let ZZ = $bb(Z)$
