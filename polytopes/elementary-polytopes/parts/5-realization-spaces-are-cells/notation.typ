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
#let BB = $cal(B)$                  // BB_d: the building blocks of dimension d
#let hyp(m) = $Delta(#m, 2)$        // hypersimplex
#let RR = $cal(R)$                  // realization space
#let R0 = $cal(R)_vb(0)$            // centered realization space
#let Rpr = $cal(R)_"pr"$            // realization space modulo projective transformations
#let XX = $cal(X)$                  // the set of the cones over a type
#let SM = $Psi$                     // the set of the slack matrices of a type
#let Sl = math.op("Sl")             // slack matrices with entries 1 at the edges of a spanning forest
#let Tor = $S$                      // the group of positive factors
#let Aff = math.op("Aff")
#let GL = math.op("GL")
#let Aut = math.op("Aut")
#let Sym = math.op("Sym")
#let pos = $bb(R)_(> 0)$
#let NI = $frak(N)$                 // graph of the non-incident pairs
#let FF = $cal(S)$                  // a family of pairwise non-crossing sections
#let Orb = $cal(O)$                 // an orbit of sections
#let DD = $cal(D)$                  // DD_n: glued from n + 1 simple pieces
