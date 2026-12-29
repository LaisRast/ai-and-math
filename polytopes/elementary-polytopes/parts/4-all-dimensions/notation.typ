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

#let Fw = $frak(F)$                 // a framework of Kalai
#let Tr = $cal(T)$                  // a triangulation of the 2-faces, or of the boundary
#let cl = math.op("cl")             // smallest face containing a set
#let BB = $cal(B)$                  // BB_d: the building blocks of dimension d
#let hyp(m) = $Delta(#m, 2)$        // hypersimplex
#let Vel = $cal(V)$                 // spaces of velocity fields
#let bars = math.op("b")            // number of bars
#let Ph = $hat(P)$                  // the bent polytope
#let clh = $hat(cl)$                // closure in the bent polytope
#let Qb = $overline(Q)$             // the final piece of P/e that contains F/e
#let Gr = $cal(G)$                  // graph of the bars of a triangulation of the 2-faces
#let DD = $cal(D)$                  // a decomposition: a maximal set of pairwise non-crossing sections
#let Fh = $hat(F)$                  // the facet F^1 u F^2 in the proof of the theorem on facets
#let We = $cal(W)$                  // the self-dual family
