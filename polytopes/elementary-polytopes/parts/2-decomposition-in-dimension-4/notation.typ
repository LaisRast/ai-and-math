// the notation of this part
#import "../../preamble.typ": *
// Vectors and points (in R^d and R^(d+1)) are bold upright, as in [RSZ20]: vb(w)_i, vb(x).
// A vertex as a combinatorial object is italic (v, a, x); its position is bold (vb(v), vb(a), vb(x)).
#let vb(x) = math.upright(math.bold(x))
// Combinatorial types are calligraphic (cal(P)), realizations roman (P).
#let RR = $cal(R)$
#let Rpr = $cal(R)_"pr"$
#let NG = $"NG"$
#let spn = math.op("span")
#let conv = math.op("conv")
#let pyr = math.op("pyr")
#let aff = math.op("aff")
#let relint = math.op("relint")
#let vert = math.op("vert")

#let acc = rgb("#c0392b")
#let lightblue = rgb("#cfdcf0")

#let lev = $lambda$                 // the level f_0 + f_3 - 10
#let Rel = math.op("Rel")           // the graph of related pairs
#let Fw = $frak(F)$                 // a framework of Kalai
#let Kv = $frak(K)$                 // the cone framework of a vertex
#let Tr = $cal(T)$                  // a triangulation
#let Mot = math.op("Mot")           // first-order motions
#let dfc = math.op("def")           // the defect of a pair (Q, T)
#let tc = math.op("tc")             // tangent cone
#let Gen = $frak(G)$                // the class generated from the simplex by gluings and polarity
#let Irr = $frak(I)$                // pyramids over section-irreducible 3-polytopes
#let Lk = math.op("Lk")
#let hyp = $Delta(5, 2)$
#let Ph = $hat(P)$                  // a bending of P
#let cl = math.op("cl")             // cl_P(x, y): the smallest face that contains x and y
#let Ed = $frak(E)$                 // Ed_(u v): the bars in the facets that contain the edge u v
#let stmt(body) = box(width: 86%, align(center, body))   // a sentence as a numbered display
#let supp = math.op("supp")         // the pieces that contain relative interior points of a facet
#let Med = math.op("Med")           // the medial graph of a 3-polytope
#let FF = $cal(S)$                  // a family of pairwise non-crossing sections
