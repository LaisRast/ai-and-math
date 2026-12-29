// the notation of this part
#import "../../preamble.typ": *
// Vectors and points (in R^d and R^(d+1)) are bold upright, as in [RSZ20]: vb(w)_i, vb(x).
// A vertex as a combinatorial object is italic (v, a, x); its position is bold (vb(v), vb(a), vb(x)).
#let vb(x) = math.upright(math.bold(x))
// Combinatorial types are calligraphic (cal(P)), realizations roman (P).
#let RR = $cal(R)$
#let Rpr = $cal(R)_"pr"$
#let NG = $"NG"$
#let rk = math.op("rank")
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
#let Sv = $frak(S)$                 // the framework of a triangulated star
#let Tr = $cal(T)$                  // a triangulation
#let Mot = math.op("Mot")           // first-order motions
#let dfc = math.op("def")           // the defect of a pair (Q, T)
#let tc = math.op("tc")             // tangent cone
#let corr = math.op("corr")         // correction term of a cut
#let Fl = math.op("Fl")             // flattened 2-faces of a slice
#let Gen = $frak(G)$                // the class generated from the simplex by gluings and polarity
#let Irr = $frak(I)$                // pyramids over section-irreducible 3-polytopes
#let UU = $cal(U)$                  // 3-polytopes all of whose boundary triangulations are stacked
#let Lk = math.op("Lk")
#let hyp = $Delta(5, 2)$
#let Ed = $frak(E)$                 // edges of cells: Ed_Z, Ed_u, Ed_U, Ed_(u v)
#let Nh = $hat(N)$                  // vertices close to a vertex
#let Dh = $hat(D)$                  // their number
#let Lh = $hat(L)$                  // the coarse link of a vertex
#let dh = $hat(d)$                  // the number of its vertices
#let XX = $cal(X)$                  // the coarse complex on the boundary
#let stmt(body) = box(width: 86%, align(center, body))   // a sentence as a numbered display
#let supp = math.op("supp")         // the pieces that contain relative interior points of a facet
#let Med = math.op("Med")           // the medial graph of a 3-polytope
#let End = math.op("End")           // the multiset of end pieces
#let FF = $cal(S)$                  // a family of pairwise non-crossing sections
#let Ve = $cal(V)$                  // vertices and marked points of the base of a pushed pyramid
