#import "notation.typ": *

= Realization spaces modulo projective transformations <p1-sec-elem-rs>

By @p1-thm-elem the realization space $R0(cal(P))$ of an elementary polytope is a smooth
manifold of dimension $NG(cal(P))$. We now divide by the projective group: we describe
$Rpr(cal(P))$ as the quotient of a set $XX(cal(P))$ of cones by a Lie group (@p1-lem-quot), and
show that $XX(cal(P))$ is a manifold on which the group acts freely and properly if
$cal(P)$ is not a join and has no obstructed realization (@p1-thm-proj). Recall from @p1-sec-faces that a polytope is a join if its
vertices can be divided into two non-empty sets whose homogeneous vectors span
complementary subspaces, and that for $d <= 4$ the joins are the pyramids.

Let $cal(P)$ be the combinatorial type of a $d$-polytope, and let $XX(cal(P))$ be the set of
cones over $cal(P)$ (@p1-sec-elem-stressmap): the pairs $(vb(V), H)$ of families of vectors
$vb(V)_i in bb(R)^(d+1)$ and linear forms $H_j$ on $bb(R)^(d+1)$ such that $H_j (vb(V)_i) = 0$ if
$i in F_j$ and $H_j (vb(V)_i) > 0$ otherwise. By @p1-lem-elem-cone every such pair is obtained from
the point of a realization by a linear change of coordinates and positive factors. The
_slack matrix_ of a realization with $vb(0)$ in its interior, with vertices $vb(w)_i$ and facet
vectors $vb(b)_j$, is the
non-negative matrix $(1 - vb(w)_i dot vb(b)_j)$ with a row for every vertex and a column for every
facet; it vanishes exactly on the incidences (it is the matrix $M$ in the proof of
@p1-prop-rzero-pre). The matrices $(H_j (vb(V)_i))$ of the cones over $cal(P)$ are obtained from
the slack matrices by multiplying rows and columns by positive numbers; they are the
_generalized slack matrices_ of $cal(P)$ of [GMTW19, Def. 2.4]; see also [GGKPRT13, Thm 24].
The group

$ Gamma = "GL"_(d+1)(bb(R)) times bb(R)_(> 0)^(f_0) times bb(R)_(> 0)^(f_(d-1)) quad "acts by" quad
  (g, lambda, kappa) dot (vb(V), H) = ((lambda_i g vb(V)_i)_i, (kappa_j H_j compose g^(-1))_j), $

and the subgroup $Gamma_0 = {(eta, eta^(-1), eta) : eta > 0}$ acts trivially.

#lemma[
  The map $RR(cal(P)) -> XX(cal(P))$, $vb(w) |-> ((vb(w)_i, 1)_i, (H_j)_j)$, where $H_j$ is the
  form of norm $1$ that vanishes on the vectors of $F_j$ and is positive on the other vertices,
  induces a homeomorphism from the projective realization space $Rpr(cal(P))$ of @p1-sec-rs to
  $XX(cal(P)) \/ Gamma$.
] <p1-lem-quot>

#proof[
  Two realizations of
  $cal(P)$ differ by an admissible projective transformation that respects the labels iff the
  corresponding points of $XX(cal(P))$ lie in the same orbit; cf. [GMTW19, Lemma 2.3]. Indeed, "only if" is @p1-eq-proj-pre, which holds for non-centered realizations as well. For "if" let
  $(vb(w)'_i, 1) = lambda_i g (vb(w)_i, 1)$ with $lambda_i > 0$. Then the last coordinate of $g(vb(w)_i, 1)$ is $1 \/ lambda_i > 0$ for every vertex, hence it is positive on the whole polytope; so $g$ is admissible, and it maps $vb(w)_i$ to $vb(w)'_i$.
  By @p1-lem-elem-cone every orbit contains the image of a realization. So the map induces
  a bijection $Rpr(cal(P)) -> XX(cal(P)) \/ Gamma$. The map
  $RR(cal(P)) -> XX(cal(P))$ is continuous, and a point of $XX(cal(P))$ near its image is moved into the
  image by an element $(1, lambda, kappa)$ of $Gamma$ that depends continuously on the point. The
  bijection is continuous, because it is induced by the
continuous map $RR(cal(P)) -> XX(cal(P)) -> XX(cal(P)) \/ Gamma$. Its inverse is continuous,
because near every point it is induced by the continuous map that moves a point of
$XX(cal(P))$ into the image, reads off $vb(w)$ and projects to $Rpr(cal(P))$; this is compatible
with the quotient topology since $Gamma$ acts by homeomorphisms.
]

#theorem[
  Let $cal(P)$ be the type of a $d$-polytope that is not a join, and suppose that every
  realization of $cal(P)$ is unobstructed. Then
  $XX(cal(P))$ is a smooth manifold, $Gamma \/ Gamma_0$ acts on it freely and properly, and
  $Rpr(cal(P))$ is a smooth Hausdorff manifold of dimension $NG(cal(P)) - d(d+2)$.
] <p1-thm-proj>

#proof[
  _Manifold._ $XX(cal(P))$ is an open subset of the set of solutions of the $f_(0,d-1)$
  equations $H_j (vb(V)_i) = 0$, $i in F_j$. The derivative of the left hand sides in the
  direction $(dot(vb(V)), dot(H))$ is $dot(H)_j (vb(V)_i) + H_j (dot(vb(V))_i)$. A combination with
  coefficients $omega_(i j)$ of these linear forms vanishes iff $omega$ satisfies
  @p1-eq-hom-pre, that is, iff $omega in Omega(K)$ for the cone $K = (vb(V), H)$. By
  @p1-lem-elem-cone, $Omega(K) = 0$. So the equations are independent, and $XX(cal(P))$ is a manifold of dimension
  $(d+1)(f_0 + f_(d-1)) - f_(0,d-1)$.

  _Free._ Let $(g, lambda, kappa)$ fix $(vb(V), H)$. Then every $vb(V)_i$ is an eigenvector of $g$
  with eigenvalue $lambda_i^(-1) > 0$. The $vb(V)_i$ are obtained from the vectors of a
  realization by a linear map and positive factors (@p1-lem-elem-cone), so $g = eta$ is a scalar by @p1-lem-join (1),
  $lambda_i = eta^(-1)$, and then $kappa_j = eta$.

  _Proper._ Let $vb(x)_nu = (vb(V)^nu, H^nu) -> vb(x) = (vb(V), H)$ and
  $gamma_nu vb(x)_nu -> vb(x)' = (vb(V)', H')$ in $XX(cal(P))$, with
  $gamma_nu = (g_nu, lambda^nu, kappa^nu)$. For $i in.not F_j$ the numbers
  $lambda^nu_i kappa^nu_j H^nu_j (vb(V)^nu_i)$ converge to $H'_j (vb(V)'_i) > 0$ and $H^nu_j (vb(V)^nu_i)$
  converges to $H_j (vb(V)_i) > 0$, so $lambda^nu_i kappa^nu_j$ converges to a positive number.
  Multiplying $gamma_nu$ by an element of $Gamma_0$ we may assume $lambda^nu_1 = 1$. Since the graph
  of non-incidences is connected (@p1-lem-join (2)), all $lambda^nu_i$ and $kappa^nu_j$ converge to positive
  numbers $lambda_i, kappa_j$. Then $g_nu vb(V)^nu_i$ converges to $lambda_i^(-1) vb(V)'_i$ for every
  $i$. Choose $d + 1$ indices for which the $vb(V)_i$ form a basis; then $g_nu$ converges to the
  linear map $g$ with $g vb(V)_i = lambda_i^(-1) vb(V)'_i$, which is invertible because the $vb(V)'_i$
  span. So $gamma_nu$ converges in $Gamma$ modulo $Gamma_0$, which is properness.

  _Quotient._ The quotient of a manifold by a free and proper smooth action of a Lie group
  is a smooth Hausdorff manifold whose dimension is the difference of the dimensions
  [Lee13, Thm 21.10]. Here this is
  $(d+1)(f_0 + f_(d-1)) - f_(0,d-1) - ((d+1)^2 + f_0 + f_(d-1) - 1) = NG(cal(P)) - d(d+2)$.
]

#proof(title: [Proof of @p1-cor-intro-proj])[
  By @p1-thm-elem every realization of an elementary type is unobstructed, so @p1-thm-proj applies.
  For $d = 4$ the joins are the pyramids (@p1-sec-faces), and $NG - 24 = f_0 + f_3 - 14$ by
  @p1-eq-elem-ngg2.
]

This agrees with @p1-eq-maxwell: an unobstructed realization of a type that is not a join has
$NG(cal(P)) - d(d+2)$ infinitesimal moduli. For pyramids, which are joins, we pass to the base.

#lemma(name: "pyramids")[
  Let $cal(Q)$ be the type of a $(d-1)$-polytope, $d >= 3$. Restriction to the base is a bijection
  $Rpr(pyr(cal(Q))) -> Rpr(cal(Q))$. In particular $pyr(cal(Q))$ is projectively unique iff $cal(Q)$ is.
] <p1-lem-pyr-rpr>

#proof[
  Let $P, P'$ be realizations of $pyr(cal(Q))$ with bases $Q, Q'$. A projective transformation that maps $P$ to $P'$ with the labels maps the
  base to the base, so the map is defined; it is onto, because every polytope has a pyramid over it. Let the bases be projectively equivalent. So there are a linear
  isomorphism $h$ from the span of the vectors $vb(V)_i$ of $Q$ to the span of the vectors $vb(V)'_i$ of $Q'$ and numbers $lambda_i > 0$ with $vb(V)'_i = lambda_i h vb(V)_i$. Extend $h$ to $g in "GL"_(d+1)(bb(R))$ by
  mapping the vector of the apex of $P$ to that of the apex of $P'$. The last coordinate of $g vb(V)_i$ is positive for all vertices, so $g$ is admissible for $P$ and maps $P$ to $P'$.
]

#corollary[
  An elementary $4$-polytope that is not a pyramid has $f_0 + f_3 >= 14$, equivalently
  $f_(0 3) >= 32$.
] <p1-cor-elem-fourteen>

#proof[
  A non-empty manifold has non-negative dimension. (Directly: $c = 0$ and @p1-eq-maxwell give
  $NG >= 24$.)
]

#example[
  The hypersimplex $Delta(r, 2)$, $r >= 5$, is an elementary $(r-1)$-polytope
  (@p1-sec-g2). It is not a join: in a join every vertex of one part is adjacent to every vertex
  of the other, while the graph of non-adjacent pairs of vertices of $Delta(r, 2)$, the graph
  of disjoint pairs in ${1, ..., r}$, is connected for $r >= 5$. Its $2r$ facets are $r$
  simplices and $r$ copies of $Delta(r-1, 2)$, so $mu = r(r-1) + r binom(r-1, 2)$ and
  $NG = 3 binom(r, 2)$. By @p1-thm-proj, $Rpr(Delta(r, 2))$ is a smooth manifold of dimension
  $3 binom(r, 2) - (r-1)(r+1) = binom(r-1, 2)$. That the realization space itself is a smooth manifold of dimension
  $3 binom(r, 2)$ is [RSZ20, Thm 4.13].
] <p1-ex-hypersimplex>

We now prove @p1-thm-seven; @p1-tab-elem-seven lists the seven polytopes.

*Gale diagrams.* Let $P$ be a $d$-polytope with vertices $vb(w)_1, ..., vb(w)_n$ and
$vb(V)_i = (vb(w)_i, 1)$. The linear dependencies $alpha in bb(R)^n$, $sum_i alpha_i vb(V)_i = 0$, form a space
of dimension $n - d - 1$. A _Gale transform_ of $P$ is a sequence $vb(u)_1, ..., vb(u)_n in bb(R)^(n-d-1)$,
the rows of a matrix whose columns form a basis of this space. It is determined by $P$ up to
a linear automorphism of $bb(R)^(n-d-1)$, and $sum_i vb(u)_i = 0$. A _coface_ of $P$ is the
complement of the vertex set of a face, and a _cofacet_ is the complement of a facet. A
_positive circuit_ of $(vb(u)_i)$ is a minimal non-empty set $S$ of indices with
$0 in relint conv{vb(u)_i : i in S}$. We use the following facts [Grü03, §5.4], [Zie95, Lect. 6].

- *(G1)* A set $S$ of indices is a coface of $P$ iff $0 in relint conv{vb(u)_i : i in S}$. So the
  cofacets are the positive circuits, and the vertex $i$ is the apex of a pyramid iff $vb(u)_i = 0$.
- *(G2)* The set of cofacets determines the labelled face lattice of $P$ (@p1-sec-faces).
- *(G3)* A sequence $vb(u)_1, ..., vb(u)_n in bb(R)^(n-d-1)$ with $sum_i vb(u)_i = 0$ is a Gale transform
  of a $d$-polytope with $n$ vertices iff every open linear half-space contains at least
  two of the $vb(u)_i$ (counted with repetition).
- *(G4)* Let $(vb(u)_i)$ and $(vb(u)'_i)$ be Gale transforms of polytopes $P$ and $P'$. Then $P$
  and $P'$ are projectively equivalent, with $vb(w)_i |-> vb(w)'_i$, iff there are a linear
  automorphism $T$ and numbers $rho_i > 0$ with $vb(u)'_i = rho_i T vb(u)_i$ for all $i$.

(G2) is the statement of @p1-sec-faces that the facets determine the face lattice. For (G4): if
$vb(V)'_i = lambda_i g vb(V)_i$ with $g in "GL"_(d+1)(bb(R))$ and $lambda_i > 0$, then the dependencies of
the $vb(V)'_i$ are the vectors $(lambda_i^(-1) alpha_i)$ for the dependencies $alpha$ of the $vb(V)_i$, so
$vb(u)'_i = lambda_i^(-1) T vb(u)_i$. Conversely, if $vb(u)'_i = rho_i T vb(u)_i$, then the matrices
$(vb(V)'_i)$ and $(rho_i^(-1) vb(V)_i)$ have the same dependencies, hence the same row space, and
$vb(V)'_i = rho_i^(-1) g vb(V)_i$ for some $g in "GL"_(d+1)(bb(R))$. The last coordinate of $g vb(V)_i$
is $rho_i > 0$, so $g$ is admissible for $P$ and maps $vb(w)_i$ to $vb(w)'_i$. By (G1)–(G4), a type
is projectively unique iff any two sequences of vectors that satisfy (G3) and whose
positive circuits are exactly its cofacets differ as in (G4).

We first treat dimension $3$.

#lemma(name: "projectively unique 3-polytopes; cf. [AZ15, §1], where [Grü03, Exercise 4.8.30] is quoted")[
  A $3$-polytope is projectively unique iff it is a tetrahedron, a square pyramid, a
  triangular prism or a triangular bipyramid. For every other $3$-polytope $Q$ the set
  $Rpr(cal(Q))$ is infinite.
] <p1-lem-three-pu>

#proof[
  A tetrahedron is projectively unique. For a pyramid over a $k$-gon, $k >= 4$, $Rpr$ is in
  bijection with $Rpr$ of the $k$-gon (@p1-lem-pyr-rpr). A
  $k$-gon with $k >= 4$ is not a join, and it is unobstructed: every vertex lies in two
  facets, whose forms are independent, so the vertex conditions give $omega = 0$. By
  @p1-thm-proj with $d = 2$, $Rpr$ of the $k$-gon is a non-empty manifold of dimension
  $2 dot 2k - 2k - 8 = 2k - 8$; so it is infinite for $k >= 5$. For $k = 4$ the Gale diagram
  consists of four non-zero numbers, and by (G1) two vertices form a cofacet, that is, are
  adjacent, iff their numbers have opposite signs. So the labelled face lattice determines
  the signs up to a common factor $-1$, and by (G4) the quadrilateral is projectively unique.

  Now let $Q$ be a $3$-polytope that is not a pyramid. It is not a join and it is
  unobstructed by @p1-lem-elem-ls, so by @p1-thm-proj its projective realization space is a
  non-empty manifold of dimension $f_1 + 6 - 15 = f_1 - 9$. In particular $f_1 >= 9$, and the
  space is infinite if $f_1 >= 10$. If $f_1 = 9$, then $(f_0, f_2)$ is $(6, 5)$ or $(5, 6)$,
  that is, $Q$ is the triangular prism or the triangular bipyramid, which are the only types
  with these numbers. The Gale diagram of the triangular bipyramid consists of five non-zero
  numbers, and by (G1) the numbers of an apex and of a vertex of the triangle have opposite
  signs, because the two vertices form a cofacet. So the signs are determined up to a common
  factor $-1$, and the bipyramid is projectively unique by (G4). The prism is its polar, and
  polarity preserves projective uniqueness, because $(vb(V), H) |-> (H, vb(V))$ identifies
  $XX(cal(P))$ with $XX(cal(P)^*)$ and maps $Gamma$-orbits to $Gamma$-orbits (@p1-lem-quot).
]

The polytope $P_7$ is defined by its Gale diagram: seven vectors on three lines
in the plane,

$ vb(u)_0 = (1, 0), quad vb(u)_3 = vb(u)_4 = (-1\/2, 0), quad vb(u)_1 = (0, 1), \
  vb(u)_5 = (0, -1), quad vb(u)_2 = (-1\/2, -1), quad vb(u)_6 = (1\/2, 1). $

They sum to $vb(0)$, and every open half-plane contains at least two of them, so by (G3) this
is the Gale transform of a $4$-polytope with $7$ vertices. By (G1) its cofacets are the
pairs ${0, 3}, {0, 4}, {1, 5}, {2, 6}$ of opposite vectors and the triples
${0, 1, 2}, {3, 5, 6}, {4, 5, 6}$. So $P_7$ has the facets

$ 12456, quad 12356, quad 02346, quad 01345, quad 3456, quad 0124, quad 0123. $

Here the vertices are labelled $0, ..., 6$, as in the data of [Fir20]. The coordinates of
the $vb(u)_i$ are the coefficients of two affine dependencies of the vertices $vb(w)_i$ of $P_7$:
$2 vb(w)_0 + vb(w)_6 = vb(w)_2 + vb(w)_3 + vb(w)_4$ and $vb(w)_1 + vb(w)_6 = vb(w)_2 + vb(w)_5$. So the facet $02346$ is a
bipyramid over the triangle $234$, and the vertices $1, 2, 6, 5$ form a quadrilateral
$2$-face: $P_7$ is the convex hull of a triangular bipyramid and a segment $vb(w)_1 vb(w)_5$ parallel
to its edge $vb(w)_2 vb(w)_6$ (@p1-fig-elem-p7).

#figure(
  cetz.canvas(length: 1.9cm, {
    import cetz.draw: *
    let S = (
      (0, 0, -1), (-6 / 13, -1 / 5, 31 / 65), (-1, -1, 0), (1, -1, 0), (0, 2, 0),
      (-3 / 13, 2 / 65, 61 / 65), (0, 0, 2),
    )
    let (phi, th) = (326deg, 22deg)
    let pr(i) = {
      let (x, y, z) = S.at(i)
      let (x, y, z) = (x * calc.sqrt(3) / 2, y / 2, 3 * z / 5)
      (x * calc.cos(phi) - y * calc.sin(phi),
       z * calc.cos(th) + (x * calc.sin(phi) + y * calc.cos(phi)) * calc.sin(th))
    }
    let hid = (dash: "dashed", thickness: 0.6pt)
    let inn = 0.7pt + blue
    line(pr(1), pr(2), pr(6), pr(5), close: true, fill: acc.lighten(78%), stroke: none)
    for (a, b) in ((0, 4), (2, 4)) { line(pr(a), pr(b), stroke: hid) }
    for (a, b) in ((0, 1), (1, 3), (1, 4), (3, 5), (4, 5)) { line(pr(a), pr(b), stroke: inn) }
    for (a, b) in ((1, 2), (5, 6)) { line(pr(a), pr(b), stroke: 0.9pt + acc) }
    line(pr(1), pr(5), stroke: 1.3pt + acc)
    for (a, b) in ((0, 2), (0, 3), (6, 3), (6, 4), (2, 3), (3, 4)) { line(pr(a), pr(b), stroke: 0.8pt) }
    line(pr(2), pr(6), stroke: 1.3pt + acc)
    for i in range(7) { vtx(pr(i), r: 0.045) }
    let lab(i, an) = content(pr(i), text(size: 8pt)[$vb(w)_#str(i)$], anchor: an, padding: 0.1)
    lab(0, "north")
    content(pr(1), text(size: 8pt)[$vb(w)_1$], anchor: "south-east", padding: 0.04)
    lab(2, "east")
    lab(3, "west")
    lab(4, "west")
    lab(5, "west")
    lab(6, "south")
  }),
  caption: [A Schlegel diagram of $P_7$ in its facet $02346$, the bipyramid over the triangle
    $234$ (black, dashed edges behind), computed from a realization with the affine dependencies
    above; blue: the other edges at $vb(w)_1$ and $vb(w)_5$. Shaded: the quadrilateral $2$-face
    $1265$, whose edges $vb(w)_1 vb(w)_5$ and $vb(w)_2 vb(w)_6$ (thick) are parallel.],
) <p1-fig-elem-p7>

#figure(
  cetz.canvas(length: 1.7cm, {
    import cetz.draw: *
    let dl = (paint: gray, dash: "dashed", thickness: 0.5pt)
    line((-1.5, 0), (1.5, 0), stroke: dl)
    line((0, -1.35), (0, 1.35), stroke: dl)
    line((-0.675, -1.35), (0.675, 1.35), stroke: dl)
    let arr(q, col) = line((0, 0), q, stroke: 1pt + col, mark: (end: ">", fill: col))
    arr((1, 0), black)
    arr((-0.5, 0), black)
    arr((0, 1), black)
    arr((0, -1), black)
    arr((-0.5, -1), black)
    arr((0.5, 1), black)
    content((1, 0), text(size: 8pt)[$vb(u)_0$], anchor: "south", padding: 0.12)
    content((-0.5, 0), text(size: 8pt)[$vb(u)_3 = vb(u)_4$], anchor: "south-east", padding: 0.1)
    content((0, 1), text(size: 8pt)[$vb(u)_1$], anchor: "south-east", padding: 0.08)
    content((0, -1), text(size: 8pt)[$vb(u)_5$], anchor: "north-west", padding: 0.08)
    content((-0.5, -1), text(size: 8pt)[$vb(u)_2$], anchor: "north-east", padding: 0.08)
    content((0.5, 1), text(size: 8pt)[$vb(u)_6$], anchor: "south-west", padding: 0.08)
    vtx((0, 0), r: 0.035)
  }),
  caption: [The Gale diagram of $P_7$: seven vectors on three lines, two of them equal. The
    four pairs of opposite vectors are the cofacets of size $2$. The triple
    ${0, 1, 2}$ is a cofacet because $vb(0)$ lies in the triangle $vb(u)_0 vb(u)_1 vb(u)_2$.],
) <p1-fig-elem-gale>

#proof(title: [Proof of @p1-thm-seven])[
  _Pyramids._ All pyramids over $3$-polytopes are elementary (@p1-sec-g2), and
  $pyr(cal(Q))$ is projectively unique iff $cal(Q)$ is (@p1-lem-pyr-rpr). So @p1-lem-three-pu gives the four pyramids
  of the theorem.

  _Reduction to finitely many types._ Let $P$ be elementary, projectively unique and not a
  pyramid. By @p1-cor-intro-proj, $Rpr(cal(P))$ is a manifold of dimension $f_0 + f_3 - 14$ consisting
  of one point, so $f_0 + f_3 = 14$. A $4$-polytope that is not a pyramid has at least $6$
  vertices and $6$ facets, so $(f_0, f_3)$ is $(6, 8)$, $(7, 7)$ or $(8, 6)$. Polarity
  exchanges $(6, 8)$ and $(8, 6)$; it preserves $g_2$ by @p1-eq-elem-g2four, and it preserves
  projective uniqueness, because $(vb(V), H) |-> (H, vb(V))$ identifies $XX(cal(P))$ with
  $XX(cal(P)^*)$ and maps $Gamma$-orbits to $Gamma$-orbits. For $(f_0, f_3) = (6, 8)$ the Gale
  diagram consists of six non-zero numbers (G1), at least two of each sign (G3), and by (G1)
  the cofacets are the pairs of numbers of opposite signs. With $a$ positive and $6 - a$
  negative numbers there are $a(6 - a)$ facets, so $a(6 - a) = 8$ and the signs are $2, 4$ or
  $4, 2$. By (G2) there is only one such type, the bipyramid over $Delta_3$, which is stacked and
  hence elementary (@p1-ex-elem). For
  $(f_0, f_3) = (7, 7)$ the Gale diagram consists of seven non-zero vectors in the plane (G1).
  A positive circuit in the plane has two or three elements, so by (G1) the cofacets are the
  pairs of vectors on opposite rays and the triples of vectors with $vb(0)$ in the interior of
  their triangle. Hence the set of cofacets, and with it the type (G2), depends only on the
  distribution of the seven vectors on the rays and on the cyclic order of the rays, where $k$
  lines through $vb(0)$ form the same pattern as the $k$ diameters of a regular $2k$-gon. So
  there are finitely many cases, with $k <= 7$, and we listed them by computer
  (`code/part-1/gale_seven.py`). Up to rotation and reflection, $50$ distributions satisfy the half-plane
  condition of (G3). They give $24$ types; for $9$ of them $g_2 = 0$, computed from the
  cofacets by @p1-eq-elem-g2four, and exactly one of these $9$ has seven cofacets: $P_7$. This
  agrees with the classification of the $4$-polytopes with $7$ vertices [Grü03, Ch. 6],
  [Fir20]: the $24$ types are the types of [Fir20] that are not pyramids, and $g_2$ computed
  from the face lattices of [Fir20] gives the same answer (`code/part-1/census_g2.py` and, with independent
  code, `code/part-1/census_check.py`).

  _The three polytopes are projectively unique._ For the bipyramid over $Delta_3$ we
  have seen that two vertices form a cofacet iff their numbers in the Gale diagram have
  opposite signs. So the labelled face lattice determines
  the signs up to a common factor $-1$, and by (G4) the polytope is projectively unique.
  Then so is its polar $Delta_3 times Delta_1$. Now let $(vb(u)_0, ..., vb(u)_6)$ be the Gale
  transform of any polytope with the labelled face lattice of $P_7$. By (G1) the cofacets of
  size $2$ show that $vb(u)_3$ and $vb(u)_4$ are negative multiples of $vb(u)_0$, $vb(u)_5$ of $vb(u)_1$ and
  $vb(u)_6$ of $vb(u)_2$. The vectors $vb(u)_0, vb(u)_1$ are linearly independent: otherwise $vb(u)_1$
  or $vb(u)_5$ would be opposite to $vb(u)_0$, but neither ${0, 1}$ nor ${0, 5}$ is a cofacet. After
  a linear map and positive factors, $vb(u)_0 = (1, 0)$ and $vb(u)_1 = (0, 1)$. Since ${0, 1, 2}$ is a
  cofacet, $vb(0)$ lies in the interior of the triangle $vb(u)_0 vb(u)_1 vb(u)_2$, so both coordinates of
  $vb(u)_2$ are negative. A diagonal linear map with positive entries, which keeps the rays of
  $vb(u)_0$ and $vb(u)_1$, makes $vb(u)_2$ a positive multiple of $(-1\/2, -1)$. Now the rays of all seven
  vectors are those of @p1-fig-elem-gale. So the Gale transform is determined up to linear maps and
  positive factors, and by (G4) $P_7$ is projectively unique.

  The last statement of the theorem is @p1-cor-intro-proj together with @p1-cor-elem-fourteen and the
  list, obtained above, of all elementary types with $f_0 + f_3 = 14$ that are not pyramids.

  _Labels._ The theorem also holds for projective uniqueness without labels (@p1-sec-rs): the
  seven types are projectively unique with labels, hence without, and for every other
  elementary type $Rpr$ is infinite. Indeed, for a type that is not a pyramid it is a
  manifold of positive dimension; for a pyramid over a $3$-polytope $cal(Q)$ it is in bijection
  with $Rpr(cal(Q))$ (@p1-lem-pyr-rpr), which is infinite by @p1-lem-three-pu if $cal(Q)$ is not one of the four types of that lemma.
]

So a projectively unique $4$-polytope that is not in @p1-tab-elem-seven has $g_2 >= 1$, and no
infinite family of projectively unique $4$-polytopes consists of elementary polytopes. For
$f_0 + f_3 = 15$ the same census gives (computed, `code/part-1/census_check.py`) exactly four elementary $4$-polytopes that are not
pyramids, two with $(f_0, f_3) = (7, 8)$ and their polars; their projective realization
spaces are $1$-dimensional manifolds.
