#import "notation.typ": *
#import "fig-section.typ": fig-section

= Preliminaries <p2-sec-prelim>

== Polytopes and numbers <p2-sec-numbers>

We use the notions of Part I: realizations and types (@p1-sec-faces, @p1-sec-rs), the toric $g_2$ and elementary polytopes (@p1-sec-g2). Throughout this part, $P$ is a $4$-polytope, $P^*$ its polar and $cal(P)$ its combinatorial type where the
distinction matters. We identify a face with its set of vertices where this is convenient.
A vertex as a combinatorial object is written $v$, and its position, a point of $bb(R)^4$, is
written $vb(v)$. In phrases such as "the plane through $a$, $b$, $c$" or "$a$, $b$, $c$, $d$
are affinely independent" the positions are meant, and we keep the italic letters. We write $f_(0 3)$ for the number of vertex–facet
incidences and $f_(0 2)$ for the number of incidences of vertices and $2$-faces. By @p1-eq-elem-g2four, $g_2(P) = f_(0 3) - 3 (f_0 + f_3) + 10$; so $g_2(P^*) = g_2(P)$, and the polar of an elementary $4$-polytope is elementary.
@p2-tab-notation lists the notation that is used in the whole part.

#[
#show figure: set block(breakable: true)
#figure(
  table(
    columns: (auto, 1fr),
    align: (left, left),
    table.header[*Symbol*][*Meaning*],
    [$lev(P)$], [the _level_ $f_0 + f_3 - 10$; $lev >= 0$, and $lev = 0$ only for the simplex],
    [$phi(v)$], [the number of facets through the vertex $v$; $v$ is _simple_ if $phi(v) = 4$],
    [$f_0(F)$], [the number of vertices of the face $F$],
    [$r_e$], [the number of facets, which is the number of $2$-faces, through the edge $e$],
    [$epsilon_2$, $epsilon_1$], [$epsilon_2 = sum_R (f_0(R) - 3)$ over the $2$-faces $R$; $epsilon_1 = sum_e (r_e - 3)$ over the edges $e$; $epsilon_2(P^*) = epsilon_1(P)$],
    [$eta_3$, $eta_0$], [$eta_3 = sum_F (f_0(F) - 5)$ over the facets $F$; $eta_0 = sum_v (phi(v) - 5)$ over the vertices $v$],
    [light element], [a simple vertex or a tetrahedral facet; $v_4$ and $t_4$ are their numbers],
    [$Sigma$, $m$, $M$], [a section (@p2-def-section), the number and the set of its triangles that are not $2$-faces],
    [$Q_1$, $Q_2$], [the pieces of $P$ at a section; in @p2-sec-gluing also two $4$-polytopes to be glued],
    [$T$, $T_1$, $T_2$], [tetrahedral facets; $G^tau$, $G_k^tau$ is the facet that meets $T$, respectively $T_k$, in the triangle $tau$],
    [$K$], [a $3$-polytope; $pyr(K)$ is the pyramid over $K$, with apex $a$],
    [$Fw$, $rho(x y)$], [a framework of Kalai and the row of the pair $x y$ in its rigidity matrix (@p2-sec-rigidity)],
    [related; $W^2_u$], [two vertices are related if they are adjacent or in a common $2$-face; $W^2_u$ consists of $u$ and the vertices related to $u$ (@p2-sec-sections)],
    [$cl_P (x, y)$], [the smallest face of $P$ that contains $x$ and $y$ (from @p2-sec-bending on)],
    [$Ph$], [a bending of $P$, or the last polytope of a sequence of bendings (@p2-prop-bending, @p2-cor-bendings)],
    [$Fw_u$, $V_u$], [the bars and the vertices in the facets through the vertex $u$],
    [$V_(u v)$, $Ed_(u v)$], [the vertices and the bars in the facets that contain the edge $u v$; only in @p2-sec-three-facets, as is the next row],
    [$Y$, extra bar], [the vertices, and the bars, common to facets at $u$ and at $v$ away from the edge $u v$],
    [$M(Sigma)$, $m(Sigma)$; $m_Q (Sigma)$], [the set and the number of the triangles of the section $Sigma$ that are not $2$-faces of $P$, respectively of a piece $Q$ (from @p2-sec-consequences on)],
    [$FF$; pieces, seams, leaves], [a set of pairwise non-crossing sections; the polytopes into which it cuts $P$, their facets $conv Sigma$ with $Sigma in FF$, the pieces with one seam (@p2-lem-tree)],
    [$Med(K)$], [the medial graph of a $3$-polytope $K$ (@p2-sec-rooted)],
    [$RR(cal(P))$, $Rpr(cal(P))$], [the realization space and the realization space modulo projective transformations (@p2-sec-rs)],
  ),
  caption: [Notation of Part II.],
) <p2-tab-notation>
]

Since every vertex of a $4$-polytope lies in at least four facets and every facet has at least
four vertices, a vertex is simple if and only if it has degree $4$, that is, its vertex figure
is a tetrahedron. A polytope that is not a simplex has $f_0 >= 6$ and $f_3 >= 6$, so its
level is at least $2$.

== Sections and cuts <p2-sec-cuts-known>

Recall from @p1-sec-elem-structure that $P$ is a connected sum along a tetrahedron if it has four vertices whose four triangles are $2$-faces of
$P$ but which do not span a facet; the hyperplane of the four vertices then cuts $P$ into the two summands. If we drop the condition on the triangles, we get the cuts that are studied in this part.

#definition(name: [sections])[
  A _section_ of a $4$-polytope $P$ is a set $Sigma$ of four vertices of $P$ such that every
  three of them lie in a common facet and the four lie in no common facet. We write $m$ for
  the number of triples $tau subset Sigma$ for which the triangle $conv tau$ is not a $2$-face
  of $P$, and $M$ for the set of these triples.
] <p2-def-section>

Sections, $m$ and $M$ depend only on the type. The simplex has no section, since any four of its vertices span a facet. @p2-fig-section shows
the analogue one dimension lower.

#fig-section() <p2-fig-section>

#proposition(name: [the cut at a section])[
  Let $Sigma$ be a section of a $4$-polytope $P$.
  + The hyperplane $aff Sigma$ meets $P$ in the tetrahedron $conv Sigma$, whose relative
    interior lies in the interior of $P$.
  + The two closed half-spaces of $aff Sigma$ meet $P$ in two $4$-polytopes $Q_1$, $Q_2$, the
    _pieces_ of $P$ at $Sigma$. The vertices of $Q_k$ are the vertices of $P$ in $Q_k$. Its
    facets are $conv Sigma$ and the sets $G inter Q_k$ for the facets $G$ of $P$ with a
    vertex in $Q_k without Sigma$. An edge of $Q_k$ that does not lie in $conv Sigma$ is an
    edge of $P$. The vertices of $P$ in $Q_k without Sigma$ are _on side_ $k$; the vertices on
    side $1$ and those on side $2$ are the two connected components of the graph of $P$
    without $Sigma$. The types of the pieces depend only on $cal(P)$ and $Sigma$.
  + Each of the $m$ triangles of $Sigma$ that are not $2$-faces of $P$ lies in exactly one
    facet of $P$, with its relative interior in the relative interior of this facet. These $m$
    facets are pairwise different, and they are exactly the facets of $P$ with vertices on
    both sides, the _cut_ facets. A triangle of $Sigma$ that is a $2$-face of $P$ is the
    intersection of two facets of $P$, one on each side.
  + Four vertices of $P$ are a section with $m = 0$ if and only if $P$ is a connected sum
    along the tetrahedron on them; the pieces are the summands. Four vertices whose four
    triangles are $2$-faces either span a facet or are a section with $m = 0$.
  Moreover $g_2(P) = g_2(Q_1) + g_2(Q_2)$ and
  $(f_0 + f_3)(P) = (f_0 + f_3)(Q_1) + (f_0 + f_3)(Q_2) - 6 - m$, that is,
  $ lev(P) = lev(Q_1) + lev(Q_2) + 4 - m . $ <p2-eq-level>
] <p2-prop-cut>

For $m = 0$ this is classical; compare @p1-prop-elem-sum. The case of all dimensions $d >= 3$ is in @p4-sec-cut.

#proof[
  _Two general facts._ A face of $P$ that contains a relative interior point of a convex subset of $P$ contains
  the subset, because an affine function that defines the face is non-negative on the subset
  and vanishes at a relative interior point of it. So a convex subset of $partial P$ lies in a
  facet. We use both facts repeatedly.

  (1) For a triple $tau subset Sigma$ the triangle $conv tau$ lies in a facet, hence in $partial P$. If
  $conv Sigma$ had dimension at most $2$, it would be the union of the four triangles
  $conv tau$ (Carathéodory), a convex subset of $partial P$, and $Sigma$ would lie in a facet. So
  $conv Sigma$ is a tetrahedron with $partial conv Sigma subset partial P$, and no facet
  contains a relative interior point of it. Hence $P inter aff Sigma$ is a convex body of
  dimension $3$ that has interior points of $P$ in its relative interior, so its relative boundary is $partial P inter aff Sigma$, and this contains
  $partial conv Sigma$. If the body contained a point $vb(x)$ outside $conv Sigma$, the segment from
  a relative interior point of $conv Sigma$ to $vb(x)$ would leave $conv Sigma$ in a point of
  $partial conv Sigma$ that is a relative interior point of $P inter aff Sigma$, which is
  impossible.

  (2) Let $chi$ be an affine function with the zero set $aff Sigma$, and
  $Q_1 = P inter {chi >= 0}$, $Q_2 = P inter {chi <= 0}$. By (1), $aff Sigma$ contains interior points of $P$; so both are $4$-polytopes, and they have
  the facet $conv Sigma$. Near a point outside $aff Sigma$ the polytopes $Q_k$ and $P$
  coincide. So a vertex of $Q_k$ is a vertex of $P$ or of the face $conv Sigma$, and a facet
  of $Q_k$ other than $conv Sigma$ is $G inter Q_k$ for a facet $G$ of $P$; different $G$ span
  different hyperplanes. If $G$ has no vertex in $Q_k without Sigma$, then
  $G inter Q_k = G inter conv Sigma$ has dimension at most $2$, since $Sigma$ does not lie in
  $G$; otherwise it has dimension $3$.

  Let $vb(y) in aff Sigma$ be a relative interior point of an edge $e$ of $P$. It lies in $partial P inter aff Sigma = partial conv Sigma$, so it is a
  relative interior point of $conv tau$ for a non-empty proper subset $tau$ of $Sigma$. The
  face $e$ of $P$ then contains $conv tau$, and no vertex of $P$ lies in the relative interior
  of $e$; so $tau$ consists of the two ends of $e$, and $e subset aff Sigma$. Hence no
  edge of $P$ joins vertices on different sides. An edge of $Q_k$ outside $aff Sigma$ lies in
  an edge of $P$ and ends in vertices of $P$, so it is an edge of $P$. From every vertex on
  side $k$ a path of such edges along which $abs(chi)$ increases leads to the face of $Q_k$
  on which $abs(chi)$ is maximal, whose graph is connected. So the vertices on side $k$ are
  connected in the graph of $P$ without $Sigma$, and there is at least one, since $Q_k$ has dimension $4$. By this description the sides, and with them
  the vertex sets of the facets of the pieces, are determined by $cal(P)$ and $Sigma$.

  (3) Let $G$ be a facet of $P$. Since $conv Sigma subset P$, the set
  $G inter aff Sigma = G inter conv Sigma$ is a proper face of $conv Sigma$. Let $G$ be cut. Then $aff Sigma$ meets the relative interior of $G$, so
  $G inter aff Sigma$ has dimension $2$ and is a triangle $conv tau$ whose relative interior lies in that of $G$.
  Hence $conv tau$ is not a face of $G$, so not a $2$-face of $P$, and it lies in no second
  facet. Conversely let $tau subset Sigma$ be a triple. The $2$-face $conv tau$ of $Q_1$ and of
  $Q_2$ lies, besides $conv Sigma$, in one facet $G inter Q_1$ of $Q_1$ and in one facet
  $tilde(G) inter Q_2$ of $Q_2$. If $G = tilde(G)$, then $G$ is cut and
  $G inter aff Sigma = conv tau$. If $G != tilde(G)$, then neither is cut, since a cut facet
  that contains $conv tau$ meets $aff Sigma$ in $conv tau$ and is then the only facet that
  contains it. So $G$ has no vertex on side
  $2$ and $tilde(G)$ none on side $1$, and $G inter tilde(G)$ lies in $G inter aff Sigma$, a
  proper face of $conv Sigma$; so $G inter tilde(G) = conv tau$ is a $2$-face of $P$. Hence
  the $m$ triples correspond to the cut facets, and the statement on the other triples holds.

  _The numbers._ We have $f_0(Q_1) + f_0(Q_2) = f_0(P) + 4$ and
  $f_3(Q_1) + f_3(Q_2) = f_3(P) + m + 2$, as the cut facets
  are counted twice and $conv Sigma$ is a facet of both pieces. Further
  $f_(0 3)(Q_1) + f_(0 3)(Q_2) = f_(0 3)(P) + 3 m + 8$, as the two parts of a
  cut facet have three vertices in common and $conv Sigma$ has four vertices. This gives the formula for $f_0 + f_3$, and
  $g_2(Q_1) + g_2(Q_2) - g_2(P) = 3 m + 8 - 3 (m + 6) + 10 = 0$ by @p1-eq-elem-g2four.

  (4) The triangles of a section with $m = 0$ are $2$-faces, and its vertices do not span a
  facet. Conversely, let the four triangles on four vertices be $2$-faces of $P$. If the four
  vertices lie in no facet, they are a section with $m = 0$. If they lie in a facet $G$, then the triangles are $2$-faces of $G$ and form a closed
  surface in the sphere $partial G$, hence all of it; so the four vertices span the facet
  $G$. The summands are by definition the two pieces.
]

So the pieces of an elementary polytope at a section are elementary, since $g_2 >= 0$ for every $4$-polytope [Kal87, Thm 1.4]
(see @p1-thm-rigid, by which $g_2$ is the dimension of a vector space). We shall use two facts from this proof again. First, for every facet $G$
of $P$ the set $G inter aff Sigma = G inter conv Sigma$ is a proper face of $conv Sigma$.
Secondly, a convex subset of $partial P$ lies in a facet.

*First-order motions.* For a realization $P$ let $c(P)$ be the number of linearly independent incidence stresses
(@p1-sec-jac). For an affine function $ell$ on $bb(R)^4$ let $overline(ell)$ be its linear part, so that $ell(vb(x)) = overline(ell)(vb(x)) + ell(vb(0))$. For
a realization $Q$ with the vertices $vb(w)_i$ and a facet $F$ of $Q$ let $ell_F$ be an affine function whose zero set is $aff F$. Let $Mot(Q)$ be the space of the families
$dot(vb(w)) = (dot(vb(w))_i)$ of vectors, one at every vertex of $Q$, for which the vertices of
every facet stay on a common hyperplane to first order: for every facet $F$ there is an affine function $dot(ell)$ with
$ dot(ell)(vb(w)_i) + overline(ell)_F (dot(vb(w))_i) = 0 quad "for all vertices" i "of" F . $ <p2-eq-motion>
Recall the natural guess $NG(cal(Q)) = 4 (f_0 + f_3) - f_(0 3)$ from @p1-eq-ng.

#lemma[
  $dim Mot(Q) = NG(cal(Q)) + c(Q)$ for every realization $Q$ of a type $cal(Q)$ of a $4$-polytope.
] <p2-lem-motions>

#proof[
  The proof of @p1-prop-elem-sum uses this briefly; we give the details. A translation by $vb(t)$ replaces $ell_F$ and the function $dot(ell)$
  of @p2-eq-motion by their compositions with $vb(x) |-> vb(x) - vb(t)$ and does not change the
  linear parts; so $Mot(Q)$ does not change. Neither does $c(Q)$ (@p1-lem-inv-pre). So we may assume that the origin is in the interior of $Q$ and $ell_F (vb(0)) = -1$. The realization space
  has the coordinates of the vertices and of the linear forms $overline(ell)_F$, $4 (f_0 + f_3)$ in number, and the $f_(0 3)$ incidence equations $overline(ell)_F (vb(w)_i) = 1$, whose differentials have $c(Q)$ independent
  linear relations. So the kernel of the Jacobian has dimension $NG(cal(Q)) + c(Q)$. An element of the kernel consists of a family
  $dot(vb(w))$ and, for every facet $F$, a linear form that satisfies @p2-eq-motion in the place of
  $dot(ell)$. Conversely, an affine function $dot(ell)$ that satisfies @p2-eq-motion can be changed
  by a multiple of $ell_F$ so that its constant term vanishes, because $ell_F (vb(0)) != 0$, and
  @p2-eq-motion still holds, because $ell_F$ vanishes at the vertices of $F$. The linear form is
  determined by $dot(vb(w))$, because the vertices of $F$ span $bb(R)^4$ as a vector space, the
  origin being outside $aff F$. So the kernel is isomorphic to $Mot(Q)$.
]

#proposition(name: [the incidence stresses are additive])[
  Let $Sigma$ be a section of a $4$-polytope $P$, with any $m$, let $Q_1$, $Q_2$ be the
  pieces of $P$ at $Sigma$, and let $chi$ be an affine function with the zero set $aff Sigma$. Let $Y_Sigma$ be the fibre product of $Mot(Q_1)$ and $Mot(Q_2)$ over the vectors
  at the four vertices of $Sigma$, that is, the space of the families of vectors at the vertices of $P$ whose restriction to $Q_k$ lies in $Mot(Q_k)$, $k = 1, 2$.
  + For a cut facet $G$ and $dot(vb(w)) in Y_Sigma$ let $dot(ell)_k$ be a function as in @p2-eq-motion for the facet $G inter Q_k$ of $Q_k$. There is a unique number $kappa_G (dot(vb(w)))$ with
    $ dot(ell)_1 - dot(ell)_2 - kappa_G (dot(vb(w))) chi in bb(R) ell_G ; $ <p2-eq-hinge>
    it does not depend on the choice of $dot(ell)_1$, $dot(ell)_2$, and $kappa_G$ is a linear form on $Y_Sigma$.
  + $Mot(P) = {dot(vb(w)) in Y_Sigma : kappa_G (dot(vb(w))) = 0 "for all cut facets" G}$.
  + The $m$ forms $kappa_G$ are linearly independent on $Y_Sigma$.
  + $c(P) = c(Q_1) + c(Q_2)$.
] <p2-prop-cut-c>

#proof[
  We use three facts on @p2-eq-motion. First, the vertices of $F$ span the hyperplane $aff F$,
  so an affine function that vanishes at all of them is a multiple of $ell_F$; hence
  $dot(ell)$ in @p2-eq-motion is determined by $dot(vb(w))$ up to a multiple of $ell_F$, and
  its class modulo $ell_F$ depends linearly on $dot(vb(w))$. Secondly, a tetrahedral facet
  imposes no condition, since an affine function takes any given values at four affinely
  independent points. Thirdly, let $xi$ be a vector field on $bb(R)^4$ such that for every
  facet $F$ the function $overline(ell)_F compose xi$ agrees on $aff F$ with an affine
  function $psi_F$. Then the family $(xi(vb(w)_i))$ lies in $Mot(Q)$, with $dot(ell) = -psi_F$.
  This applies to affine fields $xi$, and to the fields
  $ xi(vb(x)) = psi(vb(x)) (vb(u) + beta vb(x)) $ <p2-eq-field>
  for an affine function $psi$, a vector $vb(u) in bb(R)^4$ and $beta in bb(R)$: on $aff F$ we
  have $overline(ell)_F (vb(x)) = -ell_F (vb(0))$, so
  $ overline(ell)_F (xi(vb(x))) = (overline(ell)_F (vb(u)) - beta ell_F (vb(0))) psi(vb(x))
    quad "for" vb(x) in aff F . $ <p2-eq-field-value>

  _The dimension of_ $Y_Sigma$. By @p2-prop-cut (2) the vertices of $Q_k$ are the vertices of $P$ in
  $Q_k$; the two sets of vertices cover the vertices of $P$ and have $Sigma$ in common. The restriction $Mot(Q_k) -> (bb(R)^4)^Sigma$ is
  onto: the vertices of $Sigma$ are affinely independent by @p2-prop-cut (1), so any four vectors
  at them are the values of an affine field, and affine fields give elements of $Mot(Q_k)$. Hence
  $ dim Y_Sigma = dim Mot(Q_1) + dim Mot(Q_2) - 16 . $ <p2-eq-dim-fibre>

  (1), (2) By @p2-prop-cut (2) a facet
  of $Q_k$ is $conv Sigma$, a tetrahedron, or $G inter Q_k$ for a facet $G$ of $P$; in the
  second case its vertices are vertices of $G$, and its hyperplane is $aff G$. So
  $Mot(P) subset Y_Sigma$. Let $dot(vb(w)) in Y_Sigma$ and let $G$ be a facet of $P$. Since $G$ has at least
  four vertices and does not contain $Sigma$, it has a vertex outside $Sigma$. If $G$ is not
  cut, its vertices outside $Sigma$ are on one side $k$; then
  $G = G inter Q_k$ is a facet of $Q_k$, and @p2-eq-motion holds for $G$. Let $G$ be cut. By
  @p2-prop-cut (3) it is the facet that contains the triangle $conv tau_G$ of one of the $m$
  triples $tau_G in M$, and different cut facets belong to different triples. As
  $G$ does not contain $Sigma$, the vertices of $G$ in $Sigma$ are those of $tau_G$; let
  $s_G$ be the fourth vertex of $Sigma$. Both $G inter Q_1$ and $G inter Q_2$ are facets of
  the pieces, with the hyperplane $aff G$; every vertex of $G$ is a vertex of one of them, and
  their common vertices are those of $tau_G$. So @p2-eq-motion holds for $G inter Q_k$ with
  $dot(ell)_k$, for $k = 1, 2$, and it holds for the facet $G$ of $P$ if and
  only if it holds for both parts with the same affine function. By the first fact this is the case
  if and only if $dot(ell)_1 - dot(ell)_2$ is a multiple of $ell_G$. Now
  $dot(ell)_1 - dot(ell)_2$ vanishes at the three vertices of $tau_G$, by @p2-eq-motion for
  both parts. These are affinely independent, so the affine functions that vanish at them
  form a space of dimension $2$. It contains $ell_G$ and $chi$, and $chi$ is not a multiple of $ell_G$,
  because $aff Sigma != aff G$. This gives the number $kappa_G (dot(vb(w)))$, and by the first fact it does not depend on the choices and is linear in $dot(vb(w))$. The condition of $G$ is $kappa_G (dot(vb(w))) = 0$.

  (3) Let $xi$ be the field @p2-eq-field with $psi = chi$ and any $vb(u)$, $beta$. By the third fact its values at the vertices
  of $Q_1$ form an element of $Mot(Q_1)$. The field vanishes on $aff Sigma$. So the family
  $dot(vb(w))$ with $dot(vb(w))_i = xi(vb(w)_i)$ for the vertices on side $1$ and
  $dot(vb(w))_i = vb(0)$ for all other vertices of $P$ restricts to this element of $Mot(Q_1)$
  and to the zero element of $Mot(Q_2)$; it lies in $Y_Sigma$. For a cut facet $G$ we may take
  $dot(ell)_2 = 0$ and, by @p2-eq-field-value,
  $dot(ell)_1 = -(overline(ell)_G (vb(u)) - beta ell_G (vb(0))) chi$. So
  $ kappa_G (dot(vb(w))) = beta ell_G (vb(0)) - overline(ell)_G (vb(u)) . $ <p2-eq-hinge-value>
  The map $ell |-> (overline(ell), ell(vb(0)))$ is an isomorphism from the space of affine
  functions to the space of pairs of a linear form and a number. So the $m$ linear forms
  @p2-eq-hinge-value in $(vb(u), beta) in bb(R)^5$ are linearly independent if the $m$ affine
  functions $ell_G$ are. They are: $ell_G$ vanishes at the vertices of $tau_G$ and not at
  $s_G$, since $s_G$ is a point of $P$ outside $G$; and the vertices $s_G$ of the cut facets
  are pairwise different, since the triples $tau_G$ are. So $ell_G (s_(G')) = 0$ for cut
  facets $G != G'$, and evaluating a relation $sum_G alpha_G ell_G = 0$ at $s_(G')$ gives
  $alpha_(G') = 0$. Hence the families $dot(vb(w))$ constructed from the fields $xi$ are mapped by
  $(kappa_G)_G$ onto $bb(R)^m$, and the forms $kappa_G$ are linearly independent on $Y_Sigma$.

  (4) By the numbers in the proof of @p2-prop-cut,
  $NG(cal(P)) = NG(cal(Q)_1) + NG(cal(Q)_2) - 4 (m + 6) + (3 m + 8) = NG(cal(Q)_1) + NG(cal(Q)_2) - 16 - m$. By (2), (3) and @p2-eq-dim-fibre,
  $dim Mot(P) = dim Mot(Q_1) + dim Mot(Q_2) - 16 - m$. Now use @p2-lem-motions for $P$, $Q_1$, $Q_2$.
]

For $m = 0$ this is the proof of @p1-prop-elem-sum. The fields @p2-eq-field with $psi = chi$ are the
infinitesimal projective transformations that fix the hyperplane $aff Sigma$ pointwise. The affine fields among them, those with $beta = 0$, are not enough for
$m = 4$ if the hyperplanes of the four cut facets are parallel to a common line. Part VII uses (4) for polytopes that are not elementary.

== Removal moves and flips <p2-sec-moves>

We use the removal of a simple vertex in the following form.

#known("Theorem", [@p1-thm-elem-move and its proof])[
  Let $v$ be a simple vertex of a $4$-polytope $P$ that is not a simplex, $F_1, ..., F_4$ the
  facets through $v$, $n_1, ..., n_4$ the neighbours of $v$ with $n_i in.not F_i$, and $q$ the
  number of tetrahedra among the $F_i$. Then $P' = conv(vert P without {v})$ is a $4$-polytope
  whose facets are the tetrahedron $T$ on $n_1, ..., n_4$, the facets of $P$ that do not
  contain $v$, and $F_i without {v}$ for the $4 - q$ facets $F_i$ that are not tetrahedra.
  Moreover $g_2(P') = g_2(P)$, and $f_0 + f_3$ drops by $q$. The polytope $P'$ is the part of $P$ on one side of the hyperplane $aff {n_1, ..., n_4}$, and the part on the other side is the simplex $conv{v, n_1, ..., n_4}$.
] <p2-thm-move>

The analogue in dimension $3$ is well known from the proof of Steinitz' theorem.

#lemma(name: [removal of a vertex of degree $3$])[
  Let $v$ be a vertex of degree $3$ of a $3$-polytope $K$ other than the tetrahedron, with the neighbours $x$, $y$, $z$. Then
  $K' = conv(vert K without {v})$ is a $3$-polytope. Its faces are the triangle $x y z$, the faces of $K$ that do not contain
  $v$, and the sets $F without {v}$ for the faces $F$ of $K$ through $v$ that are not triangles.
  The number of edges drops by the number of triangular faces at $v$.
] <p2-lem-move-three>

#proof[
  The polytope $K$ lies in the cone with apex $vb(v)$ spanned by the three edges at $v$. So the plane
  $aff {x, y, z}$ meets $K$ in the triangle $x y z$, and the part of $K$ on the side of $v$
  is the tetrahedron $v x y z$. A vertex of $K$ in this tetrahedron is one of its four
  vertices, so all vertices other than $v$ lie in the other closed half-space. No edge joins $v$ to a vertex other than $x$, $y$, $z$, so the plane meets
  no edge of $K$ in a relative interior point, except possibly edges that lie in it. So the vertices of the part of $K$ in
  the other half-space are the vertices of $K$ other than $v$, and $K'$ is this part. It is $3$-dimensional because $K$ is not a tetrahedron. Its faces are the triangle $x y z$ and the $2$-dimensional sets among the parts of the faces of $K$. A face without $v$ is not changed. A face through $v$ loses the triangle spanned by $v$ and its
  two neighbours in this face, and nothing of dimension $2$ is left if and only if the face is this triangle. The three
  edges at $v$ disappear. The pair $x y$ is an edge of $K'$, and it was an edge of $K$ if and only if the
  face of $K$ through $v$, $x$, $y$ is a triangle; the same holds for the other two pairs.
]

In @p2-thm-move the passage from $cal(P)$ to $cal(P)'$ is the _removal move of type_ I _at_ $v$. The _removal
move of type_ II _at a tetrahedral facet_ $F$ is the move of type I at the vertex $F$ of
$cal(P)^*$, followed by polarity; here $q$ is the number of vertices of $F$ that are simple in
$cal(P)$. A _flip_ is a removal move with $q = 0$, and the _flip class_ of a type is the set of
the types obtained from it by sequences of flips.

A _light element_ of a $4$-polytope is a simple vertex or a tetrahedral facet. So the light
elements of a polytope other than the simplex are the places at which it has a removal move.

#lemma(name: [the inverse of a flip; the section of a simple vertex])[
  + If $cal(P)'$ is obtained from $cal(P)$ by a flip of type I at $v$ with the new facet $T$,
    then no vertex of $T$ is simple in $cal(P)'$, and the move of type II at $T$ is a flip
    that takes $cal(P)'$ back to $cal(P)$. So "obtained by a flip" is a symmetric relation;
    flip classes are the classes of an equivalence relation, they are finite, and $f_0 + f_3$
    and $g_2$ are constant on them. By the definition of the moves of type II, the flip
    class of $cal(P)^*$ consists of the polars of the members of the flip class of $cal(P)$.
  + In the situation of @p2-thm-move the set ${n_1, ..., n_4}$ is a section of $P$ with the
    pieces $P'$ and $conv({n_1, ..., n_4, v})$, a simplex.
] <p2-lem-inverse>

#proof[
  (1) In $cal(P)'$ the vertex $n_i$ lies in $T$, in the three facets $F_j without {v}$ with
  $j != i$, and in at least one further facet: in $cal(P)$ it lies in at least four facets and
  not in $F_i$, so it lies in a facet that does not contain $v$. So $n_i$ is not simple. In the
  polar of $cal(P)'$ the vertex $T$ lies in the four facets $n_1, ..., n_4$, and its neighbours
  are the four facets of $cal(P)'$ that share a triangle with $T$, which are the
  $F_i without {v}$. The type $cal(P)'$ has at least six facets, $T$, the four $F_i without {v}$, and the
  further facet through $n_i$ just found; so its polar is not a simplex,
  and @p2-thm-move applies to it. The move at $T$ removes $T$ and adds a facet of the polar, that
  is, a vertex of $cal(P)'$, which lies in exactly the four facets $F_i without {v}$; nothing
  else changes, since no $n_i$ is a tetrahedron in the polar, and for the same reason $q = 0$. The result is $cal(P)$. For moves of type II the statement follows by polarity. The number of
  types with a given $f_0 + f_3$ is finite, and $f_0 + f_3$ and $g_2$ do not change (@p2-thm-move).

  (2) Let $T = {n_1, ..., n_4}$. The triple $T without {n_i}$ lies in $F_i$. The facets of $P'$ other than $T$ lie in facets of $P$, and $v$
  does not lie in $P'$; so the affine function of the facet $T$ of $P'$, which is non-negative on $P'$, is negative at $v$. The affine function of a facet of $P$
  that contains $T$ would be non-negative on $P'$, hence a positive multiple of that of $T$,
  which is negative at $v$; so $T$ lies in no facet. In the graph of $P$ without $T$ the vertex $v$ is isolated, so by @p2-prop-cut (2) it is alone on its side.
  The pieces are the convex hulls of their vertices, $conv(T union {v})$ and $P'$.
]

A $4$-polytope that is reduced to the
$4$-simplex by finitely many removal moves is elementary, because removal moves preserve $g_2$. The converse is
@p2-thm-reduction; its proof uses the decomposition theorem, and nothing before
@p2-sec-consequences depends on it. For simplicial and for simple $4$-polytopes there is a
direct proof: a simplicial $4$-polytope is elementary if and only if it is stacked
[Kal87, Thm 1.1], a stacked $4$-polytope with at least six vertices has a vertex of degree
$4$, this vertex is simple with $q = 4$, and its removal gives a stacked polytope. By polarity
the simple elementary $4$-polytopes reduce by moves of type II with $q = 4$.

== Rigidity <p2-sec-rigidity>

We call Kalai's framework of $P$ (@p1-sec-elem-framework) for a chosen triangulation of the $2$-faces a _framework of Kalai_ $Fw$ of $P$. Its
bars are the edges of $P$ and the diagonals of the triangulations. For a pair ${x, y}$ of vertices, $rho(x y)$ is its row in the rigidity matrix: it has
$vb(x) - vb(y)$ at $x$, $vb(y) - vb(x)$ at $y$ and zero elsewhere. For a set $B$ of pairs we
write $rho(x y) in spn B$ if $rho(x y)$ is a linear combination of the rows of the pairs in
$B$; equivalently, every velocity field $vb(mu) = (vb(mu)_x)$ on the vertices that is
orthogonal to the rows of $B$ is orthogonal to $rho(x y)$. A velocity field is _trivial_ on a
set of vertices if it is the restriction of an infinitesimal isometry
$vb(x) |-> S vb(x) + vb(s)$, with a skew-symmetric matrix $S$ and a vector $vb(s)$.

By @p1-thm-rigid every framework of Kalai of a $4$-polytope is infinitesimally rigid, and its space of self-stresses has dimension $g_2(P)$. So it has $4 f_0 - 10 + g_2$ bars, and for an elementary
$4$-polytope every such framework has $4 f_0 - 10$ bars and no self-stress. For a $3$-polytope the framework is infinitesimally rigid and has $3 f_0 - 6$ bars and no self-stress. We also use from @p1-sec-elem-framework that a bar with both
ends in a face lies in that face, and that the bars with both ends in a face form a framework
of Kalai of that face.

== Realization spaces <p2-sec-rs>

Recall from @p1-sec-rs that $RR(cal(P)) subset (bb(R)^4)^(f_0)$ is the set of the tuples of vertices of the realizations of
$cal(P)$, with labelled vertices, and $Rpr(cal(P))$ its quotient by the admissible projective
transformations. We collect the results of Part I on them in the form in which we use them.

#known("Theorem", [@p1-thm-elem, @p1-cor-intro-proj, @p1-thm-proj; (3) is a reformulation of @p1-prop-rzero-pre])[
  + For an elementary type $cal(P)$ of a $4$-polytope, $c = 0$ at every realization, and
    $RR(cal(P))$ is a smooth manifold of dimension $f_0 + f_3 + 10 = lev(cal(P)) + 20$.
  + For an elementary type that is not a pyramid, $Rpr(cal(P))$ is a smooth manifold of
    dimension $lev(cal(P)) - 4$. It is the quotient of a smooth manifold, the space of the
    cones over the realizations, by a free and proper action of a Lie group, which consists
    of the linear transformations of $bb(R)^5$ and the positive rescalings of the vertices
    and of the facet normals, modulo the subgroup that acts trivially.
  + A point configuration is a realization of $cal(P)$, with the given labels, if and only if
    for every facet of $cal(P)$ there is a hyperplane that contains exactly the vertices of
    this facet and has all other points strictly on one side.
] <p2-thm-rs>

Statement (3) is @p1-prop-rzero-pre, in both directions after a translation that puts the
origin in the interior. For "only if" translate an interior
point of the realization to the origin. For "if" note that every hyperplane in (3) has a point
of the configuration strictly on its positive side and none on the negative side; so the
barycentre of the points is strictly on the positive side of all these hyperplanes, and we
translate it to the origin.
In @p1-thm-elem the first statement is made for the space of the realizations with the
origin in the interior, with vertices and facet normals as coordinates; it is transferred to
$RR(cal(P))$ in @p1-sec-rs.

== Data and programs <p2-sec-data>

Names such as 7-12 or 9-547 are those of Firsching's enumeration of the $4$-polytopes with at
most nine vertices [Fir20]: number of vertices and index. We use the following data.

- The _census_: the $6213$ elementary types among the $4$-polytopes with at most nine
  vertices ($1$, $3$, $16$, $240$, $5953$ types with $5, ..., 9$ vertices). A type with
  $lev <= 9$ has $f_0 + f_3 <= 19$, so $f_0 <= 9$ or $f_3 <= 9$, and it or its polar is in the
  census; there are $2176$ elementary types with $lev <= 9$. From level $10$ on the census is
  incomplete. The program `census.py` computes it from the lists of [Fir20].
- _Random gluings_: polytopes obtained from the simplex, pyramids and $hyp$ by random formal gluings with the vertex condition (@p2-def-gluing), sometimes with a passage to the polar in between. They are elementary by @p2-thm-gluing. The program `check_gluings.py` generates them; the choice is fixed by a seed.

"Census types" are counted as in [Fir20]: a type and its polar are counted separately when both have at most nine vertices. This happens for $410$ types, so there are $12016 = 2 dot 6213 - 410$ types that are a census type or the polar of one.

The programs are in the folder `code/part-2/`; its file `README.md` lists for every program the statements that it checks, the commands and the running times. All of them use the incidences of vertices and facets only, except for `glue_coordinates.py`, which computes with rational coordinates. They share one library, `polytopes.py`, in particular one implementation of the enumeration of sections. Every statement that rests on a program is in an environment called Computation.
