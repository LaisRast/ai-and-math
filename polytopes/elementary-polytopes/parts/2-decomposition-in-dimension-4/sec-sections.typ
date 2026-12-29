#import "notation.typ": *

= Sections as missing tetrahedra <p2-sec-sections>

Two vertices of a $4$-polytope $P$ are _related_ if they are adjacent or lie in a common
$2$-face. The related pairs are exactly the pairs that are bars of some framework of Kalai.
We write $Rel(P)$ for the graph of the related pairs. For a vertex $v$ let $N(v)$ be the set
of its neighbours, $N[v] = N(v) union {v}$, and
$ W^2_v = "the set of the vertices that lie on a" 2"-face through" v , $
which contains $N[v]$; for a set $U$ of vertices let $W^2_U = union.big_(u in U) W^2_u$. For a
framework $Fw$ of Kalai of $P$ let $Fw_F$ be the set of the bars of $Fw$ in the facet $F$, and
$Fw_U$ the set of the bars of $Fw$ that lie in a facet that meets $U$; we write $Fw_v$ for
$U = {v}$.

For example, in a simplicial polytope the related pairs are the edges. In the pyramid over a
cube two vertices of the base are related if and only if they are not opposite in the cube.
In the product of two triangles, with the vertices $(i, j)$, $1 <= i, j <= 3$, any two
vertices are related: they lie in a common square or triangle, or they are the ends of a
diagonal of a square.

The statements of @p2-sec-cores hold for every $4$-polytope; $g_2 = 0$ enters in
@p2-sec-char.

== Rigid cores <p2-sec-cores>

#lemma[
  The four vertices of a section of a $4$-polytope are pairwise related.
] <p2-lem-related>

#proof[
  Let $Sigma$ be a section and $x, y in Sigma$. By @p2-def-section the vertices $x$, $y$ and a
  third vertex of $Sigma$ lie in a facet, so the segment $x y$ lies in $partial P$. Let $F'$ be the smallest face of $P$ that contains it; the relative interior
  of the segment lies in that of $F'$. Suppose that $F'$ is a facet $G$. Then
  $G inter aff Sigma = G inter conv Sigma$ is a proper face of $conv Sigma$ (see the remark
  after @p2-prop-cut), and it contains $x$ and $y$. The hyperplane $aff Sigma$ meets the
  relative interior of $G$ and does not contain $G$, so $G inter aff Sigma$ has dimension
  $2$; it is a triangle $conv tau$, $tau subset Sigma$, and its relative interior is
  $(relint G) inter aff Sigma$. This set would contain the relative interior of the segment
  $x y$, which is an edge of the triangle: a contradiction. So $F'$ is an edge or a $2$-face.
]

#lemma(name: [the cone framework of a vertex])[
  Let $v$ be a vertex of a $4$-polytope $P$. Cut $P$ by a hyperplane $H_v$ that separates $v$
  from the other vertices; $P inter H_v$ is the vertex figure, a $3$-polytope with the vertices
  $vb(a)' = H_v inter [vb(v), vb(a)]$, $a in N(v)$, whose edges correspond to the $2$-faces
  through $v$ and whose faces to the facets through $v$. Triangulate its faces without new
  vertices and let $cal(E)_v$ be the set of its $3 deg v - 6$ edges and diagonals, written as
  pairs of neighbours of $v$. Let $Kv_v$ be the framework on $N[v]$ with the bars $v a$,
  $a in N(v)$, and $a b$, ${a, b} in cal(E)_v$. Then $Kv_v$ has
  $4 deg v - 6 = 4 abs(N[v]) - 10$ bars, every bar of $Kv_v$ has both ends in a facet through
  $v$, $Kv_v$ has no self-stress, and it is infinitesimally rigid.
] <p2-lem-cone>

#proof[
  The count is $deg v + (3 deg v - 6)$. A pair in $cal(E)_v$ lies in a face of the vertex
  figure, so in a facet through $v$; a pair $v a$ is an edge at $v$. Put $vb(v) = vb(0)$ and
  $vb(a) = alpha_a vb(a)'$ with $alpha_a > 0$, and $H_v = {ell_0 = 1}$ for a linear form
  $ell_0$. Let $omega$ be a self-stress:
  $omega_(v a) vb(a) + sum_b omega_(a b) (vb(a) - vb(b)) = vb(0)$ for every $a in N(v)$. With
  $omega'_(a b) = alpha_a alpha_b omega_(a b)$,
  $ sum_b omega'_(a b) (vb(a)' - vb(b)') = sum_b omega_(a b) (alpha_b vb(a) - alpha_a vb(b))
    = alpha_a sum_b omega_(a b) (vb(a) - vb(b)) + (sum_b omega_(a b) (alpha_b - alpha_a)) vb(a)
    = gamma_a vb(a)' $
  for a number $gamma_a$. Applying $ell_0$ gives $0 = gamma_a$. So $omega'$ is a self-stress of
  the framework of Kalai of the vertex figure in $H_v$, which has none (@p1-thm-rigid, $d = 3$).
  Hence $omega' = 0$, then $omega_(a b) = 0$ and $omega_(v a) = 0$. (The equilibrium at $v$ is
  not needed. The case $deg v = 4$ is not special: the vertex figure is a tetrahedron and
  $6 + 4 = 10 = 4 dot 5 - 10$.) The points of $N[v]$ affinely span $bb(R)^4$, and
  $4 abs(N[v]) - 10$ independent rows is the largest possible rank; so $Kv_v$ is
  infinitesimally rigid.
]

#proposition(name: [rigid cores])[
  Let $P$ be a $4$-polytope, in any realization, $Fw$ any framework of Kalai of $P$, and $U$ a
  non-empty set of vertices that is connected in the graph of $P$. Then
  $ rho(x y) in spn Fw_U quad "for all" x, y in W^2_U . $
  Equivalently: every velocity field on the vertices that is orthogonal to the rows of the
  bars in the facets that meet $U$ is trivial on $W^2_U$.
] <p2-prop-cores>

#proof[
  Fix a realization and a framework $Fw$.

  _Step 1: every pair in a facet is implied by the bars of the facet._ Let $F$ be a facet. The
  bars $Fw_F$ form a framework of Kalai of the $3$-polytope $F$, which is infinitesimally
  rigid in $aff F$ (@p1-thm-rigid). Let $vb(mu)$ be a velocity field on $vert F$ orthogonal to the
  rows of $Fw_F$, and $vb(mu)^parallel$ its component parallel to $aff F$. For
  $x, y in vert F$ the vector $vb(x) - vb(y)$ is parallel to $aff F$, so
  $rho(x y) dot vb(mu) = (vb(x) - vb(y)) dot (vb(mu)^parallel_x - vb(mu)^parallel_y)$. Hence
  $vb(mu)^parallel$ is an infinitesimal motion of the framework in $aff F$, so it is trivial
  there, and $(vb(x) - vb(y)) dot (vb(mu)^parallel_x - vb(mu)^parallel_y) = 0$ for all
  $x, y in vert F$. So $rho(x y) in spn Fw_F$ for all $x, y in vert F$.

  _Step 2: $N[v]$ is rigid._ By @p2-lem-cone, $rho(x y) in spn Kv_v$ for all $x, y in N[v]$.
  Every bar of $Kv_v$ has both ends in a facet through $v$, so by Step 1 its row is in
  $spn Fw_v$. Hence $rho(x y) in spn Fw_v$ for all $x, y in N[v]$.

  _Step 3: $W^2_v$ is rigid._ Let $u in W^2_v without N[v]$, on the $2$-face
  $R = F inter F'$ through $v$, with facets $F$, $F'$. Let
  $Xi_u = {v} union N_F (v) union N_(F') (v)$, where $N_F (v)$ is the set of the neighbours of
  $v$ in $F$. By Step 1, $rho(u p) in spn Fw_v$ for all $p in Xi_u$, since $u$ and $p$ lie in
  $F$ or in $F'$. The set $Xi_u$ is contained in $N[v]$, and it affinely spans $bb(R)^4$: $v$
  and $N_F (v)$ span $aff F$, and $F'$ has an edge at $v$ outside $F$. Let $vb(mu)$ be
  orthogonal to $spn Fw_v$. By Step 2 it is trivial on $N[v]$:
  $vb(mu)_p = S vb(p) + vb(s)$ for $p in N[v]$. The vector
  $vb(d) = vb(mu)_u - S vb(u) - vb(s)$ satisfies
  $ vb(d) dot (vb(u) - vb(p)) = (vb(mu)_u - vb(mu)_p) dot (vb(u) - vb(p))
    - (S (vb(u) - vb(p))) dot (vb(u) - vb(p)) = 0 quad "for" p in Xi_u , $
  and the vectors $vb(u) - vb(p)$, $p in Xi_u$, span $bb(R)^4$, because their differences do.
  So $vb(d) = vb(0)$: $vb(mu)$ is the same trivial motion on all of $W^2_v$. Hence
  $rho(x y) in spn Fw_v$ for all $x, y in W^2_v$.

  _Step 4: connected $U$._ Let $u, u' in U$ be adjacent. A facet $F_1$ through the edge
  $u u'$ has two $2$-faces $R_1 != R_2$ through it; choose
  $w_i in vert R_i without {u, u'}$. The points $vb(u)$, $vb(u)'$, $vb(w)_1$, $vb(w)_2$ are
  affinely independent, because $R_1$ and $R_2$ are different $2$-faces of the $3$-polytope
  $F_1$ through one edge, and the four vertices lie in $W^2_u inter W^2_(u')$. If a velocity
  field is the trivial motion $vb(x) |-> S_1 vb(x) + vb(s)_1$ on one set and
  $vb(x) |-> S_2 vb(x) + vb(s)_2$ on another, and the two sets share four affinely independent
  points, then $S_1 - S_2$ is skew-symmetric and vanishes on a $3$-dimensional subspace; so
  it has rank at most $1$, hence is $0$, and $vb(s)_1 = vb(s)_2$. Now $Fw_U$ contains $Fw_u$
  for every $u in U$. By Step 3 and induction along a spanning tree of $U$, every $vb(mu)$
  orthogonal to $spn Fw_U$ is one trivial motion on $W^2_U$. So $rho(x y) in spn Fw_U$ for
  all $x, y in W^2_U$.
]

#remark[
  @p2-prop-cores has a quantitative form: for a $4$-polytope $P$, a framework $Fw$ and a
  connected set $U$, the number of bars of $Fw$ with both ends in $W^2_U$ that lie in no
  facet that meets $U$ is at most $g_2(P)$. Indeed, for such a bar $x y$ the proposition
  gives a self-stress of $Fw$ with coefficient $1$ at $x y$ and support in
  $Fw_U union {x y}$; for different bars these self-stresses are linearly independent, and the
  space of self-stresses has dimension $g_2$ (@p1-thm-rigid). Equality occurs: in the product of
  two triangles ($g_2 = 1$), with the vertices $(i, j)$, take $U = {(1, 1)}$; the vertices
  $(2, 2)$ and $(3, 3)$ each share a square with $(1, 1)$, they are the ends of a diagonal of
  the square ${2, 3} times {2, 3}$, and no facet contains $(1, 1)$, $(2, 2)$, $(3, 3)$,
  because a facet contains only two values of one coordinate. So for a framework of Kalai that
  uses this diagonal the number is $1 = g_2$.
] <p2-rem-cores-quant>

== The characterization for elementary polytopes <p2-sec-char>

#theorem(name: [rigid cores of elementary polytopes])[
  Let $P$ be an elementary $4$-polytope and $U$ a non-empty set of vertices that is connected
  in the graph of $P$. If two vertices $x, y in W^2_U$ are related, then $x$ and $y$ lie in a
  common facet that meets $U$.
] <p2-thm-cores-elem>

For $U = {v}$ this says: if $x$ and $y$ each share a $2$-face with $v$ or are adjacent to
$v$, and $x$, $y$ are related, then some facet contains $v$, $x$ and $y$.

#proof[
  Let $x, y in W^2_U$ be related. If they are adjacent, $x y$ is a bar of every framework of
  Kalai. If they are not adjacent, they lie in a $2$-face $R$ and are the ends of a diagonal
  of $R$; choose a framework $Fw$ whose triangulation of $R$ contains this diagonal. In both
  cases $x y$ is a bar of a framework $Fw$. By @p2-prop-cores, $rho(x y) in spn Fw_U$. If $x y$
  were not in $Fw_U$, then $rho(x y)$ would be a linear combination of the rows of other
  bars of $Fw$: a non-zero self-stress of $Fw$, against $g_2 = 0$ (@p1-thm-rigid). So
  $x y in Fw_U$: the bar lies in a facet that meets $U$. (The cases $x = y$, $x in U$,
  $y in U$ are not special.)
]

#corollary[
  In an elementary $4$-polytope every three pairwise related vertices lie in a common facet.
] <p2-cor-triangles>

#proof[
  Let $x$, $y$, $z$ be pairwise related. By @p2-thm-cores-elem for $U = {x}$, the related
  vertices $y, z in W^2_x$ lie in a common facet through $x$.
]

For three pairwise adjacent vertices this is the case $k = 2$, $d = 4$ of a theorem of
Adiprasito, Burens and Nevo: if $P$ is a $d$-polytope with $d >= 2 k$ and $g_k (P) = 0$, then
every missing $k$-simplex of $P$ lies in a facet [ABN18, Thm 1.3]. Their theorem is inspired
by, and extends, a result of Kalai on simplicial polytopes [Kal87]; the step of their proof
that compares a missing simplex with the star of one of its vertices uses a class in
intersection cohomology, and @p2-lem-cone is the corresponding step in the language of
frameworks. New here are the
extension from edges to diagonals of $2$-faces and from $N[v]$ to $W^2_U$, and the proof by
frameworks. We did not compare @p2-thm-cores-elem with the homological first half of
[ABN18, Thm 1.3]. For $g_2 = 1$ the corollary fails: take the vertices $(1, 1)$, $(2, 2)$,
$(3, 3)$ of the product of two triangles (@p2-rem-cores-quant).

#theorem(name: [characterization of sections])[
  Let $P$ be an elementary $4$-polytope. A set $Sigma$ of four vertices is a section of $P$
  if and only if its vertices are pairwise related and $Sigma$ lies in no facet. So the
  sections are the $4$-cliques of the graph $Rel(P)$ that lie in no facet, and every one of
  them cuts $P$ into two elementary polytopes.
] <p2-thm-char>

#proof[
  "Only if" is @p2-lem-related and the definition. "If": by @p2-cor-triangles every three vertices
  of $Sigma$ lie in a facet. The last statement is @p2-prop-cut.
]

So for elementary polytopes the definition of a section needs only the graph $Rel(P)$ and
the facets. For simplicial polytopes $Rel(P)$ is the graph, and @p2-thm-char says that every
four pairwise adjacent vertices of a stacked $4$-polytope span a facet or a missing
tetrahedron; this is classical.

#example[
  Let $P$ be the bipyramid over a tetrahedron with the vertices $1, 2, 3, 4$ and the apexes
  $a$, $a'$. It is stacked, so elementary, with $(f_0, f_3) = (6, 8)$ and $lev = 4$. The
  graph is complete except for the pair $a a'$, and the facets are the tetrahedra on an apex
  and three vertices of the base. The $4$-cliques are these eight facets and ${1, 2, 3, 4}$,
  which lies in no facet: the only section, with $m = 0$ and two simplices as pieces, in
  agreement with $4 = 0 + 0 + 4 - 0$ in @p2-eq-level.
] <p2-ex-bipyramid>

#corollary[
  Let $P$ be elementary.
  + Let $a$, $b$, $c$ be three neighbours of $v$ such that each two of the edges $v a$, $v b$,
    $v c$ lie in a $2$-face, and no facet contains $v$, $a$, $b$, $c$. Then ${v, a, b, c}$ is a
    section of $P$; the triangle $v a b$ is a $2$-face if and only if the $2$-face through
    $v a$ and $v b$ is a triangle.
  + If a facet $F$ has three $2$-faces that pairwise share an edge and have no common vertex,
    then $P^*$ has a section.
  + The neighbours of a simple vertex are a section unless $P$ is a simplex.
] <p2-cor-vertex-figure>

The hypothesis of (1) says that $a' b' c'$ is a $3$-cycle of the graph of the vertex figure
of $v$ that is not the boundary of a face: a facet through $v$, $a$, $b$, $c$ gives a face of
the vertex figure with three pairwise adjacent vertices, a triangle.

#proof[
  (1) The vertices $a$ and $b$ lie on the $2$-face through $v a$ and $v b$, so the four
  vertices are pairwise related; use @p2-thm-char. (2) is (1) for $P^*$, which is elementary.
  (3) is @p2-lem-inverse (2).
]

A $3$-polytope without such a $3$-cycle and without a vertex of degree $3$ exists, for
example the octahedron; so the corollary alone does not give a section in every elementary
polytope.

#corollary[
  Let $P$ be elementary and $u v$ an edge. If $x$ shares a $2$-face with $u$ or $v$, $y$
  shares a $2$-face with $u$ or $v$, and $x$, $y$ are related, then $x$ and $y$ lie in a
  common facet through $u$ or through $v$. In particular: if $u$, $v$, $y$, $x$ is a $4$-cycle
  of the graph of $P$, then the edge $x y$ lies in a facet through $u$ or $v$.
] <p2-cor-edge>

#proof[
  @p2-thm-cores-elem for $U = {u, v}$.
]

#computation(name: [`code/part-2/check_census.py`])[
  The statements of this section were tested on all census types other than the simplex and on their polars. All $883398$ triples of pairwise related vertices lie in
  a facet (@p2-cor-triangles). Each of the $927594$ sets of four pairwise related vertices lies in a facet or is
  one of the $155810$ sections, and every section is such a set (@p2-thm-char,
  @p2-lem-related). @p2-thm-cores-elem holds for all $14979762$ pairs of related vertices in $W^2_U$, where $U$ is a vertex or the set of the two ends of
  an edge.
] <p2-comp-char>

This run tests the proofs and the program; the statements are theorems.

By @p2-thm-char the question whether sections exist becomes a question on the graph of related
pairs. The answer is given in @p2-sec-decomposition-thm: _every elementary $4$-polytope other than the simplex has
a section, or its polar has one_ (@p2-cor-S), and the elementary $4$-polytopes without section are classified
(@p2-cor-classification). Sections are not invariant under polarity: six census types have no
section while their polars have one (@p2-comp-census-sections), and $hyp$ has none while its polar
has five (@p2-thm-hypersimplex). A section need not have a simplex piece, so the existence of a section does
not by itself imply the weak Steinitz statement (@p2-thm-light-far); this needs a further argument (@p2-sec-light-exist). The converse is immediate: the neighbours of a simple vertex are
a section (@p2-lem-inverse (2)), and a tetrahedral facet is a simple vertex of the polar.

== Missing tetrahedra of triangulations of the boundary <p2-sec-triangulations>

We give a second characterization of sections, valid for every $4$-polytope. A
_triangulation of_ $partial P$ is a geometric simplicial complex $Tr$ with support
$partial P$ whose vertices are the vertices of $P$; we also say "without new vertices". For a
face $G$ of $P$ let $Tr_G$ be the set of the simplices of $Tr$ that lie in $G$. In the same
way a triangulation of a $3$-polytope $G$ is a geometric simplicial complex with support $G$
whose vertices are the vertices of $G$. A _missing tetrahedron_ of a simplicial complex is a
set $Sigma$ of four vertices whose four triangles belong to the complex and which is not the
vertex set of a tetrahedron of the complex.

#lemma[
  + Let $Tr$ be a triangulation of $partial P$ and $G$ a proper face of $P$. A simplex of $Tr$
    that has a relative interior point in $G$ lies in $G$. So every simplex of $Tr$ lies in a
    facet, a simplex lies in $G$ if and only if its vertices do, and $Tr_G$ is a triangulation
    of $G$, the full subcomplex on $vert G$.
  + Let $Tr_G$ be a triangulation of a $3$-polytope $G$ and $Sigma subset vert G$ a set of four
    affinely independent vertices whose four triangles belong to $Tr_G$. Then $conv Sigma$ is
    a tetrahedron of $Tr_G$.
] <p2-lem-triang>

#proof[
  (1) Let $ell$ be an affine function with $ell >= 0$ on $P$ and $G = P inter {ell = 0}$. If
  $ell$ vanishes at a relative interior point of a simplex $sigma subset P$, it vanishes on
  $sigma$. Every point of $G$ lies in the relative interior of a simplex of $Tr$, and this
  simplex lies in $G$; so $G$ is the union of the simplices of $Tr_G$.

  (2) The set $conv Sigma subset G$ is a $3$-simplex, and its boundary is a subcomplex of
  $Tr_G$. A tetrahedron of $Tr_G$ with an interior point in the interior of $conv Sigma$ lies
  in $conv Sigma$: otherwise its interior meets a triangle of $partial conv Sigma$, which is a
  simplex of $Tr_G$. So $conv Sigma$ is a union of tetrahedra of $Tr_G$; their vertices are
  vertices of $G$ in $conv Sigma$; the vertices of $G$ are in convex position, so these are
  the four points of $Sigma$, and the only tetrahedron is $conv Sigma$.
]

By (1) a triangulation of $partial P$ refines the face complex, and the triangulations that
it induces on two facets agree on their common face.

#proposition(name: [sections are the missing tetrahedra of triangulations])[
  Let $P$ be a $4$-polytope and $Sigma$ a set of four vertices.
  + If $Sigma$ is a missing tetrahedron of a triangulation of $partial P$, then $Sigma$ is a
    section of $P$.
  + If $Sigma$ is a section of $P$, then $Sigma$ is a missing tetrahedron of a triangulation
    of $partial P$.
  + Let $cal(G)$ be a set of facets with triangulations $Tr_G$, $G in cal(G)$, that agree on
    common faces: for $G, G' in cal(G)$ the simplices of $Tr_G$ in $G inter G'$ are the
    simplices of $Tr_(G')$ in $G inter G'$. If the four triangles of $Sigma$ are triangles of
    these $Tr_G$, every facet that contains $Sigma$ belongs to $cal(G)$, and $Sigma$ is not
    the vertex set of a tetrahedron of any $Tr_G$, then $Sigma$ is a section.
] <p2-prop-triang>

#proof[
  (1) Every triangle of $Sigma$ lies in a facet (@p2-lem-triang (1)). The four points of
  $Sigma$ are not coplanar: no three of them are collinear, and of the four triangles on
  four points of a plane, in convex position or not, two overlap in an open set of the plane,
  which is impossible for two triangles of a simplicial complex. If a facet $G$ contained
  $Sigma$, the four triangles would belong to $Tr_G$, and $Sigma$ would be the vertex set of
  a tetrahedron of $Tr$ by @p2-lem-triang (2). So $Sigma$ lies in no facet, and it is a section.

  (3) The union of the $Tr_G$, $G in cal(G)$, is a simplicial complex, because they agree on
  common faces; so $Sigma$ is not coplanar, as in (1), and every triangle of $Sigma$ lies in a
  facet. Let $G$ be a facet that contains $Sigma$; then $G in cal(G)$. A triangle of $Tr_(G')$
  with its vertices in $G$ lies in the face $G inter G'$ and belongs to $Tr_G$. So the four
  triangles of $Sigma$ belong to $Tr_G$, and $Sigma$ is the vertex set of a tetrahedron of
  $Tr_G$ by @p2-lem-triang (2): a contradiction.

  (2) By @p2-prop-cut the hyperplane $aff Sigma$ cuts $P$ into polytopes $Q_1$, $Q_2$ with the
  tetrahedral facet $conv Sigma$, and their vertices are vertices of $P$. No edge of $P$ is
  cut in a relative interior point. A $2$-face of $P$ with vertices strictly on both sides
  is cut along a diagonal $x y$ with $x, y in Sigma$: the cut is a segment in
  $partial conv Sigma$ with its ends on the boundary of the $2$-face, and the ends are
  vertices of $P$ in $conv Sigma$. A facet with vertices on both sides is cut along a
  triangle of $Sigma$ (@p2-prop-cut (3)). Choose triangulations $Tr_1$, $Tr_2$ of
  $partial Q_1$, $partial Q_2$ without new vertices, for example by pulling the vertices;
  both contain the tetrahedron $conv Sigma$. Their restrictions to the two parts of a cut
  $2$-face or facet of $P$ form a triangulation of it, and a simplex of $Tr_1$ and a simplex
  of $Tr_2$ meet in a common face, a face of the tetrahedron $conv Sigma$. So
  $Tr = (Tr_1 union Tr_2) without {conv Sigma}$ is a triangulation of $partial P$. It
  contains the four triangles of $Sigma$, and $Sigma$ is not the vertex set of one of its
  tetrahedra, because $Sigma$ lies in no facet.
]

So @p2-cor-S says: for every elementary $4$-polytope other than the simplex, some
triangulation of $partial P$ or of $partial P^*$ without new vertices has a missing
tetrahedron, that is, is not prime in the language of simplicial spheres.

#proposition(name: [the $g_2$ of a triangulation])[
  Let $Tr$ be a triangulation of $partial P$. Call an edge of $Tr$ _interior_ if it meets the
  relative interior of a facet, and let $iota(Tr)$ be the number of interior edges. Every
  other edge of $Tr$ is an edge of $P$ or a diagonal of a $2$-face, these edges are the bars
  of a framework of Kalai of $P$, and
  $ g_2(Tr) = f_1(Tr) - 4 f_0 + 10 = g_2(P) + iota(Tr) . $
] <p2-prop-g2-triang>

#proof[
  An edge of $Tr$ lies in a facet (@p2-lem-triang); if it is not interior, the smallest face
  that contains it is a $2$-face or an edge, and it is an edge of $P$ or a diagonal of a
  $2$-face. The complex $Tr_R$ triangulates every $2$-face $R$, with $f_0(R) - 3$ diagonals.
  So the edges that are not interior are the bars of a framework with
  $f_1(P) + sum_R (f_0(R) - 3) = f_1 + epsilon_2 = 4 f_0 - 10 + g_2(P)$ bars
  (@p2-prop-identities (1)).
]

So for an elementary $P$ a triangulation of $partial P$ without interior edges is a
simplicial $3$-sphere with $g_2 = 0$. The hypothesis "elementary" is needed here: the
boundary complex of a simplicial polytope is a triangulation without interior edges, and
$g_2(P)$ is arbitrary; for the $4$-dimensional cross-polytope $g_2 = 24 - 32 + 10 = 2$.

The case $iota(Tr) = 0$ is due to Bayer. A triangulation of $partial P$ is _shallow_ if every simplex $sigma$ of it lies in a face of $P$ of dimension at most $2 dim sigma$ [Bay93]; for $d = 4$ this says that there is no interior edge. For a shallow triangulation the $h$-vector of the simplicial sphere is the toric $h$-vector of $P$ [Bay93]; we quote the definition and the theorem from [Bay05, Def. 3, Thm 1.1]. So $g_2(Tr) = g_2(P)$. @p2-prop-g2-triang adds the correction term for the other triangulations, by a count of edges.
