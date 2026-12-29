#import "notation.typ": *
#import "fig-pyramid.typ": fig-pyramid
#import "fig-hypersimplex.typ": fig-hypersimplex

= Pyramids and the hypersimplex <p2-sec-pyramids>

This section treats the elementary $4$-polytopes that turn out to be the building blocks of the
decomposition theorem: the pyramids over $3$-polytopes, whose sections we describe in terms of the base, and
the hypersimplex $hyp$, which has no section. That there are no other building blocks is shown in
@p2-sec-bending and @p2-sec-decomposition-thm. Those sections use from here only @p2-thm-pyr-sections
and @p2-thm-hypersimplex.

== Pyramids <p2-sec-pyr-basic>

Let $K$ be a $3$-polytope and $pyr(K)$ the pyramid over $K$ with apex $a$. Its facets are $K$
and the pyramids $R union {a}$ over the faces $R$ of $K$; its $2$-faces are the faces of $K$
and the triangles $e union {a}$ over the edges $e$ of $K$. So
$(f_0, f_3, f_(0 3)) = (f_0(K) + 1, f_2(K) + 1, f_0(K) + 2 f_1(K) + f_2(K))$, and with
Euler's formula
$ g_2(pyr(K)) = 0, quad lev(pyr(K)) = f_0(K) + f_2(K) - 8 = f_1(K) - 6 . $ <p2-eq-pyr-level>
Every pyramid is elementary. In particular every $3$-polytope is a facet and a vertex figure
of an elementary $4$-polytope, and every polygon is a $2$-face of one. The polar of $pyr(K)$
is $pyr(K^*)$.

== Sections of pyramids are sections of the base <p2-sec-pyr-sections>

#definition[
  A _triangular section_ of a $3$-polytope $K$ is a set ${x, y, z}$ of three vertices of $K$
  such that every two of them lie in a common face and the three lie in no common face. We
  write $nu$ for the number of pairs among $x y$, $y z$, $z x$ that are not edges of $K$.
] <p2-def-tri-section>

This is @p2-def-section in dimension $3$; see @p2-fig-section, where $nu = 3$.

#theorem[
  Let $P = pyr(K)$ with apex $a$.
  + The sections of $P$ are exactly the sets ${a, x, y, z}$ with ${x, y, z}$ a triangular
    section of $K$.
  + For such a section the plane $aff {x, y, z}$ meets $K$ in the triangle $x y z$, whose
    relative interior lies in the interior of $K$; it cuts $K$ into two $3$-polytopes $K_1$,
    $K_2$ whose vertices are the vertices of $K$ on the two sides and $x$, $y$, $z$; and the
    pieces of $P$ are $pyr(K_1)$ and $pyr(K_2)$.
  + $m = 1 + nu$. So $1 <= m <= 4$; in particular no section of a pyramid has $m = 0$: a
    pyramid is not a connected sum along a tetrahedron.
  + The piece $pyr(K_k)$ is a simplex if and only if exactly one vertex $v$ of $K$ is on
    side $k$. Then $v$ has degree $3$ in $K$, its neighbours are $x$, $y$, $z$, and $3 - nu$
    is the number of triangular faces of $K$ at $v$, which is the number $q$ of the removal
    move at $v$. Conversely, if $K$ is not a tetrahedron, the neighbours of every vertex of
    degree $3$ are a triangular section, and $v$ is alone on its side.
  + The section is of flip kind if and only if one side is a single vertex that lies on no
    triangular face of $K$; it is proper if and only if each side has at least two vertices
    of $K$.
  + The sections of $P^* = pyr(K^*)$ are given by the triangular sections of $K^*$: the
    triples of faces of $K$ that pairwise share a vertex and have no common vertex.
] <p2-thm-pyr-sections>

#fig-pyramid() <p2-fig-pyramid>

#proof[
  (1) A set of four vertices without $a$ lies in the facet $K$. Let $Sigma = {a, x, y, z}$.
  The triple ${x, y, z}$ lies in the facet $K$. The triple ${a, x, y}$ lies in a facet if and
  only if $x$, $y$ lie in a common face of $K$. The set $Sigma$ lies in a facet if and only
  if $x$, $y$, $z$ lie in a common face of $K$.

  (2) By @p2-prop-cut (1), $aff Sigma inter P = conv Sigma$; intersecting with $aff K$ gives
  $aff {x, y, z} inter K = conv {x, y, z}$. If the relative interior of this triangle met the
  boundary of $K$, the triangle would lie in a face of $K$, since a face that contains a relative interior point of a convex subset of $K$
  contains the subset; this is against the definition. The hyperplane $aff Sigma$ contains
  $a$, so the two pieces of $P$ are the pyramids with apex $a$ over the two parts $K_1$,
  $K_2$ of $K$. The vertices of $pyr(K_k)$ are vertices of $P$ (@p2-prop-cut (2)), hence the
  vertices of $K_k$ are vertices of $K$.

  (3) The triangle $x y z$ is not a $2$-face of $P$, as it would be a face of $K$. The
  triangle $a x y$ is a $2$-face of $P$ if and only if $x y$ is an edge of $K$.

  (4) The piece $pyr(K_k)$ is a simplex if and only if $K_k$ is a tetrahedron, that is, has
  exactly one vertex $v$ besides $x$, $y$, $z$. The sides are the connected components of
  the graph of $P$ without $Sigma$ (@p2-prop-cut (2)); so all neighbours of $v$ in $K$ lie in
  ${x, y, z}$, and $v$ has degree $3$ with the neighbours $x$, $y$, $z$. If $x y$ is an edge
  of $K$, the face of $K$ at $v$ through $x$ and $y$ has the three pairwise adjacent
  vertices $v$, $x$, $y$ and is a triangle; if $x y$ is not an edge, that face is not a
  triangle. So $3 - nu$ is the number of triangles at $v$.

  Conversely let $v$ have degree $3$ with the neighbours $x$, $y$, $z$, and let $K$ be not a
  tetrahedron. Every two of $x$, $y$, $z$ lie in a face at $v$. Suppose that a face $R$
  contains $x$, $y$, $z$. A face at $v$ contains only two of the three neighbours of $v$,
  since an edge of $K$ with both ends in a face is an edge of the face; so $R$ is not the
  face $R_(x y)$ at $v$ through $x$ and $y$. The faces $R$ and $R_(x y)$ share $x$ and $y$,
  so $x y$ is an edge and $R_(x y)$ is the triangle $v x y$; likewise for $y z$ and $z x$.
  Then $R$ is a triangle, and $K$ has the four triangles $v x y$, $v y z$, $v z x$, $x y z$,
  which form a closed surface: $K$ is a tetrahedron. So ${x, y, z}$ is a triangular section.
  By the proof of @p2-lem-move-three the part of $K$ on the side of $v$ is the
  tetrahedron $v x y z$, so $v$ is the only vertex on its side.

  (5) follows from (3), (4) and @p2-lem-levels. (6) The polar of a pyramid is the pyramid over
  the polar, and two vertices of $K^*$ lie in a common face of $K^*$ if and only if the
  corresponding faces of $K$ share a vertex.
]

So for pyramids the theory of sections, cuts and gluings is the $3$-dimensional theory of
triangular sections, and by @p2-eq-pyr-level the level formula @p2-eq-level reads
$f_1(K) = f_1(K_1) + f_1(K_2) - 3 - nu$.

The elementary $4$-polytopes with at most one non-tetrahedral facet were described by Nevo,
Pineda-Villavicencio, Ugon and Yost [NPUY20, Thm 3.5] as unions, along tetrahedra, of
simplices and pyramids over the prime factors of the facet; the tetrahedra are pyramids over
missing triangles of the facet. These are the sections ${a, x, y, z}$ with $nu = 0$,
$m = 1$. New in @p2-thm-pyr-sections are the sections with $nu >= 1$, non-simplicial bases and
the polar.

#example[
  _The triangular prism._ Its six triangular sections are the neighbour triples of its six
  vertices. Each has $nu = 2$: of the three pairs of neighbours of a vertex, one is an edge
  of a triangle and two are diagonals of squares. So the pyramid over the triangular prism
  has six sections, all with $m = 3$ and a simplex piece; the other piece is the pyramid
  over the square pyramid, and @p2-eq-level reads $3 = 0 + 2 + 4 - 3$.

  _The cube._ Its triangular sections are the eight neighbour triples (@p2-fig-section), with
  $nu = 3$ and no triangle at the vertex: all sections of the pyramid over the cube are of
  flip kind.

  _The octahedron._ Every two vertices in a common face are adjacent, and all $3$-cycles of
  its graph are faces. So the octahedron has no triangular section, and the pyramid over it
  has no section; its polar, the pyramid over the cube, has eight.
] <p2-ex-pyr>

== Triangular sections and the incidence graph <p2-sec-incidence>

Let $I(K)$ be the vertex–face incidence graph of a $3$-polytope $K$: its nodes are the
vertices and the faces, and $I(K^*)$ is $I(K)$ with the two kinds of nodes exchanged. A
$6$-cycle of $I(K)$ is $zeta = (x, R_1, y, R_2, z, R_3)$ with $x, y in R_1$; $y, z in R_2$;
$z, x in R_3$, three different vertices and three different faces. It is _induced_, that is,
has no chord, if and only if $z in.not R_1$, $x in.not R_2$, $y in.not R_3$.

#lemma[
  Let $K$ be a $3$-polytope other than the tetrahedron.
  + A set ${x, y, z}$ is a triangular section of $K$ if and only if it is the set of the
    vertices of a $6$-cycle of $I(K)$ and $x$, $y$, $z$ lie in no common face; every such
    $6$-cycle is induced. Dually for three faces.
  + For every induced $6$-cycle $(x, R_1, y, R_2, z, R_3)$ of $I(K)$: ${x, y, z}$ is a
    triangular section of $K$, or ${R_1, R_2, R_3}$ is a triangular section of $K^*$, or
    both.
  + If an induced $6$-cycle is not a triangular section of $K$, then $x y z$ is a triangular
    face of $K$ and $R_1$, $R_2$, $R_3$ are the three faces adjacent to it. If it is not a
    triangular section of $K^*$, then $R_1$, $R_2$, $R_3$ are the three faces at a vertex
    $w$ of degree $3$, and $x$, $y$, $z$ are the neighbours of $w$.
] <p2-lem-six-cycles>

#proof[
  (1) is the definition: for a triangular section the three faces through the pairs are
  different, because none contains $x$, $y$, $z$; and a chord, say $z in R_1$, puts $x$,
  $y$, $z$ into $R_1$.

  (3) Let the cycle be induced and $x, y, z in R_0$ for a face $R_0$. Then $R_0 != R_i$. The
  faces $R_0$ and $R_1$ share $x$ and $y$, so $x y$ is an edge and $R_0$, $R_1$ are the two
  faces at it; likewise for $y z$, $R_2$ and $z x$, $R_3$. A polygon $R_0$ with three
  pairwise adjacent vertices is the triangle $x y z$. The second statement is the first for
  $K^*$: a vertex $w$ in $R_1$, $R_2$, $R_3$ is none of $x$, $y$, $z$; $R_1$ and $R_2$ share
  $w$ and $y$, so $w y$ is an edge; so $w$ is adjacent to $x$, $y$, $z$, and the faces at
  $w$ between these edges are $R_1$, $R_2$, $R_3$, so $w$ has degree $3$.

  (2) If both fail, then by (3) $x y z$ is a face and $w$ has degree $3$ with the neighbours
  $x$, $y$, $z$, and $R_1$ is the face at $w$ through $x$ and $y$, with the three pairwise
  adjacent vertices $w$, $x$, $y$, a triangle. So $K$ has the triangles $x y z$, $w x y$,
  $w y z$, $w z x$ and is a tetrahedron.
]

Every $3$-polytope has a vertex of degree $3$ or a triangular face, by Euler's formula. So,
by @p2-thm-pyr-sections (4), applied to $K$ or to $K^*$: for every $K$ other than the tetrahedron,
$pyr(K)$ or $pyr(K)^* = pyr(K^*)$ has a section. By (1) and (6) and @p2-lem-six-cycles the sections of both are read
off from one planar graph.

A node of degree $3$ of $I(K)$ is a vertex of degree $3$ or a triangular face. For such a
node $w$ with the neighbours $n_1$, $n_2$, $n_3$ let $Lk(w)$ be the $6$-cycle through $n_1$,
$n_2$, $n_3$ and the three other common neighbours of the pairs $n_i$, $n_j$. For a vertex
$w$ of degree $3$ these are the three faces at $w$ and the three neighbours of $w$; for a
triangular face they are its three vertices and the three adjacent faces.

== Section-irreducible pyramids <p2-sec-pyr-irreducible>

Call a $3$-polytope $K$ _section-irreducible_ if every triangular section of $K$ has a side
with exactly one vertex, at which no face is a triangle, and the same holds for $K^*$. By
@p2-thm-pyr-sections (5), (6), $pyr(K)$ is section-irreducible in the sense of @p2-def-kinds if
and only if $K$ is. Let $Irr$ be the class of the pyramids over the section-irreducible
$3$-polytopes other than the tetrahedron.

#proposition[
  A $3$-polytope $K$ other than the tetrahedron is section-irreducible if and only if
  + no vertex of degree $3$ of $K$ lies on a triangular face of $K$, that is, no two nodes
    of degree $3$ of $I(K)$ are adjacent, and
  + every induced $6$-cycle of $I(K)$ is $Lk(w)$ for a node $w$ of degree $3$.
  Both conditions are symmetric in $K$ and $K^*$.
] <p2-prop-irreducible>

#proof[
  Let (1), (2) hold and let ${x, y, z}$ be a triangular section of $K$, on the induced
  $6$-cycle $zeta$ (@p2-lem-six-cycles (1)). By (2), $zeta = Lk(w)$. The node $w$ is not a
  face, since the vertices of $Lk(w)$ for a triangular face $w$ lie in $w$, and $x$, $y$,
  $z$ lie in no common face. So $w$ is a vertex of degree $3$ with the neighbours $x$, $y$,
  $z$; it is the only vertex on its side (@p2-thm-pyr-sections (4)), and by (1) there is no
  triangle at $w$. The same holds for $K^*$, whose incidence graph is $I(K)$ and whose
  conditions (1), (2) are the same.

  Conversely let $K$ be section-irreducible. (1) Let $v$ be a vertex of degree $3$. Its
  neighbours $x$, $y$, $z$ are a triangular section (@p2-thm-pyr-sections (4)); $v$ is alone on
  its side, and the number of triangles at $v$ is $3 - nu$. By the definition, one side of
  this section is a single vertex without triangles. If this side is not that of $v$, its
  single vertex has $3 - nu = 0$ triangles by @p2-thm-pyr-sections (4); so $nu = 3$, and $v$ has
  none either. Dually, no triangular face of $K$ has a vertex of degree $3$; this is the
  same statement.

  (2) Let $zeta = (x, R_1, y, R_2, z, R_3)$ be an induced $6$-cycle. If ${x, y, z}$ is not a
  triangular section of $K$, then by @p2-lem-six-cycles (3) $zeta = Lk(R_0)$ for the triangular
  face $R_0 = x y z$. Otherwise one side of the section is a single vertex $v$ of degree $3$
  with the neighbours $x$, $y$, $z$ and without triangles; so $x y$ is not an edge, $R_1$ is
  the only face through $x$ and $y$, and it is the face at $v$ through $x$ and $y$; likewise
  for $R_2$, $R_3$. So $zeta = Lk(v)$.
]

#corollary[
  Let $K$ be a simplicial $3$-polytope other than the tetrahedron. Then $pyr(K)$ is
  section-irreducible if and only if the graph of $K$ is $4$-connected. In polar form: for a
  simple $3$-polytope $K$, $pyr(K)$ is section-irreducible if and only if the graph of $K^*$
  is $4$-connected.
] <p2-cor-four-connected>

#proof[
  In a simplicial $K$ two vertices lie in a common face if and only if they are adjacent, so
  the triangular sections are the $3$-cycles that are not faces, that is, the separating
  triangles; and a triangulation of the sphere with at least five vertices is $4$-connected
  if and only if it has none. Let $K$ be section-irreducible. A separating triangle would be
  a triangular section, with a single vertex of degree $3$ on one side, and this vertex lies
  on triangles, against (1) of @p2-prop-irreducible. So $K$ is $4$-connected.

  Conversely let $K$ be $4$-connected. Then all degrees are at least $4$ and $K$ has no
  triangular section. Let $R_1$, $R_2$, $R_3$ be a triangular section of $K^*$: faces with
  $w_1 in R_1 inter R_2$, $w_2 in R_2 inter R_3$, $w_3 in R_3 inter R_1$ and without a common
  vertex. So $w_1$, $w_2$, $w_3$ are different and pairwise adjacent, since each two lie in a
  triangle, and $w_1 w_2 w_3$ is a face. The face $R_1$ contains the edge $w_1 w_3$; if
  $R_1$ were the face $w_1 w_2 w_3$, then $w_2$ would lie in $R_1$, $R_2$ and $R_3$. So
  $R_1$, $R_2$, $R_3$ are the three faces adjacent to the face $w_1 w_2 w_3$. In $K^*$ this
  is the set of the neighbours of the vertex $w_1 w_2 w_3$, of degree $3$, which is alone on
  its side and at which there is no triangle, since $w_1$, $w_2$, $w_3$ have degree at least
  $4$ in $K$. So the condition of the definition holds for $K^*$ as well. The polar form is
  the statement for $K^*$, since the definition of section-irreducible is symmetric.
]

#example[
  The octahedron, the pentagonal bipyramid and all bipyramids over $n$-gons, $n >= 4$, are
  $4$-connected triangulations: a $3$-cycle contains an apex and two adjacent vertices of
  the $n$-gon, and is a face. So the pyramids over them, and over their polars, the cube and
  the prisms over $n$-gons, are section-irreducible. The triangular bipyramid and the square
  pyramid are not section-irreducible, by (1) of @p2-prop-irreducible.

  The $n$-gonal antiprism, $n >= 4$, is section-irreducible; it is neither simplicial nor
  simple. Its nodes of degree $3$ are the triangles, and its vertices have degree $4$, so (1) of @p2-prop-irreducible holds. For (2) let
  $(x, R_1, y, R_2, z, R_3)$ be an induced $6$-cycle. A face with vertices in both $n$-gons is a triangle. So a vertex of the top $n$-gon
  and one of the bottom $n$-gon that share a face are adjacent, and two vertices of the same
  $n$-gon that are not adjacent share only this $n$-gon. Suppose that $x$, $y$, $z$ are all in one $n$-gon. It is none of the $R_i$, since it contains the three vertices and the cycle is induced. So $x$, $y$, $z$
  are pairwise adjacent, which is impossible in an $n$-gon with $n >= 4$. So two of them, $x$ and $y$ say, are in one $n$-gon and
  $z$ is in the other, adjacent to both. The two neighbours of $z$ in the other $n$-gon are consecutive. So $x y z$ is a triangular
  face, $R_1$ is the $n$-gon that contains $x$ and $y$, and $R_2$, $R_3$ are the other faces at the edges $y z$
  and $z x$: the cycle is the link of the face $x y z$.

  For two octahedra glued along a triangle, with nine vertices, (1) holds and (2) fails. It
  is the first base for which (2) is needed: the section-irreducible $3$-polytopes with at
  most eight vertices are described by (1) alone (@p2-comp-irreducible).
] <p2-ex-irreducible>

#corollary[
  There are infinitely many section-irreducible types of elementary $4$-polytopes: the class
  $Irr$ contains the pyramids over all $4$-connected triangulations of the sphere, the
  bipyramids over $n$-gons, $n >= 4$, among them, and over their polars.
] <p2-cor-infinitely-many>

#proof[
  @p2-cor-four-connected and @p2-ex-irreducible.
]

So a decomposition theorem by sections needs an infinite class of indecomposable polytopes
of $3$-dimensional origin. For the members of $Irr$ the level cannot be lowered by cutting
along a section, in $P$ or $P^*$.

#proposition[
  Every pyramid over a $3$-polytope is cut, by finitely many cuts along reducing sections of
  the current polytope or of its polar, into simplices and members of $Irr$; all
  intermediate polytopes are pyramids. Equivalently, by @p2-thm-gluing: every pyramid is
  obtained from simplices and members of $Irr$ by formal gluings with the vertex condition
  that are not of flip kind, and polarity.
] <p2-prop-pyr-decomposition>

#proof[
  Induction on the level. If $pyr(K)$ is not a simplex and not section-irreducible, then
  $pyr(K)$ or $pyr(K^*) = pyr(K)^*$ has a reducing section; its pieces are pyramids or
  simplices (@p2-thm-pyr-sections (2)) of smaller level (@p2-lem-levels (1)).
]

For simplicial bases this is the lift, by the pyramid, of the classical decomposition of a
triangulation of the $2$-sphere along its separating triangles into $4$-connected
triangulations and tetrahedra, and it is contained in [NPUY20, Thm 3.5]. The cuts alternate
between the polytope and its polar; a cut of $P^*$ is not a cut of $P$.

== Removal moves of pyramids <p2-sec-pyr-moves>

A _step_ on a $3$-polytope $K$ other than the tetrahedron is the replacement of $K$ by
$conv(vert K without {v})$ for a vertex $v$ of degree $3$ (@p2-lem-move-three), or
the same in the polar at a triangular face; its number $q$ is the number of triangular faces
at $v$, respectively of vertices of degree $3$ of the triangle, and the number of edges
drops by $q$. A step with $q = 0$ is a $Delta$–$Y$ transformation of the graph. A step always
exists, as a vertex of degree $3$ or a triangular face exists.

#proposition[
  Let $K$ be a $3$-polytope other than the tetrahedron. The removal moves of $pyr(K)$ are
  exactly the pyramids over the steps on $K$, with the same $q$: a vertex $v$ of $K$ is
  simple in $pyr(K)$ if and only if $deg_K v = 3$, and then
  $conv(vert pyr(K) without {v}) = pyr(conv(vert K without {v}))$; the apex is not simple;
  the base is not a tetrahedron; and the moves of type II are the pyramids over the steps at
  triangular faces. Hence:
  + A flip class consists of pyramids only or of polytopes that are not pyramids only.
  + $pyr(K)$ is reduced to the simplex by removal moves if and only if $K$ is reduced to the
    tetrahedron by steps; all intermediate polytopes are pyramids.
  + $pyr(K)$ has only flips as removal moves if and only if no triangular face of $K$
    contains a vertex of degree $3$.
] <p2-prop-pyr-moves>

#proof[
  A vertex $v$ of $K$ lies in the base and in the pyramids over the faces of $K$ through
  $v$, so $phi(v) = 1 + deg_K v$. The apex lies in $f_2(K) >= 5$ facets. For a simple $v$ the
  facets through $v$ that are tetrahedra are the pyramids over the triangular faces at $v$,
  so $q$ is the same. The pyramid over a triangle $R$ of $K$ corresponds to the vertex $R$ of
  $K^*$, and $pyr(K)^* = pyr(K^*)$. This gives the description of the moves and (3). For (1)
  use @p2-lem-inverse (1): if $P'$ is a pyramid and $P$ is obtained from $P'$ by a flip, then
  $P$ is a pyramid. (2) is a restatement.
]

#remark[
  By @p2-prop-pyr-moves (2) the statement that every pyramid is reduced to the simplex by removal moves is the statement that every $3$-polytope other than the tetrahedron is
  transformed into the tetrahedron by finitely many steps, through $3$-polytopes. It
  does not follow from the existence of a step, since steps with $q = 0$ keep the number of edges
  and can be undone. It is the core of Steinitz' theorem in the form with $Delta$–$Y$ transformations (compare [Grü03, §13.1]). We prove a stronger statement in @p2-lem-rooted: the steps can be chosen away from a given triangular face. For all $3$-polytopes with at most eight vertices, and by polarity with
  at most eight faces, it was also checked by computer (@p2-comp-consequences).
] <p2-rem-steinitz>

#computation(name: [`code/part-2/check_pyramids.py` and `code/part-2/check_census.py`])[
  The census contains $301$ pyramids: all $1$, $2$, $7$, $34$, $257$ pyramids over the
  $3$-polytopes with $4, ..., 8$ vertices.
  + For the $300$ pyramids other than the simplex,
    the sections found in dimension $4$ agree with the $1566$ triangular sections of the bases
    computed in dimension $3$: the sets and $m = 1 + nu$ (@p2-thm-pyr-sections).
  + The incidence
    graphs of the $300$ bases have $8070$ induced $6$-cycles, and @p2-lem-six-cycles (2) holds for all of them. The bases
    that satisfy (1), (2) of @p2-prop-irreducible are those of the seven section-irreducible
    census types 7-12, 8-297, 9-3, 9-2852, 9-8414, 9-20196, 9-20409 (@p2-tab-irreducible). For
    at most eight vertices condition (1) alone gives the same seven bases.
  + Every $3$-polytope with at most eight
    vertices is reduced to the tetrahedron by steps, and exactly seven of them other than the tetrahedron have no step
    with $q >= 1$.
  + The census types all
    of whose removal moves are flips are the same seven types.
] <p2-comp-irreducible>

#figure(
  table(
    columns: 4,
    align: (center, center, center, left),
    table.header[type][$(f_0, f_3)$][$lev$][base $K$],
    [7-12], [$(7, 9)$], [$6$], [the octahedron],
    [9-3], [$(9, 7)$], [$6$], [the cube],
    [8-297], [$(8, 11)$], [$9$], [the pentagonal bipyramid],
    [9-2852], [$(9, 11)$], [$10$], [the square antiprism],
    [9-8414], [$(9, 12)$], [$11$], [$f(K) = (8, 17, 11)$: ten triangles and one square; vertex degrees $4^6 5^2$],
    [9-20196], [$(9, 13)$], [$12$], [the hexagonal bipyramid],
    [9-20409], [$(9, 13)$], [$12$], [the other $4$-connected triangulation with eight vertices, with vertex degrees $4^4 5^4$],
  ),
  caption: [The seven section-irreducible census types. All are pyramids. The types 7-12 and
    9-3 are polar to each other, and the polars of the other five have $11$ to $13$ vertices;
    so these are six types up to polarity and twelve types with polars.],
) <p2-tab-irreducible>

== The hypersimplex <p2-sec-delta>

Let $hyp = conv{vb(e)_i + vb(e)_j : 1 <= i < j <= 5}$, a $4$-polytope in the hyperplane
$x_1 + ... + x_5 = 2$ of $bb(R)^5$. Its vertices are the ten $2$-subsets $i j$ of
${1, ..., 5}$. Its facets are $O_k = {x_k = 0}$, with the six pairs that avoid $k$, an
octahedron, and $T_k = {x_k = 1}$, with the four pairs that contain $k$, a tetrahedron,
$k = 1, ..., 5$. So $f_0 = f_3 = 10$ and the level is $10$; the $f$-vector is $(10, 30, 30, 10)$. The hypersimplex is elementary (@p1-ex-elem).
It is $2$-simplicial, since its facets are simplicial, and $2$-simple, since its vertex
figures are triangular prisms, which are simple.

#theorem[
  + $hyp$ is not a pyramid, and its polar is not a pyramid.
  + $hyp$ has no section.
  + $hyp^*$ has exactly five sections, $Sigma_i = {O_k : k != i}$ for $i = 1, ..., 5$. Each
    is of flip kind: one piece is a simplex and $m = 4$.
  So $hyp$ and its polar are section-irreducible and are not pyramids.
] <p2-thm-hypersimplex>

#proof[
  (1) Every vertex lies in five of the ten facets, and every facet has at most six of the
  ten vertices.

  (2) Read the vertices as the edges of the complete graph $K_5$ on the nodes $1, ..., 5$.
  Three vertices lie in a common facet if and only if the three edges have a common end
  (a facet $T_k$) or miss a common node (a facet $O_k$). Let $Sigma$ be a set of four edges
  such that every three of them are of this kind and the four are not. Then the four edges
  cover all five nodes, since otherwise $Sigma subset O_k$, and they are not a star, since
  otherwise $Sigma = T_k$. The graphs with four edges on five nodes without isolated node
  are: the star $K_(1, 4)$; the path with five nodes; the tree with the degrees
  $3, 2, 1, 1, 1$; and the triangle with a disjoint edge. Indeed, a forest with four edges
  on five nodes is a tree, and the trees with five nodes are these three; otherwise the
  graph has a cycle, and then it has two components, with three and with two nodes. In the
  path remove the second edge; in the tree with centre $c$ and path $c$–$d$–$e$ remove the
  edge $c d$; in the triangle with a disjoint edge remove an edge of the triangle
  (@p2-fig-hypersimplex (b)). In each case the three remaining edges cover all five nodes and
  have no common end, so they lie in no common facet. So there is no section.

  (3) The vertices of the polar are the ten facets of $hyp$, and a set of them lies in a
  common facet of the polar if and only if the facets have a common vertex. The set
  ${O_k : k in A} union {T_i : i in B}$ has a common vertex if and only if there is a pair
  that contains $B$ and is disjoint from $A$, that is, if and only if $A inter B = emptyset$,
  $abs(B) <= 2$ and $abs(A) <= 3$. Let $Sigma$ be a section of the polar, with index sets $A$,
  $B$, $abs(A) + abs(B) = 4$. If $abs(B) >= 3$, three of the $T_i$ have no common vertex. If
  $i in A inter B$, a triple that contains $T_i$ and $O_i$ has no common vertex. If
  $A inter B = emptyset$ and $1 <= abs(B) <= 2$, then $abs(A) <= 3$ and the four have a common
  vertex. Hence $B = emptyset$ and $abs(A) = 4$. These five sets are sections: every three of
  the $O_k$ have a common vertex, and four of them have none.

  For $Sigma_i$: the tetrahedron $T_i$ is adjacent exactly to the four octahedra $O_k$,
  $k != i$, since its triangle ${i j, i k, i l}$ lies in $O_n$, where
  ${i, j, k, l, n} = {1, ..., 5}$. So in the polar, $T_i$ is a simple vertex with the
  neighbours $Sigma_i$; it is alone on its side of $Sigma_i$, and its piece is a simplex
  (@p2-prop-cut, @p2-lem-inverse (2)). Three octahedra $O_a$, $O_b$, $O_c$ with $a, b, c != i$ have
  exactly one common vertex, the pair ${i, n}$ with $n$ the fifth index. A $2$-face of the
  polar with these three vertices would need an edge of $hyp$ in the three facets. So no
  triangle of $Sigma_i$ is a $2$-face, and $m = 4$.
]

#fig-hypersimplex() <p2-fig-hypersimplex>

#remark[
  (1) Part (2) can also be read off from @p2-thm-char. The $2$-faces of $hyp$ are triangles,
  so two vertices are related if and only if they are adjacent, that is, if and only if the
  two edges of $K_5$ have a common end; the graph $Rel(hyp)$ is the line graph of $K_5$
  (@p2-fig-hypersimplex (a)). Four pairwise intersecting edges of $K_5$ form a star, because
  three pairwise intersecting edges are a star or a triangle and no fourth edge meets all
  three edges of a triangle. So the sets of four pairwise related vertices are the facets
  $T_k$, and by @p2-thm-char there is no section.

  (2) That $m = 4$ in part (3) also follows from @p2-lem-levels (2): the four facets of
  $hyp^*$ through the vertex $T_i$ are polar to the vertex figures of $hyp$ at the four
  vertices of $T_i$, which are triangular prisms; so they are bipyramids over triangles,
  none of them is a tetrahedron, and the removal move at $T_i$ has $q = 0$.
] <p2-rem-hypersimplex>
