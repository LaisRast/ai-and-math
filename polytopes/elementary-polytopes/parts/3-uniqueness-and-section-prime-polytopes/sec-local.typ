#import "notation.typ": *
#import "fig-link.typ": fig-link

= Local criteria for sections <p3-sec-local>

In this section we give local conditions under which an elementary $4$-polytope has a
section. That $P$ or $P^*$ has a section at all, if $P$ is not a simplex, is @p2-cor-S. The local criteria
are of interest for three reasons: their proofs are shorter and do not need the classification; they say where a section is, namely
through a given vertex or a given pair of vertices; and they work with all facets instead of a triangulation chosen to
have the maximal number of cells. The method is the comparison
of the stars of two vertices. It is related to Kalai's direct proof that a simplicial polytope with $g_2 = 0$
is stacked [Kal87, §9]: there the star of a vertex, and the union of the stars of the vertices of a path, are rigid, and as
the edges are independent, such a set contains every edge between two of its vertices. Here we count the
bars that two stars have in common.

== Stars <p3-sec-stars>

#lemma[
  Let $P$ be an elementary $4$-polytope, $Fw$ a framework of Kalai, $W$ a set of vertices, and
  $b(W)$ the number of bars of $Fw$ with both ends in $W$. Then $b(W) <= 4 abs(W) - 10$ if $W$
  affinely spans $bb(R)^4$, and $b(W) <= 3 abs(W) - 6$ if $W$ spans a hyperplane. If $W$ spans
  $bb(R)^4$ and $b(W) = 4 abs(W) - 10$, the bars in $W$ form an infinitesimally rigid
  framework.
] <p3-lem-laman>

#proof[
  The rank of the rigidity matrix of any framework on $W$ is at most $4 abs(W) - 10$,
  respectively $3 abs(W) - 6$, and independent bars have rank $b(W)$.
]

For example, for two facets with $n_1$ and $n_2$ vertices that share a $2$-face with $k$
vertices, at most $n_1 + n_2 - 2 k - 1$ bars join $F_1 without F_2$ to $F_2 without F_1$: the
union of the two facets spans $bb(R)^4$ and carries $3 n_1 - 6$ and $3 n_2 - 6$ bars in the
facets, of which $2 k - 3$ are common.

For a vertex $v$ let $W_v$ be the set of the vertices of the facets through $v$, the _star_
of $v$, let $b("St" v)$ be the number of bars of a framework $Fw$ that lie in a facet through
$v$, and
$ delta(v) = sum_(F in.rev v) abs(vert F without W^2_v) , $
the sum over the facets through $v$ of the number of vertices of $F$ that lie on no
$2$-face of $F$ through $v$. (A vertex of $F$ on a $2$-face $R$ through $v$ with
$R subset.not F$ lies on the face $F inter R$, an edge at $v$, which lies on a $2$-face of $F$
through $v$.)

#lemma(name: [the star of a vertex])[
  + For every $4$-polytope, every vertex $v$ and every framework $Fw$ of Kalai:
    $b("St" v) = 4 abs(W_v) - 10 - delta(v)$.
  + Let $P$ be elementary. Each of the $delta(v)$ vertices of the star outside $W^2_v$ can
    move, to first order, normally to its facet, and these motions span the infinitesimal
    motions of the bars of the star modulo the trivial ones. So the star has exactly
    $delta(v)$ infinitesimal degrees of freedom, and it is infinitesimally rigid if and only
    if $delta(v) = 0$.
] <p3-lem-star>

#proof[
  (1) Let $phi = phi(v)$, and let $phi_2$ be the number of $2$-faces through $v$, so
  $deg v - phi_2 + phi = 2$ by Euler's formula for the vertex figure. Two facets through $v$
  meet in a face through $v$. A vertex $x != v$ of the star lies in a unique smallest face
  through $v$: a facet, a $2$-face or an edge. So
  $ abs(W_v) = sum_F f_0(F) - sum_R f_0(R) + 2 deg v - 1 , $
  with the sums over the facets $F$ and the $2$-faces $R$ through $v$: a vertex whose
  smallest face is a facet is counted once; one whose smallest face is a $2$-face is counted
  $2 - 1$ times; the other end of an edge $e$ at $v$ is counted $r_e - r_e + 1$ times; and
  $v$ is counted $phi - phi_2 + deg v - 1 = 1$ times. In the same way a bar of the star
  lies, together with $v$, in a unique smallest face through $v$, and a framework of Kalai
  has $3 f_0(F) - 6$ bars in a facet, $2 f_0(R) - 3$ in a $2$-face and $1$ in an edge:
  $ b("St" v) = sum_F (3 f_0(F) - 6) - sum_R (2 f_0(R) - 3) + deg v . $
  Hence, with $phi_2 = deg v + phi - 2$ and since every $2$-face through $v$ lies in two
  facets through $v$,
  $ 4 abs(W_v) - 10 - b("St" v) &= sum_F f_0(F) - 2 sum_R f_0(R) + 3 phi + 4 deg v - 8 \
    &= sum_F ( f_0(F) - sum_(R subset F, R in.rev v) f_0(R) + 3 ) + 4 deg v - 8 . $
  Let $deg_F v$ be the degree of $v$ in $F$, which is the number of the $2$-faces of $F$
  through $v$. These $2$-faces contain $1 + sum_(R subset F, R in.rev v) (f_0(R) - 2)$
  vertices, since the $deg_F v$ neighbours of $v$ in $F$ are counted twice in
  $sum (f_0(R) - 1)$. So the bracket is $abs(vert F without W^2_v) + 4 - 2 deg_F v$, and
  $sum_F (4 - 2 deg_F v) = 4 phi - 4 phi_2 = 8 - 4 deg v$. This gives (1).

  (2) For elementary $P$ the bars are independent (@p1-thm-rigid), and $W_v$ spans $bb(R)^4$; so
  $4 abs(W_v) - 10 - b("St" v) = delta(v)$ is the dimension of the space of the
  infinitesimal motions of the bars of the star modulo the trivial ones. A vertex $x$ of $F$
  outside $W^2_v$ lies in no other facet through $v$, since otherwise it lies on a face
  through $v$ of dimension at most $2$; so all bars of the star at $x$ lie in $F$, and a
  velocity at $x$ alone, normal to $aff F$, is orthogonal to the rows of all bars of the
  star. These $delta(v)$ motions are independent modulo trivial motions, because they vanish
  on $W^2_v$, which spans $bb(R)^4$.
]

So for a general elementary polytope only the core $W^2_v$ of the star is rigid
(@p2-prop-cores), the core is "induced" only in the sense of @p2-thm-cores-elem, and inside a
facet through $v$ nothing is forced, because a facet is an arbitrary $3$-polytope. The
comparison of two stars goes through where the stars are cones.

Call a vertex $v$ _of Kalai type_ if every facet through $v$ has exactly three $2$-faces
through $v$ and these are triangles; equivalently, the vertex figure of $v$ is simplicial and
the $2$-faces at $v$ are triangles. Then the cone framework $Kv_v$ of @p2-lem-cone is unique,
it consists of edges of $P$, namely the edges at $v$ and the edges $a b$ for the $2$-faces
$v a b$, and it has $4 abs(N[v]) - 10$ bars. A facet through $v$ may have further vertices.
In a simplicial polytope every vertex is of Kalai type, and so is every vertex all of whose
facets are tetrahedra.

#theorem(name: [two adjacent vertices of Kalai type])[
  Let $P$ be an elementary $4$-polytope other than the simplex and $u v$ an edge whose two
  ends are of Kalai type. Let $r = r_(u v)$.
  + The common neighbours of $u$ and $v$ are exactly the $r$ vertices $w_1, ..., w_r$, in
    cyclic order, of the $2$-faces $u v w_i$.
  + Exactly $r - 3$ pairs ${w_i, w_j}$ are such that ${u, v, w_i, w_j}$ is a missing
    tetrahedron of $P$, that is, a section with $m = 0$. In particular, if $r >= 4$, then $P$
    is a connected sum along a tetrahedron through $u$ and $v$.
  + If $r = 3$, the three facets through $u v$ are tetrahedra, and ${u, w_1, w_2, w_3}$ or
    ${v, w_1, w_2, w_3}$ is a section with $m <= 1$.
  So in all cases $P$ has a section with $m <= 1$ through $u$ or $v$.
] <p3-thm-kalai-type>

#proof[
  (1) Let $w$ be a common neighbour of $u$ and $v$. Then $u$ and $w$ are related vertices of
  $W^2_v$, so a facet contains $v$, $u$, $w$ (@p2-thm-cores-elem). In this facet $v$ has degree
  $3$ and all $2$-faces at $v$ are triangles, so $v u w$ is a $2$-face. Conversely the
  $2$-faces through $u v$ are triangles $u v w$.

  (2) Let $F_i$ be the facet through $u v$ that contains $w_i$ and $w_(i+1)$, with indices
  modulo $r$. The points $vb(u)$, $vb(v)$, $vb(w)_1$, $vb(w)_2$ are affinely independent and
  lie in $N[u] inter N[v]$. The frameworks $Kv_u$ and $Kv_v$ are infinitesimally rigid
  (@p2-lem-cone), so their union is infinitesimally rigid, by the argument of Step 4 of the
  proof of @p2-prop-cores, and it is independent, because it consists of edges of $P$ and
  $g_2 = 0$. It has $deg u + deg v - r$ joints, since $N[u] inter N[v]$ consists of $u$, $v$
  and the $r$ common neighbours. So, with $b_0$ the number of common bars,
  $ (4 deg u - 6) + (4 deg v - 6) - b_0 = 4 (deg u + deg v - r) - 10 , quad
    "that is," quad b_0 = 4 r - 2 . $
  The common bars are $u v$, the $2 r$ bars $u w_i$ and $v w_i$, and the bars $x y$ with
  $x, y in.not {u, v}$ for which $u x y$ and $v x y$ are $2$-faces; then $x$, $y$ are common
  neighbours. So exactly $2 r - 3$ pairs ${w_i, w_j}$ have the property
  $ u w_i w_j "and" v w_i w_j "are" 2"-faces." $ <p3-eq-star-one>
  In $F_i$ the vertex $u$ has degree $3$ with the neighbours $v$, $w_i$, $w_(i+1)$ and the
  $2$-faces $u v w_i$, $u v w_(i+1)$, $u w_i w_(i+1)$; the same holds for $v$. So for
  $r >= 4$ the $r$ consecutive pairs have @p3-eq-star-one, and exactly $r - 3$ non-consecutive
  pairs have it; for $r = 3$ the three pairs have it. For a pair with @p3-eq-star-one all four
  triangles of $Sigma = {u, v, w_i, w_j}$ are $2$-faces. A facet that contains $Sigma$
  contains $u v$, so it is some $F_k$, in which $u$ has only the neighbours $v$, $w_k$,
  $w_(k+1)$; so the pair is consecutive. Hence for a non-consecutive pair with @p3-eq-star-one,
  $Sigma$ is a section with $m = 0$ (@p2-prop-cut (4)); and a missing tetrahedron
  ${u, v, w_i, w_j}$ has @p3-eq-star-one and is not consecutive.

  (3) Let $r = 3$. The facet $F_i$ contains the four triangles on $u$, $v$, $w_i$,
  $w_(i+1)$, a closed surface, so $F_i$ is this tetrahedron. The vertices $w_1$, $w_2$,
  $w_3$ are pairwise adjacent, and the triangles $u w_i w_j$ and $v w_i w_j$ are $2$-faces.
  Let $Sigma_u = {u, w_1, w_2, w_3}$ and $Sigma_v = {v, w_1, w_2, w_3}$.

  If $w_1 w_2 w_3$ is a $2$-face: all four triangles of $Sigma_u$ are $2$-faces, so
  $Sigma_u$ spans a facet or is a section with $m = 0$ (@p2-prop-cut (4)); the same holds for
  $Sigma_v$. If both span facets, the five tetrahedra on $u$, $v$, $w_1$, $w_2$, $w_3$ form a
  closed $3$-manifold in $partial P$, and $P$ is the simplex.

  If $w_1 w_2 w_3$ is not a $2$-face: $Sigma_u$ and $Sigma_v$ are $4$-cliques of the graph.
  If $Sigma_u$ lies in a facet $G$ and $Sigma_v$ in a facet $G'$, then $G != G'$, since a
  facet through $u$ and $v$ is some $F_k$ and contains only two of the $w_i$, and
  $G inter G'$ contains $w_1$, $w_2$, $w_3$, so it is a $2$-face with three pairwise
  adjacent vertices, the triangle $w_1 w_2 w_3$: a contradiction. So $Sigma_u$ or $Sigma_v$
  lies in no facet and is a section by @p2-thm-char, with $m = 1$.
]

For example, in the bipyramid over the tetrahedron (@p2-ex-bipyramid): for an edge from an apex
to the base, $r = 3$ and the missing tetrahedron is the base; for an edge of the base,
$r = 4$ and there is one missing tetrahedron. In polar form: call a facet _of Kalai type_ if
it is a simple $3$-polytope all of whose edges lie in exactly three facets of $P$; two such
facets with a common $2$-face give a section with $m <= 1$ of $P^*$. The theorem does not
give a section in general, since an edge with two ends of Kalai type need not exist:
neither the pyramid over the cube nor its polar, the pyramid over the octahedron, has one.
The pyramid over the cube has no vertex of Kalai type at all; its facet, the cube, is of
Kalai type in the polar sense, as the apex of the pyramid over the octahedron is a vertex
of Kalai type.

== Triangulations with at most one interior edge <p3-sec-few-interior>

We return to the triangulations of $partial P$ of @p2-sec-triangulations and use two theorems
on simplicial spheres. A homology sphere is _prime_ if it has no missing facet; for a
simplicial $3$-sphere this is a missing tetrahedron.

#known("Theorem", [lower bound theorem with equality; Nevo and Novinsky [NN11, Thm 1.1, Thm 1.3], where (1) is attributed to Barnette [Bar73] and Kalai [Kal87]])[
  + For $d >= 4$, a homology $(d - 1)$-manifold $Delta$ has $g_2(Delta) >= 0$, with equality
    if and only if $Delta$ is the boundary complex of a stacked $d$-polytope.
  + Let $d >= 4$ and let $Delta$ be a prime homology $(d - 1)$-sphere with
    $g_2(Delta) = 1$. Then $Delta$ is the join of the boundary complexes of two simplices
    whose dimensions add up to $d$, each of dimension at least $2$, or the join of the
    boundary of a polygon and the boundary of a $(d - 2)$-simplex. For $d = 4$: $Delta$ is
    the join of a cycle of length $k >= 3$ and the boundary of a triangle.
] <p3-thm-lbt>

A geometric triangulation of $partial P$ is a simplicial $3$-sphere, so both statements apply
to it; polytopality of the triangulation is not needed.

#theorem(name: [triangulations without interior edges])[
  For an elementary $4$-polytope $P$ other than the simplex the following are equivalent:
  + $partial P$ has a triangulation without new vertices and without interior edges;
  + $P$ is obtained from the simplex by $f_0 - 5$ gluings of a simplex along a tetrahedral
    facet, with sets of merged triangles for which the vertex condition holds; equivalently, $P$ is reduced to the simplex by
    removal moves of type I alone.
  In this case the $f_0 - 5$ missing tetrahedra of the triangulation are sections of $P$.
] <p3-thm-no-interior>

#proof[
  The two forms of (2) are equivalent by @p2-lem-levels (2) and @p2-thm-gluing (1).

  (1) implies (2). By @p2-prop-g2-triang, $Tr$ is a simplicial $3$-sphere with $g_2 = 0$, so the
  boundary complex of a stacked $4$-polytope (@p3-thm-lbt (1)). If $f_0 > 5$, it has a vertex
  $s$ of degree $4$ whose neighbours form a missing tetrahedron $Sigma$, and $Sigma$ is a
  section of $P$ (@p2-prop-triang (1)). The neighbours of $s$ in the graph of $P$ are
  neighbours in $Tr$, so $s$ has degree $4$ in $P$ and is a simple vertex of $P$; it is alone
  on its side of $Sigma$, and its piece is a simplex (@p2-prop-cut, @p2-lem-inverse (2)). The
  other piece $Q$ has the triangulation that consists of the simplices of $Tr$ that do not
  contain $s$ and of $conv Sigma$. Its edges are edges of $Tr$, so each of them is an edge of
  $P$ or a diagonal of a $2$-face of $P$, and lies in a face of $P$ of dimension at most
  $2$. Such a segment does not meet the relative interior of a facet of $P$; a facet of $Q$
  is $conv Sigma$, a facet of $P$, or a part of a cut facet of $P$, and the relative
  interior of a part lies in the relative interior of the facet of $P$; the edges in
  $conv Sigma$ are its six edges. So this triangulation of $partial Q$ has no interior edge,
  $Q$ is elementary (@p2-prop-cut), and induction on $f_0$ gives (2); if $Q$ is a simplex, we
  are done.

  (2) implies (1). Let $P$ be the union of $Q$ and a simplex with the common tetrahedron
  $conv Sigma$, where the simplex has the vertex $s$ outside $Sigma$, and let $Tr_Q$ be a
  triangulation of $partial Q$ without interior edges; for the simplex take its boundary.
  Let $Tr$ consist of the simplices of $Tr_Q$ other than $conv Sigma$ and of the simplices
  $conv(tau union {s})$ for the triangles $tau$ of $Sigma$, with their faces; it is a
  triangulation of $partial P$. The edges $s x$, $x in Sigma$, are edges of $P$
  (@p2-lem-levels (2)). An edge of $Tr_Q$ is an edge of $Q$ or a diagonal of a $2$-face of $Q$;
  the edges of $Q$ are edges of $P$ or pairs of $Sigma$, which are related in $P$
  (@p2-lem-related); the $2$-faces of $Q$ are $2$-faces of $P$, parts of $2$-faces of $P$ cut
  along a diagonal, or triangles of $Sigma$. So every edge of $Tr$ is a related pair of $P$,
  lies in a $2$-face of $P$, and is not interior. The $f_0 - 5$ missing tetrahedra are
  sections by @p2-prop-triang (1).
]

For simplicial $P$ this is the classical statement that $g_2 = 0$ if and only if $P$ is
stacked, with the missing tetrahedra of a stacked sphere. The method is this: sections of
$P$ come from the theory of simplicial spheres, applied to triangulations of $partial P$,
and the price is the number of interior edges. The next step is the case of one interior edge.

_What is known._ Bayer calls a triangulation without new vertices _shallow_ if every simplex $sigma$ of it lies in a face of $P$ of dimension at most $2 dim sigma$ ([Bay93], in the form given in [Bay05, Def. 3]). For a triangulation of $partial P$ this is a condition on the edges only, and it says that there is no interior edge. So the triangulations
in @p3-thm-no-interior (1) are the shallow ones. By a theorem of Bayer the $h$-vector of a shallow triangulation of $partial P$ is the toric $h$-vector of $P$ [Bay05, Thm 1.1], which contains @p2-prop-g2-triang for triangulations without interior edges. We did not find the equivalence with (2) in these papers, but we read only the second one.

#theorem(name: [one interior edge])[
  Let $P$ be an elementary $4$-polytope other than the simplex, and suppose that
  $partial P$ has a triangulation $Tr$ without new vertices and with at most one interior
  edge. Then $P$ has a section, or $P$ is a pyramid over a $3$-polytope that is the union of
  $k >= 4$ tetrahedra around a common edge. In the second case $P$ or $P^*$ has a section.
] <p3-thm-one-interior>

#proof[
  If $iota(Tr) = 0$, use @p3-thm-no-interior. Let $iota(Tr) = 1$, let $e$ be the interior edge
  and $F_0$ the facet whose relative interior it meets. Then $g_2(Tr) = 1$
  (@p2-prop-g2-triang). If $Tr$ has a missing tetrahedron, it is a section (@p2-prop-triang).
  Otherwise $Tr$ is prime, and $Tr$ is the join of a cycle $zeta$ with the vertices
  $z_1, ..., z_k$, in this order, and the boundary of a triangle $a b c$ (@p3-thm-lbt (2)); its
  tetrahedra are $z_i z_(i+1) x y$ with $x, y in {a, b, c}$. By @p2-lem-triang, $Tr_(F_0)$ is the
  full subcomplex on $vert F_0 != vert P$; it is a triangulated $3$-ball, pure and strongly
  connected, with exactly one interior edge, and it contains the tetrahedra around $e$: a
  tetrahedron through $e$ lies in a facet, which contains a relative interior point of $F_0$
  and so is $F_0$. The edges of $Tr$ are of three kinds: $x y$, $z_i z_(i+1)$, $x z_i$.

  _The case $e = a b$_ (or $b c$, $c a$), $k >= 4$. The link of $a b$ is $zeta$, so
  $vert F_0$ contains $a$, $b$ and all $z_i$, hence $c in.not vert F_0$, and $Tr_(F_0)$
  consists of the $k$ tetrahedra $a b z_i z_(i+1)$. All other tetrahedra contain $c$, so
  every facet other than $F_0$ contains $c$: $P$ is the pyramid over $F_0$ with apex $c$.

  _The case $e = z_1 z_2$._ The link is the triangle $a b c$, so
  $vert F_0 = {a, b, c} union V'$ with $z_1, z_2 in V'$ and $V'$ a proper subset of the
  vertices of $zeta$, and the full subcomplex is the join of the boundary of $a b c$ and the
  subgraph of $zeta$ induced on $V'$, a ball only if this subgraph is a path
  $z_1, ..., z_j$, after renumbering; then all $j - 1$ edges of the path are interior, since
  each has the whole triangle $a b c$ as its link; so $j = 2$, and $F_0$ is the union of the
  three tetrahedra $z_1 z_2 x y$. This is a bipyramid over the triangle $a b c$: $a b c$
  does not lie in a $2$-face of $F_0$, because $z_1 z_2$ is interior; the line through
  $z_1$, $z_2$ meets the plane of $a b c$ in a point of the triangle, since $a$, $b$, $c$ is
  the link of $z_1 z_2$, and between $z_1$ and $z_2$, since the five points are in convex
  position. Replace the three tetrahedra by $z_1 a b c$ and $z_2 a b c$: this is a
  triangulation of $partial P$ without interior edge, as the new triangle $a b c$ has its
  edges on $partial F_0$, and @p3-thm-no-interior gives a section, since $f_0 = k + 3 >= 6$.
  For $k = 3$ the case $e = a b$ is this case with the roles of the two triangles exchanged.

  _The case $e = a z_1$_ (or any $x z_i$). The link is the $4$-cycle $z_k$, $b$, $z_2$, $c$.
  For $k = 3$ this gives $vert F_0 = vert P$, which is impossible. For $k >= 4$,
  $vert F_0$ contains the path $z_k$, $z_1$, $z_2$ and $a$, $b$, $c$; the links of the
  edges $z_k z_1$ and $z_1 z_2$ in the full subcomplex are the whole triangle $a b c$, so
  both are interior: impossible.

  In the second case of the theorem the base is not a tetrahedron, so $P$ or $P^*$ has a
  section by @p2-thm-pyr-sections (4), applied to the base and to its polar.
]

The same could be tried for two interior edges with the classification of the simplicial
spheres with $g_2 = 2$ [Zhe18]; we have not done this.

== Local triangulations <p3-sec-local-triang>

From here on $P$ is an elementary $4$-polytope unless said otherwise. A _stacked
triangulation_ of a $3$-polytope $G$ is a triangulation without new vertices in which every
edge lies in $partial G$. A _stacked $2$-sphere_ is a triangulated $2$-sphere that is reduced
to the boundary of a tetrahedron by successively removing a vertex of degree $3$ and
inserting the triangle of its neighbours. A _local triangulation_ at a set $cal(G)$ of facets
is a choice of triangulations of the $2$-faces of the facets in $cal(G)$, without new
vertices, and of stacked triangulations $Tr_G$, $G in cal(G)$, that induce them. We extend
the triangulations of the $2$-faces by arbitrary triangulations of the other $2$-faces of
$P$ to a framework $Fw$ of Kalai. Then:

- every edge of every $Tr_G$ is a bar of $Fw$: it lies in $partial G$, so in a $2$-face of
  $G$, and is an edge of the triangulation of that $2$-face or an edge of $G$;
- the $Tr_G$ agree on common faces, since a common face has dimension at most $2$ and
  carries the chosen triangulation; so their union is a simplicial complex;
- a bar of $Fw$ with both ends in a facet $G in cal(G)$ is an edge of $Tr_G$. (If the bar
  is an edge of $P$, it is an edge of $G$. If it is a diagonal of a $2$-face $R$, the
  segment lies in $G$ and passes through the relative interior of $R$, so $R subset G$, and
  the diagonal belongs to the triangulation of $R$, which $Tr_G$ induces.)

A tetrahedral facet has the stacked triangulation that consists of itself.

#lemma(name: [stacked triangulations of $3$-polytopes])[
  Let $G$ be a $3$-polytope with $n >= 5$ vertices and a triangulation of its $2$-faces; let
  $Tr_(partial G)$ be the resulting triangulated $2$-sphere $partial G$.
  + Let $w$ be a vertex of degree $3$ of $Tr_(partial G)$ with the neighbours $a$, $b$, $c$.
    Then $w$, $a$, $b$, $c$ are affinely independent, the plane through $a$, $b$, $c$ meets
    $G$ in the triangle $a b c$, the part of $G$ on the side of $w$ is the tetrahedron
    $w a b c$, and the other part is $G' = conv(vert G without {w})$, whose boundary is
    triangulated by $Tr_(partial G)$ with $w$ removed and $a b c$ inserted. For every stacked
    triangulation $Tr_G$ that induces $Tr_(partial G)$, the tetrahedron $w a b c$ belongs to
    $Tr_G$.
  + A stacked triangulation $Tr_G$ that induces $Tr_(partial G)$ exists if and only if
    $Tr_(partial G)$ is a stacked $2$-sphere. Then $Tr_G$ is unique and has $n - 3$
    tetrahedra.
  + In a stacked triangulation $Tr_G$ every four pairwise adjacent vertices are the vertices
    of a tetrahedron of $Tr_G$.
  + If $G$ is a pyramid over a polygon, every triangulation of its $2$-faces is a stacked
    $2$-sphere. The same holds for the bipyramid over a triangle and for stacked simplicial
    $3$-polytopes. If a vertex $v$ of $G$ lies on a common $2$-face with every other vertex
    of $G$, then for every triangulation of the $2$-faces in which the $2$-faces through $v$
    are triangulated by the diagonals at $v$, the cone from $v$ is a stacked triangulation.
] <p3-lem-stacked>

#proof[
  (1) The three triangles $w a b$, $w b c$, $w c a$ of $Tr_(partial G)$ are a neighbourhood
  of $w$ in $partial G$. If $w$, $a$, $b$, $c$ were coplanar, this neighbourhood would be
  flat and $w$ would not be a vertex of $G$. The points $a$, $b$, $c$ do not lie in a common
  $2$-face: they are pairwise joined by edges of $Tr_(partial G)$, three pairwise joined
  vertices of a triangulated polygon span a triangle of it, so $a b c$ would be a triangle
  of $Tr_(partial G)$, and $Tr_(partial G)$, which then contains the closed surface on $w$,
  $a$, $b$, $c$, would be the boundary of a tetrahedron, against $n >= 5$. So the plane $H$
  through $a$, $b$, $c$ meets the interior of $G$, since otherwise $H inter G$ is a face of
  $G$ through $a$, $b$, $c$, and $H inter G$ is a convex polygon whose boundary
  $H inter partial G$ contains the closed curve $a b c$, which consists of edges of
  $Tr_(partial G)$; so $H inter G$ is the triangle $a b c$ and $H inter partial G$ is this
  curve. The curve cuts $partial G$ into the open disc of the three triangles at $w$ and a
  second open disc; each is connected and disjoint from $H$, so each lies strictly on one
  side of $H$, and they lie on different sides, because $H$ meets the interior of $G$. So
  the part of $G$ on the side of $w$ is a convex body with the boundary
  $w a b union w b c union w c a union a b c$, the tetrahedron $w a b c$; the other part is
  convex with the vertices $vert G without {w}$, so it is $G'$, and its boundary is the
  second disc with $a b c$.

  Let $Tr_G$ be a stacked triangulation that induces $Tr_(partial G)$. The link of $w$ in
  $Tr_G$ is a triangulated disc whose boundary is the link of $w$ in $Tr_(partial G)$, the
  cycle $a b c$. Every edge of $Tr_G$ lies in $partial G$ and is an edge of
  $Tr_(partial G)$, so the vertices of this disc are neighbours of $w$ in
  $Tr_(partial G)$: $a$, $b$, $c$. A triangulated disc with three vertices is one triangle.
  So $w a b c$ belongs to $Tr_G$.

  (2) "Only if", and uniqueness. Let $Tr_G$ be stacked and induce $Tr_(partial G)$. An
  interior triangle of $Tr_G$ has its three edges in $partial G$, so it is a properly
  embedded disc and separates the ball $G$: the dual graph of $Tr_G$ is a tree. It has at
  least two nodes, as $n >= 5$; let $sigma$ be a leaf. Three of its triangles lie in
  $partial G$; let $w$ be their common vertex. The link of $w$ in $Tr_G$ is a triangulated
  disc; the triangle of $sigma$ opposite to $w$ belongs to it, and its three edges lie in
  the boundary of the disc, since they span with $w$ triangles of $partial G$. So the disc
  is this triangle, $w$ lies in no other tetrahedron, and $w$ has degree $3$ in
  $Tr_(partial G)$. By (1), $Tr_G$ without $sigma$ is a triangulation of
  $G' = conv(vert G without {w})$; its edges are edges of $Tr_(partial G)$ not at $w$, which
  lie in $partial G'$; so it is a stacked triangulation of $G'$ that induces
  $Tr_(partial G)$ with $w$ removed and $a b c$ inserted. By induction on $n$, where for
  $n = 4$ there is nothing to prove, $Tr_(partial G)$ is a stacked $2$-sphere and $Tr_G$ has
  $n - 3$ tetrahedra. Uniqueness: by (1) every stacked $Tr_G$ contains the tetrahedron at
  any chosen vertex $w$ of degree $3$ of $Tr_(partial G)$, and the rest is a stacked
  triangulation of $G'$ that induces a fixed sphere; use induction.

  "If". Let $Tr_(partial G)$ be a stacked $2$-sphere and $w$ the first vertex of a sequence
  that reduces it; it has degree $3$, and $Tr_(partial G)$ with $w$ removed and $a b c$
  inserted is a stacked $2$-sphere. By (1) it is the triangulated boundary of $G'$, and $G$
  is the union of $G'$ and the tetrahedron $w a b c$ along the triangle $a b c$. A stacked
  triangulation of $G'$, which exists by induction, together with $w a b c$ is a stacked
  triangulation of $G$ that induces $Tr_(partial G)$.

  (3) Take, among four pairwise adjacent vertices, the one that is removed first in this
  process; if none is removed before the last step, they form the last tetrahedron. At that
  moment its only neighbours are the three other vertices of its tetrahedron, and pairs that
  are adjacent in $Tr_G$ stay adjacent as long as both ends are present.

  (4) A triangulated polygon with at least four vertices has a vertex on no diagonal; in
  the cone over the polygon from the apex it has degree $3$, and removing it gives the cone
  over a smaller triangulated polygon. The other two classes are stacked by definition; the
  bipyramid over a triangle is the stacked $3$-polytope with five vertices. Last statement:
  the cone from $v$ over the triangles of $Tr_(partial G)$ that do not contain $v$ is a
  triangulation of $G$ whose edges are the segments $v x$ and the edges of the triangulated
  $2$-faces not through $v$; the segment $v x$ lies in a $2$-face through $v$; and on the
  $2$-faces through $v$ the cone induces the diagonals at $v$.
]

Let $v$ be a vertex with a local triangulation at the facets through $v$. The union of the
$Tr_G$, $G in.rev v$, triangulates a neighbourhood of $v$ in the $3$-sphere $partial P$. Let
$L_v$ be the link of $v$ in it, a triangulated $2$-sphere. Its vertices are the
_$Fw$-neighbours_ of $v$, that is, the neighbours of $v$ and the ends of the chosen
diagonals at $v$, since an edge of $Tr_G$ at $v$ lies in $partial G$; and its edges are bars
of $Fw$. Let $D_v$ be the number of its vertices, $N_Fw [v] = {v} union vert L_v$, and
$Sv_v$ the framework on $N_Fw [v]$ with the bars $v a$, $a in vert L_v$, and the edges of
$L_v$.

#lemma[
  The framework $Sv_v$ consists of $4 D_v - 6 = 4 abs(N_Fw [v]) - 10$ bars of $Fw$, it is
  infinitesimally rigid, and every bar of $Fw$ with both ends in $N_Fw [v]$ is a bar of
  $Sv_v$.
] <p3-lem-triang-star>

#proof[
  The sphere $L_v$ has $3 D_v - 6$ edges. The bars of $Sv_v$ are independent, being bars of
  $Fw$ (@p1-thm-rigid, $g_2 = 0$). The set $N_Fw [v]$ contains $v$ and its neighbours and spans
  $bb(R)^4$. So the rank $4 D_v - 6$ of $Sv_v$ is the rank $4 abs(N_Fw [v]) - 10$ of the
  complete framework on $N_Fw [v]$: $Sv_v$ is rigid, and a further bar of $Fw$ on these
  vertices would depend on $Sv_v$.
]

#theorem(name: [sections through a vertex])[
  Let $P$ be elementary and $v$ a vertex with a local triangulation at the facets through
  $v$. If $a$, $b$, $c$ are vertices of $L_v$ that are pairwise joined by edges of $L_v$, and
  $a b c$ is not a triangle of $L_v$, then ${v, a, b, c}$ is a section of $P$. Consequently,
  if no section of $P$ contains $v$, then $v$ is simple, or $L_v$ is a $4$-connected
  triangulation of the sphere: $D_v >= 6$ and every vertex of $L_v$ has degree at least $4$
  in $L_v$.
] <p3-thm-vertex>

#proof[
  The triangles $v a b$, $v b c$, $v c a$ belong to the local triangulation, so these
  triples lie in facets. The vertices $a$, $b$, $c$ are pairwise joined by bars, so they are
  pairwise related, and lie in a facet by @p2-cor-triangles. Suppose that a facet $G$ contains
  $v$, $a$, $b$, $c$. The six pairs are bars of $Fw$ with both ends in $G$, hence edges of
  $Tr_G$, by the third property of a local triangulation. By @p3-lem-stacked (3), or directly
  if $G$ is a tetrahedron, $v a b c$ is a tetrahedron of $Tr_G$, and $a b c$ is a triangle
  of $L_v$: a contradiction. So no facet contains the four, and ${v, a, b, c}$ is a section.
  For the consequence: a triangulated $2$-sphere with more than four vertices in which every
  $3$-cycle bounds a triangle is $4$-connected and has minimal degree at least $4$, as the
  neighbours of a vertex of degree $3$ form a $3$-cycle that is not a triangle; a
  triangulated sphere with five vertices has a vertex of degree $3$; and $D_v = 4$ means
  $deg v = 4$, so that $v$ is simple.
]

From the rigidity theory only @p2-cor-triangles is used here. @p2-cor-vertex-figure (1) is the
case in which $a$, $b$, $c$ are neighbours of $v$. A polygon with at least four vertices has
a triangulation without a diagonal at a given vertex. So if the facets through $v$ are
pyramids over polygons, bipyramids over triangles or stacked simplicial $3$-polytopes
(@p3-lem-stacked (4)), the local triangulation can be chosen with $D_v = deg v$, and we get:
a vertex with $deg v = 5$ all of whose facets are of these kinds lies in a section.

#fig-link() <p3-fig-link>

#theorem(name: [the comparison of two triangulated stars])[
  Let $P$ be an elementary $4$-polytope other than the simplex and $u$, $v$ two related
  vertices. Suppose that there is a local triangulation at the set of the facets that
  contain $u$ or $v$ in which $u v$ is an edge. The link of the edge $u v$ in it is the link
  of $v$ in the $2$-sphere $L_u$, a cycle; let $w_1, ..., w_r$, in cyclic order, $r >= 3$, be
  its vertices. Then:
  + the common $Fw$-neighbours of $u$ and $v$ are exactly $w_1, ..., w_r$;
  + exactly $r - 3$ pairs ${w_i, w_j}$ that are not consecutive are such that
    ${u, v, w_i, w_j}$ is a missing tetrahedron of the local triangulation; each of them is
    a section of $P$; and these $r - 3$ chords of the cycle do not cross;
  + if $r = 3$, then ${u, w_1, w_2, w_3}$ or ${v, w_1, w_2, w_3}$ is a section of $P$;
  + if $r >= 7$, one of the sections of (2) is proper.
  In every case $P$ has a section through $u$ or $v$.
] <p3-thm-two-stars>

The hypothesis that $u v$ is an edge of the triangulation is automatic if $u$, $v$ are
adjacent; otherwise $u v$ must be one of the chosen diagonals. @p3-fig-link shows the
situation.

#proof[
  (1) Let $w$ be a common $Fw$-neighbour. The bar $u w$ has both ends in $N_Fw [v]$, as
  $u in N_Fw [v]$ because $u v$ is an edge of the triangulation; so it is a bar of $Sv_v$
  (@p3-lem-triang-star), not one at $v$, so an edge of $L_v$: $u v w$ is a triangle of the
  local triangulation, and $w$ is on the link of $u v$. Conversely every $w_i$ is a common
  $Fw$-neighbour.

  (2) The tetrahedron $u v w_1 w_2$ is not degenerate, so $Sv_u union Sv_v$ is rigid (two
  rigid frameworks with four common affinely independent points; Step 4 of the proof of
  @p2-prop-cores) on $abs(N_Fw [u] union N_Fw [v]) = D_u + D_v - r$ points, and it consists of
  independent bars; so it has $4 (D_u + D_v - r) - 10$ bars. With $b_0$ the number of common
  bars of $Sv_u$ and $Sv_v$ we get
  $(4 D_u - 6) + (4 D_v - 6) - b_0 = 4 (D_u + D_v - r) - 10$, so $b_0 = 4 r - 2$. The common
  bars are $u v$, the $2 r$ bars $u w_i$, $v w_i$, and the pairs $x y$ with
  $x, y in.not {u, v}$ that are edges of $L_u$ and of $L_v$; these have $x, y in {w_i}$ by
  (1). So exactly $2 r - 3$ pairs ${w_i, w_j}$ have the property
  $ u w_i w_j "and" v w_i w_j "are triangles of the local triangulation." $ <p3-eq-star-two>
  The $r$ consecutive pairs have @p3-eq-star-two; for $r = 3$ these are all three pairs. So for
  $r >= 4$ exactly $r - 3$ pairs that are not consecutive have @p3-eq-star-two. For such a pair
  all four triangles of $Sigma = {u, v, w_i, w_j}$ belong to the local triangulation, and
  $Sigma$ is not the vertex set of one of its tetrahedra, since the tetrahedra through
  $u v$ are the $u v w_k w_(k+1)$; and a facet that contains $Sigma$ contains $u$ and has
  its triangulation. By @p2-prop-triang (3), $Sigma$ is a section. Conversely a missing
  tetrahedron ${u, v, w_i, w_j}$ has @p3-eq-star-two and is not consecutive.

  _The chords do not cross._ Let $Sigma$ be as above and $H = aff Sigma$, so
  $H inter P = conv Sigma$ (@p2-prop-cut), and no $w_k$ other than $w_i$, $w_j$ lies in $H$.
  Let $e$ be an edge of the local triangulation with its ends strictly on different sides
  of $H$. It meets $conv Sigma inter partial P = partial conv Sigma$ in a relative interior
  point of $e$, which lies in a triangle of $Sigma$; so an edge of a simplicial complex
  meets one of its triangles in a point that is not a vertex, and is not an edge of the
  triangle: impossible. So consecutive $w$'s are not separated by $H$, and each of the two
  arcs of the cycle between $w_i$ and $w_j$ lies on one side. They lie on different sides:
  otherwise all tetrahedra around $u v$ lie on one side of $H$, these tetrahedra are a
  neighbourhood in $partial P$ of the relative interior points of $u v$, so $H$ supports
  $P$ at such a point, and $Sigma$ lies in a facet. And no pair ${w_k, w_l}$ with
  @p3-eq-star-two joins the two arcs, because $w_k w_l$ is an edge of the local triangulation.

  (3) Let $r = 3$. All three pairs have @p3-eq-star-two. The triples $u w_i w_j$ lie in
  facets, and $w_1$, $w_2$, $w_3$ are pairwise related and lie in a facet (@p2-cor-triangles).
  So $Sigma_u = {u, w_1, w_2, w_3}$ is a section unless a facet $G_u$ contains it; likewise
  $Sigma_v = {v, w_1, w_2, w_3}$ and $G_v$. Suppose that both exist. If $v in G_u$, the three
  tetrahedra $u v w_i w_j$ have their vertices in $G_u$, so they belong to $Tr_(G_u)$: a
  tetrahedron of $Tr_(G')$ with its vertices in $G_u$ lies in $G' inter G_u$, which forces
  $G' = G_u$. Then the edge $u v$ has a closed link in $Tr_(G_u)$ and passes through the
  interior of $G_u$, against the definition of a stacked triangulation. So $v in.not G_u$,
  likewise $u in.not G_v$, and $R = G_u inter G_v$, which contains $w_1$, $w_2$, $w_3$, is a
  $2$-face. The $w_i$ are pairwise joined by bars with both ends in $R$; such a bar is an
  edge of $R$ or a diagonal of $R$, since a diagonal of another $2$-face $R'$ with both ends
  in $R$ would lie in the edge $R inter R'$. So $w_1 w_2 w_3$ is a triangle of the
  triangulation of $R$, hence of $Tr_(G_u)$ and of $Tr_(G_v)$. All four triangles of
  $Sigma_u$ belong to $Tr_(G_u)$, as those through $u$ have their vertices in $G_u$, and
  $Sigma_u$ is affinely independent, as in the proof of @p2-prop-triang (1); so $u w_1 w_2 w_3$
  is a tetrahedron of $Tr_(G_u)$ (@p2-lem-triang (2)), and $v w_1 w_2 w_3$ one of $Tr_(G_v)$.
  The five tetrahedra on $u$, $v$, $w_1$, $w_2$, $w_3$ form a closed $3$-manifold in
  $partial P$, so they are all of $partial P$, and $P$ is a simplex.

  (4) By (2) the $r - 3$ chords triangulate the $r$-gon $w_1 ... w_r$. The dual tree of a
  triangulated $r$-gon has $r - 2 >= 5$ nodes of degree at most $3$, so it is not a star,
  and it has an edge with at least two nodes on either side; the corresponding chord has at
  least two vertices $w_k$ strictly on either side of its hyperplane, and the two pieces of
  the section contain them. So both pieces have at least six vertices.
]

#example[
  Let $P$ be the prism over the tetrahedron, with the vertices $(i, 0)$ and $(i, 1)$,
  $i = 1, ..., 4$, and triangulate the four prisms over the triangles and the squares by
  the staircase triangulation: the tetrahedra of the prism over $i j k$, $i < j < k$, are
  $(i, 0) (j, 0) (k, 0) (k, 1)$, $(i, 0) (j, 0) (j, 1) (k, 1)$ and
  $(i, 0) (i, 1) (j, 1) (k, 1)$. For $u = (1, 0)$, $v = (2, 0)$ we get $r = 5$, with the link
  $(3, 0)$, $(4, 0)$, $(4, 1)$, $(2, 1)$, $(3, 1)$; exactly two chords have @p3-eq-star-two,
  ${(3, 0), (4, 1)}$ and ${(4, 1), (3, 1)}$; both give sections, and they do not cross. For
  $u = (1, 0)$, $v = (1, 1)$ we get $r = 3$, $D_u = 7$, $D_v = 4$, $b_0 = 10$, and
  $Sigma_u$ is the section at the simple vertex $v$.
] <p3-ex-prism>

For simplicial $P$, the existence of a missing tetrahedron is contained in Kalai's theorem. His direct proof
does not count common bars: it shows that the graph of $P$ is chordal and that $P$ has no missing triangle [Kal87, Lemmas 9.1, 9.2], and
the missing tetrahedra come from missing triangles of the vertex links [Kal87, Thm 8.2, 8.5].
In @p3-thm-kalai-type the vertices $u$, $v$ have degree $3$ in all their facets and only
triangles at them, and the facets are arbitrary; in @p3-thm-two-stars the facets through $u$
and $v$ must have stacked triangulations, but $u$ and $v$ may have any position in them.
The proof of @p3-thm-kalai-type is the argument above with the tetrahedra at $u$ and at $v$
only; neither statement contains the other. The hypothesis "$u v$ is an edge of the
triangulation" is used exactly once, in (1). We did not look for the smallest example that shows that it cannot be omitted.

#corollary[
  Let $P$ be elementary, not a simplex, and let $u$, $v$ be related vertices. Then $P$ has a
  section through $u$ or $v$ in each of these cases.
  + All facets that contain $u$ or $v$ are pyramids over polygons, bipyramids over
    triangles, or stacked simplicial $3$-polytopes; in particular if all of them have at
    most five vertices.
  + Every vertex of every facet $G in.rev v$ lies on a $2$-face of $G$ through $v$, that is,
    $delta(v) = 0$, and every vertex of every facet $G$ with $u in G$, $v in.not G$ lies on a
    $2$-face of $G$ through $u$. In particular if $delta(u) = delta(v) = 0$.
  + The $2$-faces of the facets through $u$ or $v$ can be triangulated so that the boundary
    of each of these facets is a stacked $2$-sphere and $u v$ is an edge.
] <p3-cor-two-stars>

#proof[
  (3) is @p3-thm-two-stars with @p3-lem-stacked (2). (1): triangulate the $2$-faces arbitrarily,
  with the diagonal $u v$ if $u$, $v$ are not adjacent, and use @p3-lem-stacked (4). (2):
  triangulate every $2$-face through $v$ by the diagonals at $v$, every $2$-face through
  $u$ and not through $v$ by the diagonals at $u$, the others arbitrarily. Take the cone
  from $v$ in the facets through $v$, and the cone from $u$ in the facets through $u$ that
  do not contain $v$ (@p3-lem-stacked (4); a $2$-face of such a facet through $u$ does not
  contain $v$, so it carries the diagonals at $u$). The pair $u v$ is an edge of $P$ or a
  diagonal at $v$ of a common $2$-face.
]

#theorem(name: [the form with interior edges])[
  Let $P$ be elementary, $u$, $v$ two vertices, and let triangulations $Tr_G$ of the facets
  $G$ through $u$ or $v$ be given, without new vertices, agreeing on common faces, possibly
  with interior edges, in which $u v$ is an edge. Let $L_u$, $L_v$ be the links of $u$, $v$
  in their union, and $Sv_(u v)$ the framework that consists of the segments at $u$, the
  segments at $v$, and the edges of $L_u$ and $L_v$. If $Sv_(u v)$ has no non-zero
  self-stress and the link of $u v$ has $r >= 4$ vertices, then exactly $r - 3$ pairs of
  the link of $u v$ that are not consecutive give missing tetrahedra ${u, v, w_i, w_j}$, and
  these are sections of $P$.
] <p3-thm-interior-form>

#proof[
  Let $Sv_v$ be the framework of the segments $v a$, $a in vert L_v$, and of the edges of
  $L_v$. As in @p3-sec-local-triang we write $N_Fw [v]$ for the set ${v} union vert L_v$, although
  the segments need not be bars of a framework $Fw$ here; it contains the neighbours of $v$
  and spans $bb(R)^4$. The framework $Sv_v$ has $4 abs(N_Fw [v]) - 10$ independent bars on this
  set; so it is rigid, and every segment of $Sv_(u v)$ with both ends in $N_Fw [v]$ is a bar
  of $Sv_v$. This is @p3-lem-triang-star with "segment of $Sv_(u v)$" in place of "bar of $Fw$".
  The proofs of @p3-thm-two-stars (1), (2) use only this and the independence of the bars of
  $Sv_u union Sv_v = Sv_(u v)$. The last step is @p2-prop-triang (3), which allows interior
  edges.
]

To apply @p3-thm-interior-form one must know when $Sv_(u v)$ has no self-stress. Let $frak(D)$
be a set of interior edges and $Fw$ a framework of Kalai. For $e in frak(D)$ in the facet
$G$ let $omega_e$ be the self-stress of the $3$-dimensional framework that consists of the
bars of $Fw$ in $G$ and of $e$; it exists and is non-zero on $e$, because the bars of $Fw$
in $G$ are rigid in the hyperplane of $G$ (Step 1 of the proof of @p2-prop-cores). The
self-stresses of $Fw union frak(D)$ are spanned by the $omega_e$, $e in frak(D)$: $Fw$ is
independent and rigid, so the space has dimension $abs(frak(D))$, and $omega_e$ vanishes on
the other elements of $frak(D)$. So $Sv_(u v)$ has no self-stress if and only if no
non-zero combination of the $omega_e$, for the interior edges $e$ in $Sv_(u v)$, is
supported in $Sv_(u v)$.

#example[
  Let $G$ be an octahedral facet, triangulated by the four tetrahedra around a diagonal
  $e$. Then $omega_e$ is non-zero on all twelve edges of $G$. Indeed, at a vertex $y$ that
  is not an end of $e$ the four edges of $G$ are the only bars of the support; any three of
  them are linearly independent, because they span extreme rays of a pointed cone; so
  $omega_e$ vanishes on all four or on none. If it vanished on all four at some $y$, it
  would be a non-zero self-stress on the pairs among the five other vertices, that is, on
  two non-degenerate tetrahedra with a common triangle, which carry none. And every edge of
  $G$ has an end that is not an end of $e$. So if $G$ is the only facet with an interior
  edge among the facets through $u$ or $v$, @p3-thm-interior-form applies as soon as one edge
  of $G$ is not in $Sv_(u v)$. For the pyramid over the octahedron, with $u$ a vertex of
  the base and $v$ the apex, all twelve edges are in $Sv_(u v)$, and indeed this polytope
  has no section (@p2-ex-pyr).
] <p3-ex-octahedron-stress>

== Consequences for special classes <p3-sec-S-classes>

Let $UU$ be the class of the $3$-polytopes for which every triangulation of the $2$-faces is
a stacked $2$-sphere. It contains the tetrahedron, the pyramids over polygons, the
bipyramid over the triangle and the stacked simplicial $3$-polytopes (@p3-lem-stacked (4)),
hence all $3$-polytopes with at most five vertices.

#theorem[
  Let $P$ be an elementary $4$-polytope other than the simplex.
  + If all facets of $P$ are in $UU$, then for every pair $u$, $v$ of related vertices $P$ has a section through $u$ or $v$. This holds in particular if all facets have at most five vertices.
  + If all facets of $P$ except one are in $UU$, then $P$ has a section, or $P$ is a pyramid over the exceptional facet and $P^*$ has a section.
] <p3-thm-S-classes>

#proof[
  (1) is @p3-cor-two-stars (3) for $u$, $v$: every triangulation of the $2$-faces will do, with
  the diagonal $u v$ if $u$, $v$ are not adjacent.

  (2) Let $F_0$ be the exceptional facet and $ell$ a linear function such that $F_0$ is the
  set of the points of $P$ at which $ell$ is maximal. Every vertex that is not a minimum of
  $ell$ has a neighbour with a smaller value, so every vertex outside $F_0$ is joined, by a
  path outside $F_0$, to the face on which $ell$ is minimal, which is connected and disjoint
  from $F_0$: the vertices outside $F_0$ induce a connected graph. If there is only one, $P$
  is a pyramid over $F_0$, $F_0$ is not a tetrahedron, and $P$ or $P^*$ has a section
  (@p2-thm-pyr-sections (4), applied to the base and to its polar). Otherwise there is an edge $u v$ with
  $u, v in.not F_0$; all facets through $u$ or $v$ are in $UU$; use @p3-cor-two-stars (3).
]

By polarity the same holds for $P^*$ if all vertex figures of $P$, or all except one, are polars of members of $UU$. The hypersimplex $hyp$ has no section; every edge of it lies in an octahedron, and the
octahedron has no stacked triangulation, so the local criteria do not apply. In $hyp^*$ all facets are bipyramids over triangles (@p2-thm-hypersimplex), so (1) applies there.

#corollary(name: [a vertex in five facets])[
  Let $P$ be an elementary $4$-polytope and $v$ a vertex in exactly five facets, each of which has five vertices. Then a section of $P$ contains $v$, or the facets at $v$ are the following: all five are bipyramids over triangles, $v$ is an apex of two of them and
  lies on the equator of the other three, and all nine $2$-faces at $v$ are triangles.
] <p3-cor-five-facets>

#proof[
  Suppose that no section contains $v$. All facets through $v$ are in $UU$. The vertex figure has five faces: it is a square pyramid or a triangular prism. In
  the first case $deg v = 5$. We choose the diagonals of the $2$-faces at $v$ not at $v$; then $D_v = 5$, against @p3-thm-vertex. In the second case $deg v = 6$. A local triangulation
  without diagonals at $v$ has the six neighbours as vertices of $L_v$, and $L_v$ is the
  prism with one diagonal in each of its three quadrilaterals. By @p3-thm-vertex every vertex of $L_v$ has degree at least $4$; so
  every vertex of the prism lies on exactly one of the three diagonals. A quadrilateral of
  the prism belongs to a facet through $v$ in which $v$ has degree $4$. A facet with five
  vertices in which $v$ has degree $4$ is a square pyramid with apex $v$ or a bipyramid
  over a triangle with $v$ on the equator. If it is a square pyramid with apex $v$, both
  diagonals of its base are possible, as neither is a diagonal at $v$, and one of the two
  choices gives two diagonals with a common end. So the three facets are bipyramids with $v$ on the
  equator. Every $2$-face at $v$ lies in one of these three facets, as every edge of the
  prism lies on a quadrilateral, so all nine are triangles; the two remaining facets
  through $v$ have $v$ as a vertex of degree $3$ with three triangles, and are bipyramids
  with apex $v$, since a square pyramid has a square at each vertex of its base.
]

#remark[
  The proof of the classification in Part II also compares the stars of the two ends of an edge, under different hypotheses: there no facet of $P$ has a triangular section, but the facets need not be tetrahedra, and the two
  stars can have vertices in common that lie in no common facet with the edge. The count is @p2-prop-star-count. When all facets at the two vertices are tetrahedra, it reduces to the count in the proof of @p3-thm-two-stars; see @p2-rem-kalai-step.
] <p3-rem-two-kinds-of-stars>

#computation(name: [local criteria; `local.cpp`])[
  The program goes through the elementary types of level at most $10$ other than the simplex, $9330$ in number.
  + The identity of @p3-lem-star (1) holds for all $91824$ stars; $delta(v) = 0$ for $21697$ of them.
  + @p3-thm-kalai-type holds for all $250$ edges with two ends of Kalai type.
  + For all $126203$ ordered pairs with the hypothesis of @p3-cor-two-stars (2) some section contains $u$ or $v$. This is a weak test, since the conclusion holds for $315157$ of the $315964$ related pairs, whatever the hypothesis.
  + For level at most $9$ all triangulations of the $2$-faces were searched for a local triangulation as in @p3-thm-two-stars. It exists for $64743$ of the $68119$ related pairs. In all these cases the number $r - 3$ in (2) and the statements that the sets in (2), (3) and (4) are sections are confirmed. The link of $u v$ has between $3$ and $9$ vertices. Of the $2175$ types, $2149$ have such a pair, and the $26$ without are pyramids.
] <p3-comp-pairs>

By item (4) the hypothesis of @p3-thm-two-stars is satisfied very often. If every elementary $4$-polytope that is not a pyramid had such a pair, in $P$ or in $P^*$, this would give another proof of @p2-cor-S by local arguments. We do not know whether this is true.

== Sections as pairs of tight sets <p3-sec-tight>

Let $P$ be elementary and $Fw$ a framework of Kalai, and let $b(W)$ be as in @p3-lem-laman.
Call a set $W$ of vertices _tight_ for $Fw$ if $W$ spans $bb(R)^4$ and
$b(W) = 4 abs(W) - 10$. By @p3-lem-laman the bars in a tight set form an infinitesimally rigid
framework.

#proposition[
  + If $W_1$ and $W_2$ are tight and $W_1 inter W_2$ spans $bb(R)^4$, then $W_1 inter W_2$
    and $W_1 union W_2$ are tight, and no bar joins $W_1 without W_2$ and
    $W_2 without W_1$.
  + If $W_1$ and $W_2$ are tight and $W_1 inter W_2$ spans a hyperplane, then
    $abs(W_1 inter W_2) = 4$, the six pairs of $W_1 inter W_2$ are bars, $W_1 union W_2$ is
    tight, and no bar joins $W_1 without W_2$ and $W_2 without W_1$.
  + A set $Sigma$ of four vertices is a section of $P$ if and only if there are a framework
    $Fw$ and sets $W_1$, $W_2$, tight for $Fw$, with $W_1 union W_2 = vert P$ and
    $W_1 inter W_2 = Sigma$. Then $W_1$ and $W_2$ are the vertex sets of the two pieces.
] <p3-prop-tight>

#proof[
  We have $b(W_1 union W_2) >= b(W_1) + b(W_2) - b(W_1 inter W_2)$, with equality if and
  only if no bar joins $W_1 without W_2$ and $W_2 without W_1$.

  (1) By @p3-lem-laman the right side is at least
  $4 abs(W_1) + 4 abs(W_2) - 20 - (4 abs(W_1 inter W_2) - 10) = 4 abs(W_1 union W_2) - 10
  >= b(W_1 union W_2)$; so equality holds everywhere.

  (2) With $k = abs(W_1 inter W_2)$ the right side is at least
  $4 abs(W_1) + 4 abs(W_2) - 20 - (3 k - 6) = 4 abs(W_1 union W_2) - 10 + (k - 4)$, so
  $k <= 4$; a set that spans a hyperplane has at least four points, so $k = 4$,
  $b(W_1 inter W_2) = 6$, and equality holds everywhere.

  (3) "If". The set $Sigma$ spans a hyperplane: if the four points were coplanar, then
  $b(Sigma) <= 2 dot 4 - 3 = 5$, as independent bars on points of a plane, and
  $b(vert P) >= b(W_1) + b(W_2) - 5 = 4 f_0 - 9$, which is too many. By (2) the points of
  $Sigma$ are pairwise joined by bars, so pairwise related, and no edge of $P$ joins
  $W_1 without Sigma$ and $W_2 without Sigma$, which are both non-empty, as $W_1$ and $W_2$
  span $bb(R)^4$. If $Sigma$ lay in a facet $F$: the vertices outside $F$ induce a connected
  graph (proof of @p3-thm-S-classes (2)), so they all lie in, say, $W_1 without Sigma$, and
  $W_2 subset F$ does not span $bb(R)^4$. So $Sigma$ lies in no facet and is a section by
  @p2-thm-char; $W_1 without Sigma$ and $W_2 without Sigma$ are unions of sides, and there are
  two sides (@p2-prop-cut).

  "Only if". Let $Sigma$ be a section with the pieces $Q_1$, $Q_2$, with vertex sets $W_1$,
  $W_2$. The pieces are elementary; let $Fw_1$, $Fw_2$ be frameworks of Kalai of $Q_1$,
  $Q_2$. The edges of $Q_k$ are edges of $P$ or pairs of $Sigma$; the $2$-faces of $Q_k$ are
  $2$-faces of $P$, parts of $2$-faces of $P$ cut along a diagonal in $Sigma$, or triangles
  of $Sigma$ (proof of @p2-prop-triang (2)). So $Fw_1 union Fw_2$ is a framework $Fw$ of Kalai
  of $P$, which contains the six pairs of $Sigma$, and
  $b(W_k) = abs(Fw_k) = 4 abs(W_k) - 10$.
]

So a section is a separation of the isostatic framework $Fw$ into two isostatic frameworks
along a complete graph on four points of a hyperplane. The triangulated stars $N_Fw [v]$ of
@p3-lem-triang-star are tight sets, and @p3-thm-two-stars is (1) and (2) applied to two of them.
We do not know how to produce tight sets in general.
