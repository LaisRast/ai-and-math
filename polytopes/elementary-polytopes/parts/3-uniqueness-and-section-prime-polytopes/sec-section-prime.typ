#import "notation.typ": *
#import "fig-pushed.typ": fig-pushed

= Pushed pyramids and other section-prime polytopes <p3-sec-section-prime>

Recall that a type is section-prime if every section of $P$ and of $P^*$ has a simplex piece (@p2-def-kinds). The first type of this kind that is not a pyramid is 7-4, of level $4$, with the facets
$ {0,1,2,3}, {0,1,2,4}, {0,1,3,4,5}, {0,2,3,4,6}, \
  {1,2,3,5,6}, {1,2,4,5,6}, {3,4,5,6}, $
which is the pyramid over the square pyramid with a simplex glued on. Almost all others that we know belong to one class, the pushed pyramids $P(L, D)$: pyramids over a $3$-polytope $L$ in which some base vertices of degree $3$ are pushed towards the apex. The class is closed under polarity, all sections of its members are known, and it contains section-prime polytopes that are not pyramids at
every level $lev >= 7$ (@p3-cor-section-prime-levels). A second, finite family contains $hyp^*$ (@p3-sec-PU). We conjecture that apart from the pyramids and the type 7-4 there is nothing else (@p3-conj-section-prime); up to level $13$ this holds by computer. The decomposition theorem is not used in the proofs of this section.

== The construction <p3-sec-pushed>

#definition(name: [pushed pyramids])[
  Let $L$ be a $3$-polytope and $D$ a non-empty set of vertices of degree $3$ of $L$. On every edge $e = o o'$ of $L$ with both ends in $D$ choose a relative interior point $v_e$. Let $Ve = vert L union {v_e}$ and $W = Ve without D$. For $o in D$ and an edge at $o$ let the _next point_ be the other end of the edge if it is not in $D$, and
  $v_e$ if it is. Let $N(o) subset W$ be the set of the three next points at $o$. We consider the condition
  $ #stmt[every face of $L$ that contains a point of $D$ contains at least four points of $Ve$.] $ <p3-eq-star>
  Put $L$ into the hyperplane ${t = 0}$ of $bb(R)^4$, let $vb(a)$ be a point with $t = 1$, choose $0 < epsilon < 1$, put $vb(s)_o = (1 - epsilon) vb(o) + epsilon vb(a)$ for $o in D$, and let
  $ P(L, D) = conv({vb(a)} union W union {vb(s)_o : o in D}) . $
] <p3-def-pushed>

The condition says nothing about the faces that contain no point of $D$. By @p3-eq-star every triangle of $L$ contains no point of $D$ or at least two. If no two points of $D$ are adjacent, @p3-eq-star says that no $o in D$ lies on a triangle, and then $W = vert L without D$. @p3-fig-pushed shows the analogue one dimension lower.

#fig-pushed() <p3-fig-pushed>

To add one point $vb(s)_o$ is the _pseudo-stacking_ of Paffenholz and Werner [PW06, Def. 2.2]: a new vertex beyond a simplex facet, here the one on $a$ and $N(o)$, and in the hyperplanes of prescribed adjacent facets, here the three that contain $a$. Their polytope $P_(11)$ [PW06, §4.1] is made by three such steps from the pyramid over an
octahedron with one stacked facet; it is a $P(L, D)$ with $abs(D) = 3$. We did not find there the general class, its facets, its polarity or its sections.

#theorem(name: [the polytope $P(L, D)$])[
  Let @p3-eq-star hold. Then $P = P(L, D)$ is a $4$-polytope with the vertices $a$, the points of $W$, and $s_o$ for $o in D$, and with the facets
  - $a + R$ for the faces $R$ of $L$, with the vertices $a$, the points of $W$ in $R$, and $s_o$ for $o in D inter R$;
  - $K = conv W$;
  - the tetrahedra $S_o$ with the vertices $s_o$ and $N(o)$, $o in D$.
  It is elementary, and every $s_o$ is a simple vertex with the neighbours $a$ and $N(o)$. If $e(D)$ is the number of the edges of $L$ with both ends in $D$, then
  $ f_0 = 1 + f_0(L) + e(D), quad f_3 = 1 + f_2(L) + abs(D), quad lev = f_1(L) - 6 + abs(D) + e(D) . $
  $P$ is a pyramid if and only if $L$ is a pyramid and $D$ is the set of all vertices of its base.
] <p3-thm-pushed>

#proof[
  _Corners._ Let $o in D$, and let $ell_o$ be an affine function on $aff L$ with $ell_o = 0$ on $N(o)$ and $ell_o (o) < 0$. $L$ lies in the cone at $o$ that is spanned by its three edges at $o$. So $L inter {ell_o <= 0} = conv({o} union N(o))$ and $L inter {ell_o = 0} = conv N(o)$. All points of $Ve$ other than $o$ and those of $N(o)$ satisfy $ell_o > 0$. For a vertex of $L$ this is clear, since a vertex of $L$ in
  $conv({o} union N(o))$ is one of its corners. Let $v_e$ be such a point with $ell_o (v_e) <= 0$. If $o in e$, then $v_e in N(o)$. If $o in.not e$, the ends of $e$ satisfy $ell_o >= 0$, so both have $ell_o = 0$ and lie in $N(o) subset W$; but they are in $D$.

  _$W$ does not lie in a plane._ Suppose it lies in a plane $H$. For $o in D$ we have $H = aff N(o)$ and $H inter L = conv N(o)$, so $W = N(o)$ for all $o in D$, and $abs(W) = 3$. If there is a point $v_e in W$, $e = o o'$, then every member of $D$ has $v_e$ as next point, so $D = {o, o'}$. The other two points $q$, $r$ of $W$ are vertices of $L$ that are adjacent to $o$ and $o'$, and $L$ is the tetrahedron on $o$, $o'$, $q$, $r$. Its face $o q r$ has only three points of $Ve$, against
  @p3-eq-star. If there is no $v_e$, then $L$ has the vertices $W union D$, and each $o in D$ is adjacent to the three points of $W$ and to no other point of $D$. As the graph of $L$ is planar, $abs(D) <= 2$. If $abs(D) = 1$, $L$ is a tetrahedron. If $abs(D) = 2$, $L$ has five vertices, and a $3$-polytope with five vertices has at most one face that is not a triangle. In both cases each $o in D$, which lies in three faces, lies on a triangle, and this triangle contains no other point of $D$. So it has only three points
  of $Ve$, against @p3-eq-star. So $K$ is $3$-dimensional.

  _Facets through $a$._ The rays from $vb(a)$ through the points of $Ve$, or of $P$, form the cone over $L$. So the facets of $P$ through $a$ correspond to the faces $R$ of $L$, and the facet of $R$ contains exactly the points in the list.

  _Facets through $s_o$._ Let $h_o$ be the affine function on $bb(R)^4$ that is $ell_o$ on ${t = 0}$ and vanishes at $vb(s)_o$. From $0 = (1 - epsilon) ell_o (o) + epsilon h_o (vb(a))$ we get $h_o (vb(a)) > 0$. For $o' in D without {o}$ we have $h_o (vb(s)_(o')) = (1 - epsilon) ell_o (o') + epsilon h_o (vb(a)) > 0$, and on $W without N(o)$ the function $h_o$ is positive. So ${h_o = 0}$ supports $P$ in $S_o$. The hyperplanes of the facets of the three faces of $L$ at $o$ meet in the line through $vb(a)$ and $vb(s)_o$, and
  $h_o (vb(a)) != 0$. So near $vb(s)_o$ the polytope $P$ lies in the simplicial cone of these three hyperplanes and ${h_o = 0}$. The rays of the cone go to $vb(a)$ and to the three points of $N(o)$, which are all in $P$. So $s_o$ is a vertex, it is simple, and it has the stated facets and neighbours.

  _Other facets._ A facet that contains neither $a$ nor any $s_o$ has all its vertices in ${t = 0}$. So it is $P inter {t = 0} = K$, which is $3$-dimensional and is a facet. So the list is complete. The points $p in W$ are vertices: the faces of $L$ through $p$ meet in $p$ or, for $p = v_e$, in the edge $e$, whose only point of $W$ is $v_e$. So $p$ is the only vertex that is in $K$ and in all facets $a + R$ with $p in R$.

  _$P$ is elementary._ Remove the $s_o$ one after the other (@p2-thm-move). In each step the remaining $s_o$ are simple, by the same argument. $g_2$ does not change, and at the end the pyramid over $K$ remains.

  _Numbers._ $f_0 = 1 + (f_0(L) - abs(D) + e(D)) + abs(D)$, and $f_0(L) + f_2(L) = f_1(L) + 2$.

  _Pyramids._ A facet that is the base of a pyramid misses exactly one vertex. $K$ misses $a$ and all $s_o$. $S_o$ has four vertices, and $f_0(P) >= 6$ since $a, s_o in.not K$ and $abs(W) >= 4$. Let $a + R$ miss exactly one point $x$ of $Ve$. Then $x$ is a vertex of $L$, since otherwise $L$ would have all vertices in $R$; so $L$ is the pyramid over $R$ with apex $x$, and no $v_e$ lies outside $R$. If $x in D$, then $x$ has degree $3$, so $L$ is a tetrahedron. No neighbour of $x$ is in $D$, so $D = {x}$, against @p3-eq-star. So
  $x in.not D$. For $o in D subset R$ and an edge $o q$ of $R$ the triangle $x o q$ must contain a fourth point of $Ve$, so $q in D$. Hence $D = vert R$. Conversely, in this case $a + R$ misses only $x$.
]

In particular the type of $P(L, D)$ does not depend on $vb(a)$, $epsilon$ and the points $v_e$. The proof shows how $P(L, D)$ arises by gluings. Let the other points $s_(o')$ be present, and remove $s_o$. By @p3-eq-star exactly one facet at $s_o$ is a tetrahedron, $S_o$. So the move has $q = 1$, and $P(L, D)$ is a gluing of a simplex, with $abs(M) = 3$, onto the polytope without $s_o$ (@p2-lem-levels (2)); the three united triangles are those that contain $a$.

#theorem(name: [polarity])[
  Let @p3-eq-star hold for $(L, D)$, and let $K = conv W$. Then $P(L, D)^*$ has the type of $P(K^*, D')$, where $D'$ is the set of the triangles $N(o)$, $o in D$, of $K$, considered as vertices of $K^*$; and @p3-eq-star holds for $(K^*, D')$. In this correspondence the apex of $P(K^*, D')$ is the facet $K$, its facet "$K$" is the vertex $a$, and the role of $W$ is played by the set $frak(R)$ of the faces of $L$.
] <p3-thm-pushed-polar>

#proof[
  _Different points of $D$ have different sets $N(o)$._ Otherwise $K$, $S_o$, $S_(o')$ would be three different facets of $P$ through the $2$-face $conv N(o)$. So $abs(D') = abs(D)$.

  _Points of $W$ on a face._ Let $R$ be a face of $L$, an $n$-gon. Going around $R$, each vertex outside $D$ and each edge with both ends in $D$ gives a point of $W$ in $R$. If all vertices of $R$ are in $D$, these are $n >= 3$ points. Otherwise let $s >= 1$ vertices of $R$ be outside $D$; they divide the circle into $s$ arcs, and an arc with $j_i$ vertices of $D$ contains $max(j_i - 1, 0)$ points $v_e$. So there are $s + sum_i max(j_i - 1, 0)$ points. This number is at most $2$ only in the following cases: $s = 1$ and $n = 3$, a triangle $p$, $o$, $o'$ with the
  points $p$ and $v_(o o')$ of $W$; $s = 2$ and both arcs have at most one vertex of $D$, that is, a quadrilateral $p$, $o$, $p'$, $o'$ or a triangle with one vertex in $D$; the last case is excluded by @p3-eq-star. So $abs(R inter W) >= 2$, and if $abs(R inter W) = 2$, then $R$ contains exactly two points $o$, $o'$ of $D$, and $R inter W subset N(o) inter N(o')$. In this case we call $R$ _thin_.

  _Faces of $K$._ They are the intersections of $K$ with the adjacent facets: $N(o)$ for $o in D$, and $R inter W$ for the faces $R$ that are not thin. (Three points of $W$ in $R$ are not on a line, since an edge of $L$ contains at most two points of $W$.) A thin $R$ gives an edge $R inter W$ of $K$, which lies in the faces $N(o)$ and $N(o')$.

  _Conversely let $N(o)$ and $N(o')$, $o != o'$, share an edge $p q$ of $K$._ The points $p$, $q$ lie on two edges of $L$ at $o$, so in a face $R in.rev o$ of $L$. Suppose that $R$ is not thin. Then $R inter W$ is a face of $K$ that contains $p$ and $q$. It is not $N(o)$: otherwise $R$ would contain the three next points at $o$, hence the three edges at $o$. It is not $N(o')$: otherwise the $2$-face $conv N(o')$ of $P$ would lie in the three facets $K$, $S_(o')$ and $a + R$. So the edge $p q$ of $K$ lies in three
  faces of $K$, a contradiction. So $R$ is thin, with the points $o$, $o''$ of $D$, and $p q$ is an edge of $N(o)$, $N(o')$ and $N(o'')$. As an edge of $K$ lies in only two faces, $o'' = o'$. So the edges of $K^*$ with both ends in $D'$ correspond to the thin faces, one to one; $R$ is determined by $o$, $p$, $q$.

  _Incidences._ So the set $Ve$ for $(K^*, D')$ consists of the faces $N(o)$ of $K$, which form $D'$; the faces $R inter W$ of $K$, the vertices of $K^*$ outside $D'$; and one point on every edge of $K^*$ with both ends in $D'$, that is, the thin $R$. So it is $D' union frak(R)$, and the role of $W$ is played by $frak(R)$. The faces of $K^*$ are the points $p in W$, and the face $p$ contains the points $R in.rev p$ and $N(o) in.rev p$. So the facets of $P(K^*, D')$ are the following. The facet of the face $p$ of $K^*$ contains the apex, the $R in.rev p$ and the
  points of the $N(o) in.rev p$; if we read these as the facets $K$, $a + R$ and $S_o$ of $P$, this is the set of the facets of $P$ through $p$. The facet on $frak(R)$ is in the same way the vertex $a$ of $P$. The tetrahedron of $N(o) in D'$ contains the point of $N(o)$ and its three next points, which are the three faces of $L$ at $o$; this is the vertex $s_o$ of $P$. So the facets of $P(K^*, D')$ are the vertices of $P$ as sets of facets.

  _@p3-eq-star for $(K^*, D')$._ The vertices of $K^*$ in $D'$ have degree $3$, since $N(o)$ is a triangle. Let $p in N(o)$. The face $p$ of $K^*$ contains the points $R in.rev p$ and the points $N(o') in.rev p$. If $p$ is a vertex of $L$, these are at least $3 + 1$; if $p = v_e$, they are $2 + 2$.
]

*The graph $J$.* Let $J$ be the bipartite graph on $W union frak(R)$ whose edges are the incidences of points and faces of $L$. We consider it as a plane graph with its two colour classes. It arises from the vertex–face graph $I(L)$, all of whose faces are quadrilaterals, if we insert the nodes $v_e$, each joined to the two faces at $e$, and delete $D$. Its faces are quadrilaterals and
$abs(D)$ hexagons, one for each $o in D$, with the points of $N(o)$ and the three faces at $o$ as nodes. By @p3-thm-pushed and @p3-thm-pushed-polar, $P(L, D)$ is determined by $J$ as a plane graph with colour classes, and polarity exchanges the two colours. We also write $P(J)$. If we allow $D = emptyset$, then $J = I(L)$ has no hexagon and $P(J) = pyr(L)$.

The equation $g_2 = 0$ can also be read off from $J$. With $h$ hexagons and $n$ quadrilaterals, $f_0 + f_3 = abs(W) + abs(frak(R)) + 2 + 2 h$ and $f_(03) = abs(W) + abs(frak(R)) + (2 n + 3 h) + 7 h$, where $2 n + 3 h$ is the number of edges of $J$; and Euler's formula $abs(W) + abs(frak(R)) - (2 n + 3 h) + (n + h) = 2$ gives $f_(03) - 3 (f_0 + f_3) + 10 = 0$.

== Sections of pushed pyramids <p3-sec-pushed-sections>

#lemma[
  Let @p3-eq-star hold and $P = P(L, D)$. A set $Sigma$ of four vertices of $P$ is a section if and only if
  + $Sigma = {a, p, q, r}$ with $p, q, r in W$, every two of them in a common face of $L$ and the three in no common face; or
  + $L$ is a tetrahedron and $Sigma = vert L$, where $s_o$ takes the place of $o in D$. In this case $a$ is a simple vertex of $P$ and $Sigma$ is the set of its neighbours.
] <p3-lem-pushed-sections>

#proof[
  We write the points of $Ve$ for the vertices other than $a$, so $o$ for $s_o$. Some points of $Ve$ lie in a common facet with $a$ if and only if they lie in a common face of $L$.

  _The case $a in Sigma$._ Let $Sigma = {a, p, q, r}$ be a section. The set ${p, q, r}$ is cofacial and lies in no common face of $L$. So it lies in $K$, that is, in $W$, or in some $S_o$. In the second case it is $N(o) subset W$, or it contains $o$ and two points of $N(o)$; but these three lie in a common face of $L$. So $p, q, r in W$. Conversely the three triples with $a$ and the set ${p, q, r} subset K$ are cofacial, and the four are not.

  _The case $a in.not Sigma$._ $Sigma$ is not contained in $K$, so $Sigma = {o, p, q, r}$ with $o in D$. Every triple in $Sigma$ that contains $o$ lies in a face of $L$ at $o$. Indeed, the facets through $s_o$ are the $a + R$ with $o in R$ and $S_o$, and two points of $N(o)$ lie in a common face at $o$. If two of the three triples lie in the same face, $Sigma$ lies in it. So the three triples lie in the three different faces at $o$, and $p$, $q$, $r$ lie on the three different edges at $o$. Each of them is the next point or the _far end_ of its edge, that is, the end other than $o$. The triple
  ${p, q, r}$ lies in a facet. It lies in no face of $L$ at $o$.

  (i) Suppose it lies in a face $R$ of $L$ with $o in.not R$. Then $p$, $q$, $r$ are the far ends. So three neighbours of the vertex $o$ of degree $3$ lie in a common face, and $L$ is a tetrahedron (@p2-thm-pyr-sections (4)). This is (2). Conversely, if $L$ is a tetrahedron, all triples of $vert L$ are cofacial. $vert L$ does not lie in $K$, since $D != emptyset$, and not in $S_o$, since this would mean $D = {o}$, which is excluded by @p3-eq-star. So it is a section. The vertex $a$ lies in the four facets $a + R$ and in no other.

  (ii) If ${p, q, r} subset W$, then $p$, $q$, $r$ are the next points, and $Sigma = S_o$ is no section.

  (iii) There remains the case that ${p, q, r}$ lies in some $S_(o')$ and not in $W$. One of the points, $p$ say, is $o'$. So $o o'$ is an edge, and $q, r in N(o) inter N(o')$. They are not of the form $v_e$, since $v_e$ is a next point only for the ends of $e$, and $o o'$ is another edge at $o$. So $q$, $r$ are vertices of $L$ that are adjacent to $o$ and to $o'$. Let $A$ be the face at $o o'$ that contains the edge $o q$, and $B$ the one that contains $o r$. If $A$ contained the edge $o' r$ and not $o' q$, then $B$ would contain $o' q$, and both faces would contain $o, o', q, r$, which is impossible. So $A$ contains the edges $o o'$, $o q$, $o' q$ and is a triangle, and likewise $B$ is the triangle $o o' r$. The third face at $o$ contains $o, q, r$, and the third face at $o'$ contains $o', q, r$. They are different, since a face that contains $o$ and $o'$ contains the edge $o o'$, and they
  share $q$ and $r$, so $q r$ is an edge, and the first one is the triangle $o q r$. It has only three points of $Ve$, against @p3-eq-star.
]

#theorem(name: [all sections])[
  Let @p3-eq-star hold and $P = P(L, D)$.
  + The sections of $P$ are the sets ${a} union theta$, where $theta$ is a set of three points of $W$ that pairwise lie in a common face of $L$, but not all three; and the set $vert L$ if $L$ is a tetrahedron.
  + The sections of $P^*$ are the sets ${K} union theta'$, where $theta'$ is a set of three faces of $L$ that pairwise share a point of $W$ but have no common point of $W$; and one more if $K$ is a tetrahedron, the set of the neighbours of the simple vertex $K$ of $P^*$.
  + $P$ is section-prime if and only if ${a} union theta$ for every $theta$ in (1), and ${K} union theta'$ for every $theta'$ in (2), is the set of the neighbours of a simple vertex of $P$, respectively of $P^*$.
] <p3-thm-pushed-all-sections>

#proof[
  (1) is @p3-lem-pushed-sections. (2) is (1) for $(K^*, D')$ and @p3-thm-pushed-polar: two faces of $L$ lie in a common face $p$ of $K^*$ if and only if they share the point $p in W$. (3) A section has a simplex piece if and only if it is the set of the neighbours of a simple vertex (@p2-lem-levels (2)); the exceptional sections in (1) and (2) are of this kind.
]

For $D = emptyset$ this is @p2-thm-pyr-sections. Every $o in D$ gives the section ${a} union N(o)$, with a simplex piece and $m = 3$, and the section of $P^*$ that consists of $K$ and the three faces at $o$, also with $m = 3$.

== Infinite families of section-prime polytopes <p3-sec-pushed-families>

#theorem(name: [a criterion on $J$])[
  Let @p3-eq-star hold. Suppose that every induced $6$-cycle of $J$ is the boundary of a hexagonal face, or the boundary of the union of three quadrilateral faces around a node of degree $3$. Then $P(J)$ is section-prime.
] <p3-thm-J>

#proof[
  Let $theta = {p, q, r}$ be as in @p3-thm-pushed-all-sections (1), and choose faces $R_1 in.rev p, q$; $R_2 in.rev q, r$; $R_3 in.rev r, p$ of $L$. None contains all three points, so they are different, and $(p, R_1, q, R_2, r, R_3)$ is an induced $6$-cycle of $J$. If it bounds the hexagon of $o in D$, then $theta = N(o)$, and ${a} union theta$ is the set of the neighbours of the simple vertex $s_o$. Otherwise it is the boundary of three quadrilaterals around a node $z$ of degree $3$. The node $z$ is not a
  face of $L$, since $p$, $q$, $r$ do not lie in a common face. So $z in W$, it lies exactly in the faces $R_1$, $R_2$, $R_3$ of $L$, and it lies in no $N(o)$, since no hexagon contains $z$. So $z$ is a vertex of $P$ that lies exactly in the facets $a + R_1$, $a + R_2$, $a + R_3$ and $K$: it is simple. Any three facets through a simple vertex meet in an edge at it. As $z$ and $p$ lie in $a + R_1$, $a + R_3$ and $K$, the vertex $p$ is a neighbour of $z$; likewise $q$ and $r$. So the neighbours of $z$ are $a$, $p$, $q$, $r$. The
  hypothesis is symmetric in the two colours, so the same holds for $P^*$. Now use @p3-thm-pushed-all-sections (3).
]

#theorem(name: [infinite families])[
  + Let $L$ be a section-irreducible $3$-polytope other than the tetrahedron (@p2-prop-irreducible), for example the cube, a prism over an $n$-gon with $n >= 4$, or the polar of the square antiprism, and let $D$ be a non-empty set of pairwise non-adjacent vertices of degree $3$ of $L$. Then $P(L, D)$ is an elementary section-prime $4$-polytope that is not a pyramid, of level $f_1(L) - 6 + abs(D)$.
  + Let $L$ be a simple $3$-polytope whose polar has a $4$-connected graph, and $D$ _any_ non-empty set of vertices of $L$. Then $P(L, D)$ is an elementary section-prime $4$-polytope that is not a pyramid, of level $f_1(L) - 6 + abs(D) + e(D)$.
  The polars of these polytopes have the same properties.
] <p3-thm-pushed-families>

#proof[
  (1) By @p2-prop-irreducible (1) no vertex of degree $3$ of $L$ lies on a triangle, so @p3-eq-star holds. If $L$ is a pyramid, $D$ is not the set of all vertices of its base, since no two points of $D$ are adjacent; so $P(L, D)$ is not a pyramid. Here $J$ is the subgraph of $I(L)$ induced on the nodes outside $D$. An induced $6$-cycle of $J$ is an induced $6$-cycle of $I(L)$, so it is $Lk(z)$ for a node $z$ of degree $3$ (@p2-prop-irreducible (2)). If $z in D$, it bounds a hexagon. If $z in.not D$, then
  no node of the three quadrilaterals around $z$ is in $D$, since their nodes are $z$ and the nodes of the cycle; so they are faces of $J$. Apply @p3-thm-J.

  (2) $L$ has no triangle, because all degrees of its polar are at least $4$. So @p3-eq-star holds, and $P(L, D)$ is not a pyramid. Let $(p, R_1, q, R_2, r, R_3)$ be an induced $6$-cycle of $J$. Two faces of a simple $3$-polytope with a common point share an edge. So $R_1$, $R_2$, $R_3$ are pairwise adjacent. They form a $3$-cycle in the graph of $L^*$, and as this graph is $4$-connected, the $3$-cycle bounds a face: $R_1$, $R_2$, $R_3$ are the three faces at a vertex $z$ of $L$. The points of $W$ in $R_1 inter R_2$ are those on
  the common edge $e$ of $R_1$ and $R_2$, which contains $z$. If $z in.not D$, then $z$ is a node of $J$ that lies in all three faces; $q != z$, since the cycle is induced; and $q$ is the other end of $e$, which is not in $D$. So the cycle is the boundary of the three quadrilaterals around $z$, and they are faces of $J$, because the nodes of each of them, such as $z, R_1, q, R_2$, are consecutive around $z$. If $z in D$, the only point of $W$ on $e$ is the next point at $z$, and the cycle bounds the hexagon of $z$. Apply @p3-thm-J.

  The levels are in @p3-thm-pushed. The last statement holds because $g_2$ and the properties "section-prime" and "not a pyramid" are invariant under polarity.
]

#corollary[
  + For every level $lev >= 7$ there is a section-prime elementary $4$-polytope that is not a pyramid.
  + Let $L$ be the prism over an $n$-gon, $n >= 4$. The polytopes $P(L, D)$ have $f_0 = 1 + 2 n + e(D)$ and $f_3 = 3 + n + abs(D)$; so different pairs $(abs(D), e(D))$ give different types.
] <p3-cor-section-prime-levels>

#proof[
  The polar of $L$ is the bipyramid over the $n$-gon, whose graph is $4$-connected (@p2-ex-irreducible). (2) follows from @p3-thm-pushed and @p3-thm-pushed-families (2). (1) We have $f_1(L) = 3 n$. Sets $D$ of pairwise non-adjacent vertices with $abs(D) = 1, ..., 2 floor(n \/ 2)$ exist and give the levels $3 n - 5, ..., 3 n - 6 + 2 floor(n \/ 2)$; for $n = 4$ these are $7, ..., 10$, for $n = 5$ they are $10, ..., 13$, and for $n = 6$ they are $13, ..., 18$. The interval for $n + 1$ begins at
  $3 n - 2 <= 3 n - 5 + 2 floor(n \/ 2)$. So all levels from $7$ on occur.
]

The number of the types $P(L, D)$ is certainly much larger than what (2) gives, as the prism has $4^n - 1$ non-empty sets $D$. To count them one would have to recognize $a$ and $K$ in $P(L, D)$; we have not done this.

== A second family: the polytopes $P_U$ <p3-sec-PU>

#theorem(name: [the polytopes $P_U$])[
  Let $U$ be a set of edges of the complete graph on the nodes $1, ..., 5$, and $tau_(i j) = {h_k : k != i, j}$. There is an elementary $4$-polytope $P_U$ with the ten vertices $h_1, ..., h_5$, $s_1, ..., s_5$ and the following facets: $tau_(i j) union {s_i, s_j}$ for each edge $i j in.not U$, and $tau_(i j) union {s_i}$ and $tau_(i j) union {s_j}$ for each $i j in U$. Its level is $10 + abs(U)$, and $P_emptyset$ has the type of $hyp^*$. If the edges in $U$ are pairwise disjoint, that is, if $U$ is a matching, then
  $P_U$ is section-prime. For $U = emptyset$ it is section-irreducible.
] <p3-thm-PU>

#proof[
  _Existence._ Begin with the simplex on $h_1, ..., h_5$, with the facets on $Sigma_i = {h_k : k != i}$. Glue simplices with the new vertices $s_1, ..., s_5$ onto the facets on $Sigma_1, ..., Sigma_5$, in this order. In the step $i$ let $M$ be the set of the triangles $tau_(i j)$ with $j < i$ and $i j in.not U$. When $s_i$ is added, the facet at the triangle $tau_(i j)$ is $tau_(i j) union {s_j}$ for $j < i$ and $Sigma_j$ for $j > i$; so the result has the facets of $P_U$. The vertex condition holds in every step: suppose that the three triangles of
  $Sigma_i$ through $h_k$ are in $M$. They are $tau_(i j)$ for three indices $j < i$, $j != k$. Then $h_k$ lies in the four facets $Sigma_i$ and $tau_(i j) union {s_j}$, and, for two of these indices $j$, $j'$, in a facet that contains $tau_(j j')$, which is none of these four. So $h_k$ is not simple. In all steps together $10 - abs(U)$ triangles are united, so $lev = 5 dot 4 - (10 - abs(U))$ by @p2-eq-level. For $U = emptyset$ the facets are those of $hyp^*$: let $h_k$ correspond to $O_k$ and $s_i$ to $T_i$; the vertex $i j$ of $hyp$ lies in $T_i$, $T_j$ and in the $O_k$ with
  $k != i, j$.

  _Sections of $P_U$, for all $U$._ A cofacial set that contains $s_i$ and $s_j$ lies in the facet $tau_(i j) union {s_i, s_j}$. Let $Sigma$ be a section. If $s_i, s_j in Sigma$, both other vertices are in $tau_(i j)$, and $Sigma$ is contained in this facet; a contradiction. If $Sigma$ contains exactly one $s_i$, the other three vertices are among the $h_k$. As $h_i$ is in no facet with $s_i$, they form a set $tau_(i j)$, and $Sigma$ is contained in a facet; a contradiction. So $Sigma$ consists of four of the $h_k$, and it is $Sigma_i$ for some $i$, the set of the neighbours of the simple vertex $s_i$.

  _Sections of $P_U^*$._ Every facet of $P_U$ has an underlying edge $i j$ and, if $i j in U$, a mark $i$ or $j$, the index of its vertex $s_i$ or $s_j$. A set of facets has a common vertex if and only if the underlying edges do not cover all five nodes, or all of them contain a node $i$ and the marked ones among them have the mark $i$. Let $Sigma^*$ be a section of $P_U^*$: four facets, every three with a common vertex, the four without. So the edges of $Sigma^*$ cover all five nodes.

  _Four different edges._ They form a tree on five nodes, or a triangle and a disjoint edge (proof of @p2-thm-hypersimplex (2)). In a path, in a tree with the degrees $3, 2, 1, 1, 1$ and in a triangle with a disjoint edge there are three edges that cover all nodes and have no common end (the same proof); so these cases are excluded. So the edges form a star with centre $i$. As the four facets have no common vertex, one of them has an edge $i j in U$ and the mark $j$. As $U$ is a matching, it is the only marked one. Then $Sigma^*$ is the set of the four facets adjacent to the tetrahedral facet
  $tau_(i j) union {s_i}$: at $tau_(i j)$ this is $tau_(i j) union {s_j}$, and at the triangle ${s_i} union (tau_(i j) without {h_k})$ it is the facet of $tau_(i k)$. So $Sigma^*$ is the set of the neighbours of a simple vertex of $P_U^*$.

  _Two facets of $Sigma^*$ with the same edge $i j in U$_, one with the mark $i$ and one with the mark $j$. Let $e$ and $f$ be the edges of the two others. If $e = f$, the four edges cover at most four nodes. Otherwise $e union f$ contains the three nodes other than $i$, $j$. So one of them, $e$ say, consists of two of these three nodes. Then the edges $i j$, $e$ and $f$ cover all nodes, and $i j$ and $e$ have no common end. So the facet with the mark $i$ and the two others are a triple without common vertex, a contradiction.

  So all sections of $P_U$ and of $P_U^*$ have a simplex piece. For $U = emptyset$ use @p2-thm-hypersimplex.
]

== The data, and a conjecture <p3-sec-section-prime-data>

#computation(name: [section-prime types])[
  + (`levels.cpp`.) @p3-tab-section-prime-levels gives the numbers of the section-prime types in the complete lists of the elementary types of level at most $13$ (@p3-sec-prelim). Every section-prime type in these lists that is not a pyramid is a $P(L, D)$ with @p3-eq-star, the type 7-4, or a $P_U$ or $P_U^*$.
  + (`pushed_test.cpp`.) For $7154$ pairs $(L, D)$ with @p3-eq-star, where $L$ has at most $16$ edges, the program computed all sections of $P(L, D)$ and of its polar from the incidences in @p3-thm-pushed. @p3-thm-pushed-polar, @p3-thm-pushed-all-sections (1), (2), @p3-thm-J and @p3-thm-pushed-families hold in all cases. In $1391$ cases $P(L, D)$ is section-prime, and in $328$ of these the condition of @p3-thm-J fails. So this condition is sufficient and not necessary.
  + (`pushed_hulls.py`.) For about $1000$ random pairs $(L, D)$, with random coordinates, the exact convex hull of the points in @p3-def-pushed has the facets given in @p3-thm-pushed. More than half of the pairs violate @p3-eq-star; there the facets are the same and $g_2 = 0$, provided that $W$ does not lie in a plane.
  + (`pushed_test.cpp`.) For the $34$ graphs $U$ on five nodes, $g_2(P_U) = 0$, and $P_U$ is section-prime exactly for the three matchings. These three types are not of the form $P(L, D)$ with @p3-eq-star.
] <p3-comp-section-prime>

#figure(
  table(
    columns: 6,
    align: (center, center, center, center, center, left),
    table.header[$lev$][types][section-prime][pyramids][$P(L, D)$, not a pyramid][other],
    [$4$], [$5$], [$3$], [$2$], [$0$], [7-4],
    [$5$], [$8$], [$0$], [$0$], [$0$], [],
    [$6$], [$33$], [$4$], [$3$], [$1$], [],
    [$7$], [$102$], [$4$], [$2$], [$2$], [],
    [$8$], [$398$], [$10$], [$4$], [$6$], [],
    [$9$], [$1626$], [$14$], [$6$], [$8$], [],
    [$10$], [$7155$], [$33$], [$14$], [$17$], [$hyp$, $hyp^*$],
    [$11$], [$32228$], [$76$], [$34$], [$40$], [$P_U$ with $abs(U) = 1$, and its polar],
    [$12$], [$149179$], [$233$], [$92$], [$139$], [$P_U$ for a matching $U$ with two edges, and its polar],
    [$13$], [$699344$], [$556$], [$222$], [$334$], [],
  ),
  caption: [The elementary types of the levels $4$ to $13$ and the section-prime ones among them (@p3-comp-section-prime (1)). The columns "pyramids" and "$P(L, D)$" count section-prime types; in the latter @p3-eq-star is required.],
) <p3-tab-section-prime-levels>

#conjecture(name: [section-prime types])[
  Every section-prime elementary $4$-polytope is a pyramid, a $P(L, D)$ with @p3-eq-star, the type 7-4, a $P_U$ for a matching $U$, or the polar of one of these.
] <p3-conj-section-prime>

The evidence is @p3-comp-section-prime (1): the conjecture holds up to level $13$, if the program is correct. It is moderate, since the number of the types $P(L, D)$ in these lists grows fast only from level $11$ on, and exceptions are known at the levels $4$, $10$, $11$ and $12$. For a proof one would need an argument that a section-prime polytope that is not a pyramid and not in the finite list has a vertex $a$ and a facet $K$ such that every other vertex is
simple or in $K$.

#remark[
  The type 7-4 may not be a real exception. One can admit in @p3-def-pushed also points $v_e$ on edges with only _one_ end in $D$, which means that the push stops before the other end. Then 7-4 is of this form: $L$ is the square pyramid, $D$ consists of one vertex $o$ of the base, and $v_e$ is on the edge from $o$ to the apex of $L$; every face of $L$ at $o$ contains at least four points of $Ve$. This was checked by computer (`seven_four.py`). With this definition the only exceptions in
  @p3-conj-section-prime would be the $P_U$ and their polars. We have not checked which results of this section remain true.
] <p3-rem-relaxed-push>
