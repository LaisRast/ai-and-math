#import "notation.typ": *

= Related vertices <p4-sec-cliques>

In this section we show that in an elementary $d$-polytope $d$ pairwise related vertices form a section or lie in a facet (@p4-thm-cliques). For $d = 4$ this is @p2-thm-char. The two tools are rigid subframeworks (@p4-prop-core), for arbitrary polytopes, and the independence of the bars of an elementary polytope.

== Rigid cores <p4-sec-cores>

We need the fact that the cone over a rigid framework is rigid. It is due to Whiteley [Whi83], as quoted in [SW12, Thm 3.1]. The points of the cone may be moved along the rays from the apex, see [SW12, §3.3]. (The numbers are those of the arXiv version.) We include a proof in the form that is used.

#lemma(name: "coning")[
  Let $v$ be a vertex of a $d$-polytope $P$, $d >= 4$, and fix a framework of Kalai of the vertex figure $P \/ v$. The rows $rho(x y)$ of all pairs $x, y in N[v]$ are in the span of the rows $rho(v x)$, $x in N(v)$, and $rho(x y)$ for the bars $x y$ of the framework of $P \/ v$.
] <p4-lem-coning>

Recall that the vertices of $P \/ v$ are labelled by $N(v)$. A bar $x y$ of $P \/ v$ is an edge or a diagonal of a $2$-face of $P \/ v$, so $x$ and $y$ lie in a common $3$-face of $P$ that contains $v$.

#proof[
  We may assume that $vb(v) = vb(0)$. Realize $P \/ v$ in a hyperplane $H = {vb(z) : vb(n) dot vb(z) = 1}$ such that $vb(n) dot vb(x) > 0$ for the vertices $x != v$ of $P$. The vertex $x in N(v)$ of $P \/ v$ has the position $vb(x)' = vb(x) \/ alpha_x$ with $alpha_x = vb(n) dot vb(x) > 0$. Let $vb(u) = vb(n) \/ abs(vb(n))^2$ and $vb(x)' = vb(u) + vb(x)''$ with $vb(x)'' in vb(n)^perp$. So the
  points $vb(x)''$ are a realization of $P \/ v$ in the $(d-1)$-dimensional space $vb(n)^perp$.

  Let $vb(mu)$ be a velocity field on $N[v]$ that is orthogonal to the given rows. By @p4-lem-isometries (2) we have to show that it is trivial. After subtracting a constant field we have $vb(mu)_v = vb(0)$. So $vb(x) dot vb(mu)_x = 0$ for $x in N(v)$, and therefore $vb(x) dot vb(mu)_y + vb(y) dot vb(mu)_x = 0$ for all bars $x y$ of $P \/ v$. Put $vb(mu)_x = alpha_x vb(mu)'_x$. Then
  $ vb(x)' dot vb(mu)'_x = 0 , quad quad vb(x)' dot vb(mu)'_y + vb(y)' dot vb(mu)'_x = 0 . $
  Write $vb(mu)'_x = s_x vb(n) + vb(nu)_x$ with $s_x in bb(R)$ and $vb(nu)_x in vb(n)^perp$. Since $vb(u) dot vb(n) = 1$, the equations are $s_x = - vb(x)'' dot vb(nu)_x$ and $s_y + vb(x)'' dot vb(nu)_y + s_x + vb(y)'' dot vb(nu)_x = 0$, so
  $ (vb(x)'' - vb(y)'') dot (vb(nu)_x - vb(nu)_y) = 0 $
  for all bars $x y$ of $P \/ v$. By @p4-thm-rigid, applied to $P \/ v$ of dimension $d - 1 >= 3$, there are a skew-symmetric linear map $S''$ of $vb(n)^perp$ and $vb(w) in vb(n)^perp$ with $vb(nu)_x = S'' vb(x)'' + vb(w)$ for all $x in N(v)$. So $s_x = - vb(x)'' dot vb(w)$ and
  $ vb(mu)'_x = S'' vb(x)'' + vb(w) - (vb(x)'' dot vb(w)) vb(n) . $
  Let $S$ be the linear map of $bb(R)^d$ with $S(vb(u)) = vb(w)$ and $S(vb(z)) = S'' vb(z) - (vb(z) dot vb(w)) vb(n)$ for $vb(z) in vb(n)^perp$. For $vb(y) = c vb(u) + vb(z)$ we have $vb(y) dot S(vb(y)) = c (vb(z) dot vb(w)) - (vb(z) dot vb(w)) c = 0$; so $S$ is skew-symmetric. Finally $vb(mu)'_x = S(vb(x)')$ and $vb(mu)_x = S(vb(x))$, also for $x = v$. So $vb(mu)$ is trivial.
]

#proposition(name: [rigid cores; for $d = 4$ @p2-prop-cores])[
  Let $P$ be a $d$-polytope, $d >= 4$, with a framework of Kalai $Fw$, and let $U$ be a non-empty set of vertices that induces a connected subgraph of the graph of $P$. For all $x, y in W^2_U$ the row $rho(x y)$ is in the span of the rows of the bars of $Fw$ that are contained in $3$-faces of $P$ that meet $U$.
] <p4-prop-core>

#proof[
  Let $B_U$ be the set of these bars and $vb(mu)$ a velocity field on $W^2_U$ that is orthogonal to the rows of the bars in $B_U$. We show that $vb(mu)$ is trivial. Note that every bar in $B_U$ has both ends in $W^2_U union (union.big Theta)$, where $Theta$ runs over the $3$-faces that meet $U$; so we take $vb(mu)$ to be defined on this larger set, and we show that it is trivial on $W^2_U$. By duality this gives the claim.

  (a) _For $x$, $y$ in a $3$-face $Theta$ that meets $U$ the field is orthogonal to $rho(x y)$._ Let $vb(nu)_x$ be the orthogonal projection of $vb(mu)_x$ to the direction space of $aff Theta$. The field $vb(nu)$ is orthogonal to the bars in $Theta$, which are a framework of Kalai of $Theta$, so it is trivial in $aff Theta$ by @p4-thm-rigid. So it is orthogonal to $rho(x y)$, and so is $vb(mu)$.

  (b) _Let $v in U$. The field is trivial on $W^2_v$._ By (a) it is orthogonal to the rows $rho(v x)$, $x in N(v)$, and to the rows of the bars of a framework of $P \/ v$. By @p4-lem-coning and @p4-lem-isometries (2) it is trivial on $N[v]$. After subtracting an infinitesimal isometry it vanishes on $N[v]$. Let $w in W^2_v without N[v]$ and let $R = cl(v, w)$, a $2$-face. For every $3$-face $Theta$
  that contains $R$ the points of $N[v] inter Theta$ span $aff Theta$, and by @p4-lem-span these spaces together span $bb(R)^d$. By (a), $(vb(w) - vb(x)) dot vb(mu)_w = 0$ for all points $x$ of $N[v]$ in these $3$-faces. The vectors $vb(w) - vb(x)$ span $bb(R)^d$, since the points $vb(x)$ affinely span $bb(R)^d$. So $vb(mu)_w = vb(0)$.

  (c) By (b), for every $v in U$ there is an infinitesimal isometry $A_v$ that agrees with $vb(mu)$ on $W^2_v$. If $v, v' in U$ are adjacent, then $W^2_v inter W^2_(v')$ contains the vertices of all $2$-faces that contain the edge $v v'$. They affinely span $bb(R)^d$ (@p4-lem-span). So $A_v = A_(v')$ by @p4-lem-isometries (1). Since $U$ induces a connected graph, all $A_v$ are equal, and $vb(mu)$ is trivial on $W^2_U$.
]

== Pairwise related vertices <p4-sec-pairwise>

#theorem(name: [for $d = 4$ @p2-thm-cores-elem])[
  Let $P$ be an elementary $d$-polytope, $d >= 4$, and $U$ a non-empty set of vertices that induces a connected subgraph of the graph. If $x, y in W^2_U$ are related, then $x$ and $y$ lie in a common $3$-face of $P$ that meets $U$. In particular, any three pairwise related vertices lie in a common $3$-face.
] <p4-thm-triples>

#proof[
  Choose a framework of Kalai $Fw$ such that $x y$ is a bar. By @p4-prop-core the row $rho(x y)$ is in the span of the rows of the bars in the $3$-faces that meet $U$. The rows of the bars of $Fw$ are linearly independent, because $g_2(P) = 0$ (@p4-thm-rigid). So $x y$ is one of these bars. For the last statement let $x$, $y$, $z$ be pairwise related and take $U = {z}$. Then $x, y in W^2_z$, and a $3$-face that meets $U$ contains $z$.
]

#proposition[
  Let $P$ be an elementary $d$-polytope, $d >= 3$, and $1 <= k <= d - 1$. Any $k$ pairwise related vertices of $P$ lie in a face of $P$ of dimension at most $k$.
] <p4-prop-k-related>

#proof[
  For $k <= 2$ this is the definition of related pairs, and for $k = 3$, $d >= 4$, it is @p4-thm-triples. Let $k >= 4$, so $d >= 5$. We use induction on $d$. Let $X$ be the set of the $k$ vertices.

  _Two elements $x$, $y$ of $X$ are not adjacent._ Then $R = cl(x, y)$ is a $2$-face with at least four vertices, and by @p4-cor-faces the quotient $P \/ R$ is a simplex, of dimension $d - 3$. For each of the other $k - 2$ elements $z$ there is by @p4-thm-triples a $3$-face that contains $x$, $y$ and $z$; it contains $R$, so it corresponds to a vertex of $P \/ R$. These at most $k - 2$ vertices of the simplex $P \/ R$ lie in a face of $P \/ R$ of dimension at most
  $k - 3 <= d - 4$. This is a proper face of $P \/ R$, and it corresponds to a face of $P$ of dimension at most $k$ that contains $X$.

  _All elements of $X$ are pairwise adjacent._ Let $x in X$. The other $k - 1$ elements are neighbours of $x$, so they are vertices of $P \/ x$, an elementary polytope of dimension $d - 1 >= 4$ (@p4-cor-faces). Two of them, $y$ and $z$, lie with $x$ in a common $3$-face of $P$ (@p4-thm-triples); so $y$ and $z$ lie in a common $2$-face of $P \/ x$ and are related in $P \/ x$. Since $k - 1 <= (d - 1) - 1$, by induction these $k - 1$ vertices lie in
  a face of $P \/ x$ of dimension at most $k - 1$. So $X$ lies in a face of $P$ of dimension at most $k$.
]

#theorem(name: [for $d = 4$ @p2-thm-char])[
  Let $P$ be an elementary $d$-polytope, $d >= 3$. A set of $d$ vertices of $P$ is a section if and only if its elements are pairwise related and it lies in no facet.
] <p4-thm-cliques>

#proof[
  The elements of a section are pairwise related by @p4-lem-section (4), and a section lies in no facet. Conversely, any $d - 1$ elements of a set of $d$ pairwise related vertices lie in a face of dimension at most $d - 1$ by @p4-prop-k-related, so in a facet.
]

#example[
  The assumption that $P$ is elementary is needed. For $d >= 4$ let $P$ be the free sum of a triangle and a $(d-2)$-simplex: the convex hull of a triangle and a $(d-2)$-simplex that lie in complementary subspaces and have $vb(0)$ in their relative interiors. It is simplicial with $d + 2$ vertices, and any two vertices are adjacent, so
  $ g_2(P) = binom(d + 2, 2) - d (d + 2) + binom(d + 1, 2) = 1 . $
  The three vertices of the triangle lie in no common facet. So a set of $d$ vertices that contains them has pairwise adjacent elements and lies in no facet, but it is not a section, because for $d >= 4$ one can omit an element that is not a vertex of the triangle.
] <p4-ex-free-sum>

#remark[
  Adiprasito, Burens and Nevo study pairwise adjacent vertices of polytopes with vanishing toric $g$-numbers; for $k = 2$ the last statement of [ABN18, Thm 1.3] says that in a $d$-polytope with $g_2 = 0$, $d >= 4$, three pairwise adjacent vertices that do not form a $2$-face lie in a common facet. @p4-thm-triples gives a $3$-face and allows related vertices.
]

== The building blocks <p4-sec-blocks>

#definition[
  For $d >= 4$ let $BB_d$ be the set of the following $d$-polytopes:
  - the $d$-simplex;
  - the iterated pyramids $pyr^(d-3)(K)$, where $K$ is a $3$-polytope that is not a tetrahedron and has no triangular section;
  - the iterated pyramids $pyr^(d - m + 1)(hyp(m))$ with $5 <= m <= d + 1$.
] <p4-def-blocks>

By @p4-cor-no-section the condition on $K$ says that the graph of $K$ is $4$-connected. The smallest $K$ is the octahedron $hyp(4)$. For $d = 4$ the last family consists of $hyp(5)$ only. The set $BB_(d+1)$ consists of the pyramids over the elements of $BB_d$ and of $hyp(d + 2)$.

#lemma[
  Let $d >= 4$.
  + The elements of $BB_d$ are elementary and have no section.
  + Every element of $BB_d$ other than the simplex has the form $E * B$, where $E$ is the set of its apexes, $abs(E) = d - dim B$, and $B$ is one of the $3$-polytopes $K$ of @p4-def-blocks or $hyp(m)$, $5 <= m <= d + 1$. Here $B$ is not a pyramid. Every facet of $B$ is a simplex or not a pyramid.
  + In a $3$-polytope $K$ of @p4-def-blocks every vertex has at least four neighbours.
] <p4-lem-blocks>

#proof[
  (3) A vertex with three neighbours is simple, and $K$ is not a tetrahedron; use @p4-cor-no-section (2).

  (2) A pyramid over an $r$-gon with $r >= 4$ has vertices with three neighbours, so $K$ is not a pyramid by (3). By @p4-sec-hypersimplex, $hyp(m)$ is not a pyramid for $m >= 5$. So $E$ is the set of all apexes of $E * B$ (@p4-sec-faces). The facets of $K$ are polygons, and a polygon with at least four vertices is not a pyramid. The facets of $hyp(m)$, $m >= 5$, are simplices and copies of $hyp(m - 1)$, which is the octahedron for $m = 5$; so these are not pyramids.

  (1) By @p4-lem-pyramid it is enough to consider $K$ and $hyp(m)$, $m >= 5$. All $3$-polytopes are elementary, and $K$ has no section by definition. The polytope $hyp(m)$ is elementary by @p4-sec-hypersimplex. Its dimension is $m - 1 >= 4$, and the elements of a section of it would be $m - 1$ pairwise related vertices. Related vertices of $hyp(m)$ are adjacent. So they are $m - 1 >= 4$ edges of the complete graph on $m$ nodes, any two of which have a common node. More than three such edges
  have a node $i$ common to all. So they are all $m - 1$ edges at $i$, and they form the facet $T_i$, a contradiction.
]
