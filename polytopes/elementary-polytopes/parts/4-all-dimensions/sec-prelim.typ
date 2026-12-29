#import "notation.typ": *

= Preliminaries <p4-sec-prelim>

== How this part extends Part II <p4-sec-extends>

The definitions of this part are made for all $d$. For $d = 4$ they agree with those of Part II, with one difference of names: a section of a $3$-polytope (@p4-def-section for $d = 3$) is called a triangular section in Part II. The following table shows which statements of Part II are extended.

#figure(
  table(
    columns: 3, align: (left, left, left), inset: (x: 6pt, y: 3.2pt),
    [subject], [$d = 4$], [here],
    [sections, the cut, $g_2$ of the pieces], [@p2-def-section, @p2-prop-cut], [@p4-def-section, @p4-prop-cut, @p4-prop-additive],
    [gluing, vertex condition], [@p2-def-gluing, @p2-thm-gluing], [@p4-def-gluing, @p4-thm-gluing],
    [rigid cores], [@p2-prop-cores, @p2-thm-cores-elem], [@p4-prop-core, @p4-thm-triples],
    [sections and related vertices], [@p2-thm-char], [@p4-thm-cliques],
    [bending a facet], [@p2-sec-bending-facet], [@p4-prop-bending, @p4-prop-bending-elementary],
    [classification], [@p2-cor-classification], [@p4-thm-classification],
    [decomposition], [@p2-cor-decomposition, @p2-cor-two-simplicial], [@p4-thm-decomposition, @p4-cor-two-simplicial],
    [sections of $P$ or $P^*$], [@p2-cor-S], [@p4-cor-polar],
    [rational realizations], [@p2-thm-rational], [@p4-thm-rational],
    [crossing sections, tree of pieces], [@p2-lem-crossing-sections, @p2-lem-sections-of-pieces, @p2-lem-tree], [@p4-lem-crossing, @p4-lem-sections-of-pieces, @p4-lem-tree],
  ),
  caption: [Statements of Part II and their versions for all $d$.],
) <p4-tab-extends>

We prove the statements in the last column completely. The proofs of the gluing theorem and of the bending have the same idea as those for $d = 4$, but they are written differently, since the pictures in $bb(R)^3$ are not available; so it is easier to read them here than to list the changes. The proof of the classification is different, and it uses the case $d = 4$. In @p4-sec-uniqueness the uniqueness theorems of Part III are extended in the same way; the correspondence is given there.

== Polytopes, faces and quotients <p4-sec-faces>

For polytopes we follow [Zie95], and the notation is that of the earlier parts. A $d$-polytope $P$ is a polytope of dimension $d$; we take $P subset bb(R)^d$ unless we say otherwise. Its _facets_ are the faces of dimension $d - 1$ and its _ridges_ those of dimension
$d - 2$; every ridge is the intersection of exactly two facets. We identify a face with the set of its vertices where this is
convenient. A vertex as a combinatorial object is written $v$, and its position is written $vb(v)$; in
phrases such as "$x$, $y$, $z$ are affinely independent" the positions are meant. We write $f_i$ for the number of $i$-faces. For a set $X$ of vertices, $cl(X)$ is the smallest face of $P$ that contains $X$; it is $P$ if $X$ lies in no facet.

*Two facts on convex sets.* A face of $P$ that contains a relative interior point of a convex subset of $P$ contains the
subset, because an affine function that defines the face is non-negative on the subset and vanishes at a relative interior
point of it. So a convex subset of $partial P$ lies in a facet.

*Quotients.* For a $k$-face $Theta$ of $P$ the _quotient_ $P \/ Theta$ is a polytope of dimension $d - k - 1$ whose $j$-faces correspond to the $(j + k + 1)$-faces of $P$ that
contain $Theta$, with inclusions preserved [Zie95, Thm 2.7]. For a vertex $v$ it is the _vertex figure_ $P \/ v$ [Zie95, Prop. 2.4]. It can be realized as $P inter H$ for a hyperplane $H$ that separates $v$ from the other vertices; the
vertices of $P \/ v$ are then the points in which the edges at $v$ meet $H$. We label the vertices of $P \/ v$ by the neighbours of $v$. So a face of $P \/ v$ is a set of neighbours of $v$, namely the set of the neighbours of $v$ in a face of $P$ that contains $v$.

*Simple vertices.* A vertex $v$ of $P$ is _simple_ if it lies in exactly $d$ facets. Then $P \/ v$ has $d$ facets, so it is a simplex, and $v$ has exactly $d$ neighbours. Conversely, a vertex with $d$ neighbours is simple. If $P$ is not a simplex, then $f_0 >= d + 2$.

*Pyramids.* We write $pyr(C)$ or $e * C$ for the pyramid over $C$ with apex $e$, and $pyr^k$ for the $k$-fold pyramid. A vertex $e$ of $P$ is an apex of $P$, that is, $P = e * C$ for a facet $C$, if and only if all other vertices of $P$ lie in one facet. _This
is the case if and only if $e$ lies in all facets of $P$ but one._ Indeed, the facets of $e * C$ are $C$ and the pyramids $e * C'$ over the facets $C'$ of $C$. Conversely let $C$ be the only facet that does not contain $e$, and let $w != e$ be a vertex outside $C$. Every facet that contains $w$ contains
$e$. But the intersection of the facets that contain $w$ is $w$, a contradiction. So all vertices other than $e$ lie in $C$. An apex is adjacent to all other vertices, and $(e * C) \/ e = C$. More generally, for a finite set $E$ of new points let $E * B$ be the $abs(E)$-fold pyramid over $B$ with the apexes in $E$. Its facets are $(E without {x}) * B$ for $x in E$ and
$E * B'$ for the facets $B'$ of $B$. If $B$ is not a pyramid, then $E$ is the set of all apexes of $E * B$: a vertex $b$ of $B$ is missed by the facets $E * B'$ with $b in.not B'$, and there are at least two of them.

*Graphs.* For a vertex $v$ let $N(v)$ be the set of its neighbours in the graph of $P$ and $N[v] = N(v) union {v}$. The points of $N[v]$ affinely span $bb(R)^d$, since $P$ lies in the cone with apex $vb(v)$ that is spanned by the edges at $v$. A graph is
$k$-connected if it has more than $k$ nodes and remains connected after the removal of any set of fewer than $k$ nodes.

#known("Theorem", "Balinski; see [Zie95, Thm 3.14]")[
  The graph of a $d$-polytope is $d$-connected.
] <p4-thm-balinski>

In particular the graph of the polar polytope is connected. So a non-empty set of facets of $P$ that contains with every facet all facets adjacent to it, that is, those that share a ridge with it, is the set of all facets.

#lemma[
  Let $Theta$ be a face of a $d$-polytope $P$ with $k = dim Theta <= d - 2$. The faces of dimension $k + 1$ that contain $Theta$ together affinely span $bb(R)^d$.
] <p4-lem-span>

#proof[
  Let $vb(z)$ be a relative interior point of $Theta$ and $C$ the cone spanned by $P - vb(z)$. It is a $d$-dimensional polyhedral cone, and the largest linear subspace in $C$ is the direction space $L$ of $Theta$. The image of $C$ in $bb(R)^d \/ L$ is a
  pointed cone of dimension $d - k$. It is generated by its extreme rays, and these are the images of the $(k+1)$-faces of $P$ that contain $Theta$.
]

== Bars, $g_2$ and rigidity <p4-sec-rigidity>

Two different vertices of a polytope $P$ are _related_ if they are adjacent or lie in a common $2$-face. This holds if and only if $dim cl(x, y) <= 2$. If $x$ and $y$ are related and not adjacent, then $cl(x, y)$ is a $2$-face and $x y$ is a diagonal of it. Let $W^2_v$ be the set that consists of $v$ and of all vertices related to $v$. It contains $N[v]$. For a set $U$ of vertices let
$W^2_U = union.big_(u in U) W^2_u$.

Triangulate every $2$-face of $P$ without new vertices. The edges of $P$ and the diagonals of $2$-faces that are used are called the _bars_, and the bars form a _framework of Kalai_ $Fw$ of $P$ [Kal87, §4]. A polygon with $r$ vertices is triangulated by $r - 3$ diagonals; so the number of bars is
$ bars(P) = f_1 + sum_R (f_0 (R) - 3) , $ <p4-eq-bars>
where $R$ runs over the $2$-faces, for every choice of the triangulations. The related pairs are the pairs that are bars of some framework of Kalai. If both ends of a bar lie in a face $Theta$ of $P$, then the bar lies in $Theta$, because the smallest face that contains the ends is the bar or a $2$-face of which it is a diagonal.
So the bars with both ends in $Theta$ form a framework of Kalai of $Theta$. We put
$ g_2(P) = bars(P) - d f_0 + binom(d + 1, 2) $ <p4-eq-g2>
for a $d$-polytope $P$. For $d >= 3$ this is the toric $g_2$ @p1-eq-elem-g2, since $sum_R (f_0 (R) - 3) = f_(0 2) - 3 f_2$. For $d <= 2$ it is zero.

#definition(name: "[Kal87, p. 145]")[
  A $d$-polytope, $d >= 3$, is _elementary_ if $g_2(P) = 0$.
] <p4-def-elementary>

Every $3$-polytope is elementary, by Euler's formula. We call polytopes of dimension at most $2$ elementary too.

For a pair ${x, y}$ of vertices, $rho(x y)$ is its row in the rigidity matrix: it has
$vb(x) - vb(y)$ at $x$, $vb(y) - vb(x)$ at $y$ and zero elsewhere. A _velocity field_ on a set $X$ of points is a family $vb(mu) = (vb(mu)_x)_(x in X)$ of vectors in $bb(R)^d$. It is orthogonal to $rho(x y)$ if and only if
$(vb(x) - vb(y)) dot (vb(mu)_x - vb(mu)_y) = 0$. It is _trivial_ if it is the restriction of an infinitesimal isometry
$vb(x) |-> S vb(x) + vb(s)$, with a skew-symmetric matrix $S$ and a vector $vb(s)$; trivial fields are orthogonal to all rows. A framework on a set of points that affinely spans $bb(R)^d$ is _infinitesimally rigid_ if every field that is orthogonal to the rows of its bars is trivial. It is _stress-free_ if these rows are linearly independent. We use two simple facts.

#lemma[
  + An infinitesimal isometry of $bb(R)^d$ that vanishes on a set of points whose affine span has dimension at least $d - 1$ is zero. So two infinitesimal isometries that agree on such a set are equal.
  + If the points of $X$ affinely span $bb(R)^d$, every velocity field on $X$ that is orthogonal to the rows of all pairs in $X$ is trivial. So, if $B$ is a set of pairs, the rows of all pairs in $X$ are in the span of the rows of $B$ if and only if every field that is orthogonal to the rows of $B$ is trivial on $X$.
] <p4-lem-isometries>

#proof[
  (1) The matrix $S$ vanishes on a subspace of dimension at least $d - 1$, so it has rank at most $1$. A skew-symmetric matrix has even rank. So $S = 0$, and then $vb(s) = vb(0)$.

  (2) After a translation and after subtracting a constant field we may assume that $vb(0) in X$ and $vb(mu)_(vb(0)) = vb(0)$. Then $vb(x) dot vb(mu)_x = 0$ and $vb(x) dot vb(mu)_y + vb(y) dot vb(mu)_x = 0$ for all $x, y in X$. Choose a basis $vb(x)_1, ..., vb(x)_d$ of $bb(R)^d$ in $X$ and let $S$ be the matrix with $S vb(x)_i = vb(mu)_(x_i)$.
  The equations for the $vb(x)_i$ say that $S$ is skew-symmetric. For $y in X$ we have $vb(x)_i dot vb(mu)_y = - vb(y) dot S vb(x)_i = vb(x)_i dot S vb(y)$ for all $i$, so $vb(mu)_y = S vb(y)$. The second statement follows by duality of a subspace and its orthogonal space.
]

#known("Theorem", [Whiteley [Whi84]; Kalai [Kal87, §4]; in this form @p1-thm-rigid; for $d = 3$ Alexandrov [Ale05]])[
  Let $P$ be a $d$-polytope, $d >= 3$. For every triangulation of the $2$-faces without new vertices, the framework of Kalai of $P$ is infinitesimally rigid, and its space of self-stresses, the linear dependencies of the rows of the bars, has dimension $g_2(P)$. In particular $g_2(P) >= 0$.
] <p4-thm-rigid>

So if $P$ is elementary, then every framework of Kalai of $P$ is stress-free and has
$ d f_0 - binom(d + 1, 2) $ <p4-eq-number-of-bars>
bars. This is used in the following form: _if a bar $x y$ of a framework $Fw$ of an elementary polytope satisfies that $rho(x y)$ lies in the span of the rows of a set $B$ of bars of $Fw$, then $x y in B$._

== Faces, quotients and polars of elementary polytopes <p4-sec-elementary-faces>

Let $g_1(Q) = f_0(Q) - dim Q - 1$ for a polytope $Q$. So $g_1(Q) >= 0$, with equality if and only if $Q$ is a simplex.

#known("Theorem", [Braden [Bra06, Thm 1.2]; conjectured by Kalai; the coefficient of $t^2$ in @p1-thm-mono])[
  For every polytope $P$ and every proper face $Theta$ of $P$,
  $ g_2(P) >= g_2(Theta) + g_1(Theta) g_1(P \/ Theta) + g_2(P \/ Theta) . $
] <p4-thm-mono>

#corollary(name: "Kalai; [Kal94, Thm 4.3] in the author's version")[
  Let $P$ be an elementary polytope and $Theta$ a non-empty proper face of $P$. Then $Theta$ and $P \/ Theta$ are elementary, and $Theta$ or $P \/ Theta$ is a simplex. In particular a $2$-face with at least four vertices lies in exactly $d - 2$ facets.
] <p4-cor-faces>

#proof[
  All terms on the right hand side of @p4-thm-mono are non-negative, so all are zero. If $Theta$ is a $2$-face with at least four vertices, then $P \/ Theta$ is a simplex of dimension $d - 3$ and has $d - 2$ facets.
]

#known("Theorem", "Kalai; see [Bra06, Thm 4.5]")[
  A polytope is elementary if and only if its polar is.
] <p4-thm-polar>

@p4-thm-polar is not used in the proof of the classification. It is used in the statements on polars in @p4-sec-classification and in @p4-sec-uniqueness to @p4-sec-face-numbers. The number $g_2$ itself is invariant under polarity for $d = 4$, but not for $d >= 5$. For example, the product of a triangle and a tetrahedron has $12$ vertices, $30$ edges and $18$ quadrilateral $2$-faces, so
$g_2 = 48 - 60 + 15 = 3$. Its polar is simplicial with $7$ vertices, any two of them adjacent, so for the polar $g_2 = 21 - 35 + 15 = 1$.

#known("Theorem", "Kalai [Kal87, Thm 1.1]")[
  A simplicial $d$-polytope, $d >= 4$, is elementary if and only if it is stacked, that is, if it is obtained from a simplex by repeatedly gluing a simplex onto a facet. More generally, a triangulated $(d-1)$-manifold, $d >= 4$, with $f_1 - d f_0 + binom(d + 1, 2) = 0$ is the boundary complex of a stacked $d$-polytope.
] <p4-thm-stacked>

A stacked polytope that is not a simplex has a simple vertex, namely the last vertex added.

== The incidence equations <p4-sec-incidence>

Let $P$ be a realization of a $d$-polytope with vertices $vb(v)_i$ and facets $F_j$. Put $vb(V)_i = (vb(v)_i, 1) in bb(R)^(d + 1)$, and let $H_j$ be a linear form on $bb(R)^(d + 1)$ with
$H_j (vb(V)_i) = 0$ for $i in F_j$ and $H_j (vb(V)_i) > 0$ for $i in.not F_j$. It is determined by $P$ up to a positive factor.

#known("Theorem", [@p1-prop-elem-cone])[
  Let $P$ be a realization of an elementary $d$-polytope, $d >= 3$. If numbers $omega_(i j)$, one for every incident pair $i in F_j$, satisfy
  $ sum_(j : i in F_j) omega_(i j) H_j = 0 "for every vertex" i quad "and" quad sum_(i in F_j) omega_(i j) vb(V)_i = 0 "for every facet" F_j , $ <p4-eq-stress>
  then all $omega_(i j)$ vanish.
] <p4-thm-incidence>

This says that the differentials of the incidence equations $H_j (vb(V)_i) = 0$ are linearly independent at $P$. It is the main result of Part I, stated as @p1-thm-elem for realizations with the origin in the interior and as @p1-prop-elem-cone for all families of vectors and forms with the signs above, the _cones_ over the type of $P$. We use it in @p4-sec-bending.

== The hypersimplex <p4-sec-hypersimplex>

For $m >= 3$ the _hypersimplex_ $hyp(m)$ is the convex hull of the points $vb(e)_i + vb(e)_j$, $1 <= i < j <= m$, in $bb(R)^m$, where $vb(e)_1, ..., vb(e)_m$ is the standard basis. We write $i j$ for the vertex $vb(e)_i + vb(e)_j$ and think of the vertices as the edges of the complete graph on the _nodes_ $1, ..., m$. We use the following standard facts for $m >= 5$.

- The dimension of $hyp(m)$ is $m - 1$. (The letters $T_1$, $T_2$ are also used for the simplex facets in a gluing, @p4-def-gluing; the context makes clear which is meant.) Its facets are the $m$ sets
  $ T_i = {i j : j != i} quad "and" quad O_i = {j k : j, k != i} . $
  They are given by the inequalities $x_i <= 1$ and $x_i >= 0$. The facet $T_i$ is a simplex with $m - 1$ vertices, and $O_i$ is a copy of $hyp(m - 1)$. For $m = 4$ the polytope $hyp(4)$ is the octahedron, whose eight facets are the $T_i$ and the $O_i$, all triangles.
- Two vertices $i j$, $k l$ are adjacent if and only if the edges $i j$ and $k l$ of the complete graph have a common node. All $2$-faces are triangles. So related vertices are adjacent.
- $O_i inter O_j = hyp(m - 2)$ on the other $m - 2$ nodes, $T_i inter O_j = {i k : k != i, j}$ for $i != j$, $T_i inter T_j = {i j}$ for $i != j$, and $T_i inter O_i = emptyset$.
- $hyp(m)$ is elementary @p1-ex-elem: the number of bars is the number of pairs of edges with a common node, $m binom(m - 1, 2) = (m - 1) binom(m, 2) - binom(m, 2)$, in agreement with @p4-eq-number-of-bars for $d = m - 1$.
- $hyp(m)$ is not a pyramid, because the vertex $i j$ is missed by the two facets $O_i$ and $O_j$.

The ridges of $hyp(m)$, $m >= 5$, that lie in the facet $O_i$ are the sets $O_i inter O_j$ and $O_i inter T_j$, $j != i$. In the facet $O_i = hyp(m - 1)$ they are the facets of the two kinds.
