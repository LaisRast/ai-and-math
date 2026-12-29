#import "notation.typ": *
#import "fig-bending.typ": fig-bending
#import "fig-twostars.typ": fig-twostars

= Bending a facet, and the edges of polytopes without section <p2-sec-bending>

This section and the next one prove the classification of the elementary $4$-polytopes without
section and the decomposition theorem. Let $P$ be an elementary $4$-polytope without section. Its facets are $3$-polytopes, and they may
have triangular sections. In @p2-sec-bending-facet we remove these: a small motion of the vertices bends such a facet along the triangle into two facets, and the
new polytope is again elementary and without section. In @p2-sec-three-related and @p2-sec-three-facets we study a polytope
that is bent as far as possible. By counting the bars in the facets at the two ends of an edge we show that every edge lies in exactly three facets, unless $P$ is a pyramid (@p2-prop-three-facets).

For vertices $x$, $y$ of a polytope $P$ let $cl_P (x, y)$ be the smallest face of $P$ that contains both. So $x != y$ are related if and only if $dim cl_P (x, y) <= 2$. Two different vertices are
related if and only if they lie in at least two common facets, and they are adjacent if they lie in at least three; for the intersection of two facets has dimension at most $2$, and that of three facets dimension at most $1$.

== Bending a facet <p2-sec-bending-facet>

We need three facts on a triangular section of a $3$-polytope (@p2-def-tri-section).

#lemma(name: [a triangular section of a $3$-polytope])[
  Let $Sigma$ be a triangular section of a $3$-polytope $F$. By @p2-thm-pyr-sections (2) the plane $aff Sigma$ cuts $F$ into two $3$-polytopes. Let $F'$ and $F''$ be their vertex sets, so
  $F' union F'' = vert F$ and $F' inter F'' = Sigma$. We call a pair $p, q$ with $p in F' without Sigma$ and $q in F'' without Sigma$ a _crossing_ pair.
  + The vertices of a crossing pair are not adjacent.
  + Let $R$ be a $2$-face of $F$ with vertices in $F' without Sigma$ and in $F'' without Sigma$. Then $R inter Sigma = {u, w}$ for a diagonal $u w$ of $R$, and $aff Sigma$ divides $R$ along $u w$ into the polygons with
    the vertex sets $R inter F'$ and $R inter F''$.
  + If $u, w in Sigma$ are not adjacent, then the $2$-face of $F$ that contains them has vertices in $F' without Sigma$ and in $F'' without Sigma$.
] <p2-lem-facet-section>

#proof[
  (1) If an edge joined the vertices of a crossing pair, its intersection with $aff Sigma$ would be a vertex of both parts of $F$ and not a vertex of $F$, against @p2-thm-pyr-sections (2).

  (2) Since $aff Sigma inter F = conv Sigma$, the set $R inter aff Sigma = R inter conv Sigma$ is a face of the triangle $conv Sigma$, and it is not the whole triangle, because $Sigma$ lies in no $2$-face. As $R$ has
  vertices strictly on both sides, it is a segment that meets the relative interior of $R$. So it is an edge $u w$ of the triangle, and $R inter Sigma = {u, w}$.

  (3) By @p2-def-tri-section $u$ and $w$ lie in a common $2$-face $R$, and it is unique, since they are not adjacent. Relative interior points of the segment $u w$ are relative interior points of $R$ and lie in $aff Sigma$, and $aff Sigma != aff R$.
  So $R$ has points strictly on both sides of $aff Sigma$, and hence vertices.
]

Bending uses the main theorem of Part I. Let $P$ be a realization of a $4$-polytope with vertices $vb(v)_i$ and facets $F_j$. Put $vb(V)_i = (vb(v)_i, 1) in bb(R)^5$, and let $H_j$ be a linear form on $bb(R)^5$ with
$H_j (vb(V)_i) = 0$ for $i in F_j$ and $H_j (vb(V)_i) > 0$ for $i in.not F_j$. A stress is a solution $omega = (omega_(i j))_(i in F_j)$ of the equations @p1-eq-hom-pre,
$ sum_(j : i in F_j) omega_(i j) H_j = 0 "for every vertex" i, quad quad sum_(i in F_j) omega_(i j) vb(V)_i = 0 "for every facet" F_j . $
If $P$ is elementary, then $omega = 0$ is the only solution (@p1-prop-elem-cone); in other words, the differentials of the incidence equations $H_j (vb(V)_i) = 0$ are linearly independent at $P$.

For the rest of this subsection let $P$ be a realization of an elementary $4$-polytope with vertex set $V$ and facets $F_j$, let $F$ be one of the facets, $Sigma$ a triangular section of $F$, and let $F'$, $F''$ be as in @p2-lem-facet-section.
We move the vertices of $P$ a little such that $F'$ and $F''$ become two facets; see @p2-fig-bending.

#fig-bending() <p2-fig-bending>

#proposition(name: [bending])[
  In every neighbourhood of $P$ there is a $4$-polytope $Ph$, with vertices labelled by $V$, whose facets have the following vertex sets: the facets $F_j != F$ of $P$, and $F'$ and $F''$.
] <p2-prop-bending>

We call $Ph$ a _bending of $P$ along $Sigma$_. That $Ph$ is near $P$ means that corresponding vertices are near.

#proof[
  _A smooth point._ Consider vectors $vb(V)_i in bb(R)^5$, $i in V$, and linear forms $H_j$ for the facets $F_j != F$ and $H'$, $H''$ on $bb(R)^5$ as unknowns, with the equations
  $ H_j (vb(V)_i) = 0 quad (i in F_j != F), quad quad H'(vb(V)_i) = 0 quad (i in F'), quad quad H''(vb(V)_i) = 0 quad (i in F'') . $ <p2-eq-bend>
  The realization $P$ with $H' = H'' = H_F$ is a solution. We claim that the differentials of the equations are linearly independent there, even after the equation $H'(vb(V)_q) = 0$ is added for one $q in F'' without Sigma$. A linear dependence consists of numbers $omega_(i j)$, $omega'_i$, $omega''_i$, where we put $omega'_i = 0$ for $i in.not F' union {q}$ and $omega''_i = 0$ for $i in.not F''$.
  The coefficients of the differentials of $vb(V)_i$ and of the forms give
  $ sum_j omega_(i j) H_j + (omega'_i + omega''_i) H_F = 0 , quad sum_i omega_(i j) vb(V)_i = 0 , quad sum_i omega'_i vb(V)_i = 0 , quad sum_i omega''_i vb(V)_i = 0 . $
  So the numbers $omega_(i j)$ for $F_j != F$ and $omega_(i F) = omega'_i + omega''_i$ satisfy @p1-eq-hom-pre for $P$. By @p1-prop-elem-cone they are zero. Therefore $omega'' = - omega'$, and $omega'$ is supported on $(F' union {q}) inter F'' = Sigma union {q}$. These four points are affinely independent,
  since $vb(q) in.not aff Sigma$. So $sum_i omega'_i vb(V)_i = 0$ gives $omega' = 0$.

  So near $P$ the solutions of @p2-eq-bend form a manifold, and on it the function $h = H'(vb(V)_q)$ vanishes at $P$ and has a non-zero differential there. Hence there are solutions of @p2-eq-bend arbitrarily near to $P$ with $h > 0$. We take such a solution, so near to $P$ that the finitely many conditions below hold. The vectors $vb(V)_i$ have positive last coordinates, and after scaling them these are $1$; let $vb(v)_i$ be the new points and
  $Ph$ their convex hull.

  _Signs._ The inequalities $H_j (vb(V)_i) > 0$ for $i in.not F_j$, and $H'(vb(V)_i) > 0$, $H''(vb(V)_i) > 0$ for $i in.not F$, hold at $P$ and persist. The forms that vanish at the three points $vb(V)_i$, $i in Sigma$, form a $2$-dimensional space, which depends continuously on the solution. At $P$ it contains $H_F$ and a form $chi$ with $chi > 0$ on $F' without Sigma$ and $chi < 0$ on $F'' without Sigma$. We continue $chi$ to a form in this
  space at the new solution, with the same signs. Near $P$ the forms $H'$ and $chi$ are a basis of the space, and $H'' = a H' + b chi$ with $a$ near $1$ and $b$ near $0$. From $0 = H''(vb(V)_q) = a h + b chi(vb(V)_q)$, $a, h > 0$ and $chi(vb(V)_q) < 0$ we obtain $b > 0$. So $H'' = b chi > 0$ on $F' without Sigma$. On $F'' without Sigma$ we have $H'' = 0$, so $H' = -(b\/a) chi > 0$. Hence
  all forms $H_j$, $H'$, $H''$ are non-negative at all points $vb(V)_i$, and they vanish exactly at the incidences in @p2-eq-bend.

  _The prescribed sets are facets._ The points $vb(v)_i$ are the vertices of $Ph$, since this holds for $P$ and is an open condition. The points of each $F_j$ span a hyperplane at $P$, and so do those of $F'$ and of $F''$. The new points of each of these sets lie in a hyperplane, by @p2-eq-bend, and still span it, if they are near enough. By the signs these hyperplanes support $Ph$, and the
  prescribed sets are the vertex sets of facets of $Ph$.

  _There are no other facets._ Choose a linear order of $V$ in which the elements of $Sigma$ come first, and let $Tr$ be the triangulation of $partial P$ obtained by pulling the vertices in this order: a $2$-face is triangulated by the diagonals at its first vertex, and a facet by the tetrahedra
  that are spanned by its first vertex and the triangles in its $2$-faces that do not contain it. _The vertices of each tetrahedron of $Tr$ lie in one of the prescribed sets._ This has to be shown only for a tetrahedron $s$ of $Tr$ in $F$, and there it says that $s$ contains no crossing pair. Let $s = {v_0} union t$, where $v_0 in Sigma$ is the first vertex of $F$
  and $t$ is a triangle of $Tr$ in a $2$-face $R$ of $F$ with $v_0 in.not R$. Suppose that $s$ contains a crossing pair $p, q$. As $v_0 in Sigma$, we have $p, q in t subset R$. So $R$ contains elements of $Sigma$ by @p2-lem-facet-section (2), and its first vertex is in $Sigma$. The triangle $t$ consists of this vertex and an edge of $R$; so $p q$ is this edge, against
  @p2-lem-facet-section (1).

  Let $g : partial P -> bb(R)^4$ be the map that is affine on each simplex of $Tr$ and maps each vertex of $P$ to the corresponding vertex of $Ph$. Its image lies in the union $X subset partial Ph$ of the prescribed facets. Let $vb(o)$ be an interior point of $P$. If $Ph$ is near enough to $P$, then $vb(o)$ is in the interior of $Ph$, and the segments between $vb(x)$ and $g(vb(x))$, $vb(x) in partial P$, do not contain
  $vb(o)$. So $g$ is homotopic to the inclusion of $partial P$ in $bb(R)^4 without {vb(o)}$. Suppose that $X != partial Ph$ and let $vb(z) in partial Ph without X$. The sphere $partial Ph$ without the point $vb(z)$ is contractible; so $g$, and therefore the inclusion, is homotopic to a constant map in $bb(R)^4 without {vb(o)}$. But the inclusion is a homotopy equivalence of a $3$-sphere and
  $bb(R)^4 without {vb(o)}$, a contradiction. So $X = partial Ph$, and there are no other facets.
]

#proposition(name: [a bending is elementary and has no new sections])[
  Every bending $Ph$ of $P$ is elementary, and every section of $Ph$ is a section of $P$.
] <p2-prop-bending-elementary>

#proof[
  Everything follows from the list of the facets in @p2-prop-bending. Recall that two different vertices are related if and only if they lie in at least two common facets.

  (a) _Pairs that are related in $Ph$ are related in $P$, and crossing pairs are not related in $Ph$._ Two elements of $Sigma$ are related in $P$ by @p2-def-tri-section. If a pair of vertices is neither crossing nor contained in $Sigma$, it lies in $F$ if and only if it lies in one of $F'$, $F''$, and never in both; so the number of the facets that contain it is the same in $P$ and in $Ph$. A crossing pair is not adjacent in $P$ (@p2-lem-facet-section (1)), so it lies in at most two
  common facets of $P$. One of these is $F$, and neither $F'$ nor $F''$ contains the pair. So it lies in at most one common facet of $Ph$.

  (b) _$g_2(Ph) = 0$._ We have $f_0(Ph) = f_0(P)$, $f_3(Ph) = f_3(P) + 1$, and $f_(0 3)(Ph) - f_(0 3)(P) = abs(F') + abs(F'') - abs(F) = abs(Sigma) = 3$. By @p1-eq-elem-g2four $g_2(Ph) = g_2(P) + 3 - 3 = 0$.

  (c) _Sections._ Let $S$ be a section of $Ph$. Its elements are pairwise related in $Ph$ by @p2-lem-related, so in $P$ by (a). Suppose that $S$ lies in a facet of $P$. This facet is $F$, because the other facets of $P$ are facets of $Ph$. Since $F'$ and $F''$ are facets of $Ph$, the set $S$ is contained in neither of them; so it contains a crossing pair. By (a) this pair is not related in $Ph$, a contradiction. So $S$ lies in no facet of
  $P$, and it is a section of $P$ by @p2-thm-char.
]

#corollary[
  For every elementary $4$-polytope $P$ there is a sequence $P = P_0, P_1, ..., P_k$ of elementary polytopes with the same number of vertices, in which $P_(i+1)$ is a bending of $P_i$, such that no facet of $P_k$ has a triangular section. If $P$ has no section, then no $P_i$ has a section.
] <p2-cor-bendings>

#proof[
  As long as a facet has a triangular section, bend it. Every bending increases the number of facets by one and does not change the number of vertices. There are only finitely many types with $f_0(P)$ vertices, so the process ends. The last statement follows from @p2-prop-bending-elementary.
]

#lemma(name: [going back])[
  Let $P$ be an elementary $4$-polytope without section, and $Ph$ a bending of $P$.
  + If $Ph$ is a pyramid, then $P$ is a pyramid.
  + $Ph$ is not combinatorially equivalent to $hyp$.
] <p2-lem-bend-back>

#proof[
  Let the facet $F$ be bent along $Sigma$ into $F'$ and $F''$. (1) Let $Ph$ be a pyramid with apex $a$ over the facet $C$. If $C = F'$, then $F'' without Sigma = {a}$, and $F = F' union F''$ contains all vertices of $P$, which is impossible. For the same reason $C != F''$. So $C$ is a facet of $P$ that contains all vertices except $a$.

  (2) Every vertex of $hyp$ lies in five facets. Let $Ph$ be $hyp$ and $p in Sigma$. Two of the five facets of $Ph$ at $p$ are $F'$ and $F''$, and in $P$ they are replaced by $F$. So $p$ lies in four facets of $P$ and is simple. The polytope $P$ is not a simplex, since its facet $F$ is not a tetrahedron. So $P$ has a section (@p2-cor-vertex-figure (3)), a contradiction.
]

== Three related vertices <p2-sec-three-related>

We use the hypothesis $g_2 = 0$ in the following form, which we call _independence_: the
rows of the bars of a framework $Fw$ of Kalai are linearly independent (@p1-thm-rigid). So for sets $B$, $B'$ of bars
and a bar $b$
$ rho(b) in spn B ==> b in B , quad quad spn B inter spn B' = spn (B inter B') . $ <p2-eq-independence>
Recall from @p2-sec-sections that $W^2_u$ consists of $u$ and the vertices related to $u$, and that $Fw_u$ is the set of the bars of $Fw$ in the facets through $u$.

#lemma[
  Let $P$ be an elementary $4$-polytope none of whose facets has a triangular section.
  + Three pairwise related vertices lie in a common $2$-face.
  + Let $sigma$ be a $2$-face and $u in.not sigma$ a vertex. Then the vertices of $sigma$ related to $u$ are pairwise adjacent. So if $sigma$ is not a triangle, there are at most two of them, and if there are two, they span an edge of $sigma$.
] <p2-lem-three-related>

#proof[
  (1) The three vertices lie in a facet $F$ (@p2-cor-triangles). The smallest face that contains two of them is contained in $F$ and is an edge or a $2$-face; so every two of them lie in a common $2$-face of $F$. If no $2$-face of $F$ contained all three, they would be a triangular section of $F$.

  (2) Let $p, q in sigma$ be related to $u$ and not adjacent. By (1) there is a $2$-face that contains $u$, $p$, $q$. It contains $cl_P (p, q) = sigma$. So it is $sigma$, and $u in sigma$, a contradiction.
]

#lemma[
  Let $P$ be an elementary $4$-polytope without section, none of whose facets has a triangular section. Let $Z$ be a facet and $u in.not Z$ a vertex. If $u$ is related to all vertices of $Z$, then $P$ is the pyramid with apex $u$ over $Z$.
] <p2-lem-pyramid>

#proof[
  By @p2-lem-three-related (2) all $2$-faces of $Z$ are triangles. For a triangle $a b c$ of $Z$ the vertices $u$, $a$, $b$, $c$ are pairwise related. Since $P$ has no section, they lie in a facet (@p2-thm-char). So the boundary of $conv(Z union {u})$, which consists of $Z$ and the tetrahedra $u a b c$, lies in $partial P$. Hence $P = conv(Z union {u})$.
]

#lemma(name: [a vertex and a facet])[
  Let $P$ be an elementary $4$-polytope none of whose facets has a triangular section, $Z$ a facet and $u in.not Z$ a vertex. If $u$ is not related to all vertices of $Z$, then the vertices of $Z$ that are related to $u$ are pairwise related.
] <p2-lem-vertex-facet>

#proof[
  Let $A = W^2_u inter Z$, $a = abs(A)$, and suppose that $x_0, y_0 in A$ are not related. We show $A = Z$. Fix a framework $Fw$ of Kalai.

  (a) _For all $x, y in A$ the row $rho(x y)$ is in the span of the bars with both ends in $A$._ By @p2-prop-cores for $U = {u}$ it is in $spn Fw_u$, and by Step 1 of the proof of @p2-prop-cores it is in $spn Fw_Z$. By independence $rho(x y) = sum_b omega_b rho(b)$ with $b in Fw_u inter Fw_Z$. Suppose that some $b$ with $omega_b != 0$ has an end $z in.not A$. Then
  $z$ is not related to $u$, so there is only one facet $Z'$ that contains $u$ and $z$, and all bars with $omega != 0$ at $z$ lie in the face $sigma = Z inter Z'$. As $z != x, y$, we have
  $sum_q omega_(z q) (vb(z) - vb(q)) = vb(0)$. No three vertices of $P$ are collinear, so there are
  at least three bars with $omega != 0$ at $z$. So $sigma$ is a $2$-face with at least four vertices, and $u in.not sigma$. By @p2-lem-three-related (2) the set $sigma inter A$ is empty, a vertex, or the two ends of an edge of $sigma$.

  What was said about $z$ holds for every vertex in $sigma without A$: such a vertex lies in $Z'$, so $Z'$ is the only facet that contains it and $u$, and all bars with $omega != 0$ at it belong to the triangulation of $sigma$; if there are at most two of them, there are none. We remove the vertices in $sigma without A$ from the triangulated polygon $sigma$ one after the other, each time one that has at most two remaining neighbours;
  by induction all its $omega$ vanish. This is possible: a triangulated polygon with at least four vertices has two vertices of degree $2$ that are not neighbours, and one of them is not in $A$; the set $sigma inter A$ remains empty, a vertex or an edge of the smaller polygon; a triangle has a vertex outside $A$; and then a segment remains. So there is no bar with $omega != 0$ at $z$, a contradiction.

  (b) Let $B$ be the set of the bars with both ends in $A$. By (a) and independence $abs(B)$ is the rank of the rows of all pairs in $A$. Since $rho(x_0 y_0) != 0$ and $x_0 y_0$ is not a bar, $B$ contains other bars and $a >= 3$.

  _If $A$ is not coplanar,_ the rank is $3 a - 6$, and $a >= 4$. So the graph $(A, B)$, drawn on the sphere $partial Z$, is a triangulation of the sphere. Let $x y z$ be the boundary cycle of one of its faces. The vertices $x$, $y$, $z$ are pairwise related. By @p2-lem-three-related (1) they lie in a common $2$-face, and it is a $2$-face $R$ of $Z$: the facet $Z$ contains $x$, $y$, $z$, so it contains the smallest face with these three vertices. The three bars belong
  to the triangulation of $R$ and bound a triangle of it. The other side of the cycle $x y z$ contains the $a - 3 >= 1$ other vertices of $A$. So the face of $(A, B)$ is this triangle, and no vertex of $Z$ lies in its interior. This holds for all faces of $(A, B)$. Hence $A = Z$.

  _If $A$ lies in a plane $E$,_ the rank is $2 a - 3$. If $E$ supports $Z$, then $A$ lies in a $2$-face and its elements are pairwise related, a contradiction. Otherwise the bars of $B$ lie on the boundary of the convex polygon $E inter Z$, with no vertex in their relative interiors. So there are at most $a$ of them, and $2 a - 3 <= a$ gives $a = 3$ and $abs(B) = 3$. Then all pairs in $A$ are bars, a contradiction.
]

== Every edge lies in three facets <p2-sec-three-facets>

Let $Fw$ be a framework of Kalai of a $4$-polytope $P$. For a vertex $u$ let $V_u$ be the union of the facets through $u$. A vertex of $V_u$ is _remote_ from $u$ if it is not in $W^2_u$; it lies in exactly one facet through $u$, whereas every other vertex $!= u$ of $V_u$ lies in at least two. Let $delta(u)$ be the number of the vertices remote from $u$.

#lemma(name: [the bars in the star of a vertex])[
  $abs(Fw_u) = 4 abs(V_u) - 10 - delta(u)$ for every vertex $u$ of a $4$-polytope.
] <p2-lem-star-bars>

#proof[
  Let $u$ lie in $D$ facets $G$, in $e$ $2$-faces $R$ and in $a$ edges, and let $S_3 = sum_G f_0(G)$ and $S_2 = sum_R f_0(R)$ be the sums over these facets and $2$-faces. Since the vertex figure of $u$ is a $3$-polytope, $a - e + D = 2$.

  _Vertices._ A vertex $p != u$ of $V_u$ is remote from $u$ and lies in one of the facets $G$ and in none of the $2$-faces $R$; or it is related and not adjacent to $u$ and lies in two of the $G$ and one of the $R$; or it is adjacent to $u$ and lies in as many of the $G$ as of the $R$. So $abs(V_u) - 1 = (S_3 - D) - (S_2 - e) + a$. The number of the vertices that are related and not adjacent to $u$ is $S_2 - 3 e$, so
  $abs(V_u) - 1 - delta(u) = a + S_2 - 3 e$.

  _Bars._ A bar in $Fw_u$ is an edge at $u$ and lies in as many of the $G$ as of the $R$; or it does not contain $u$ or is a diagonal at $u$, lies in one of the $R$, and then in two of the $G$; or it lies in none of the $R$ and in one of the $G$. A facet with $n$ vertices contains $3 n - 6$ bars and a $2$-face with $n$ vertices $2 n - 3$. So
  $abs(Fw_u) = (3 S_3 - 6 D) - (2 S_2 - 3 e) + a$.

  From the first two formulas
  $ 4 abs(V_u) - 10 - delta(u) = 3 abs(V_u) - 9 + a + S_2 - 3 e = 3 S_3 - 2 S_2 - 3 D + 4 a - 6 , $
  and this minus $abs(Fw_u)$ is $3 (D - e + a) - 6 = 0$.
]

Now let $u v$ be an edge, $F_1, ..., F_r$ the facets that contain it, $V_(u v)$ their union and $Ed_(u v)$ the set of the bars that lie in one of them. We put
$ Y = (V_u inter V_v) without V_(u v) , $
and let $Y_circle.small$ be the set of the elements of $Y$ that are related neither to $u$ nor to $v$. The bars in $(Fw_u inter Fw_v) without Ed_(u v)$ are called _extra_ bars. See @p2-fig-twostars.

#fig-twostars() <p2-fig-twostars>

#proposition(name: [the count for two stars])[
  Let $P$ be an elementary $4$-polytope none of whose facets has a triangular section, and let $u v$ be an edge that lies in $r$ facets. Then there are at least
  $ r - 3 + 2 abs(Y_circle.small) + 3 abs(Y without Y_circle.small) $
  extra bars.
] <p2-prop-star-count>

#proof[
  Let $delta(u, v)$ be the number of the vertices $p != u, v$ that lie in exactly one of the facets that contain $u$ or $v$. Such a vertex is related neither to $u$ nor to $v$. All bars of $Fw_u union Fw_v$ at $p$ lie in the one facet $Z in.rev p$. So the velocity field that is a normal vector of $aff Z$ at $p$ and zero elsewhere is orthogonal to the rows of $Fw_u union Fw_v$. These
  $delta(u, v)$ fields and the $10$-dimensional space of the trivial fields on $V_u union V_v$ are independent, because a trivial field that vanishes at $u$ and its neighbours, which span $bb(R)^4$, is zero. The rows of $Fw_u union Fw_v$ are independent; so $abs(Fw_u union Fw_v) <= 4 abs(V_u union V_v) - 10 - delta(u, v)$. With @p2-lem-star-bars
  $ abs(Fw_u inter Fw_v) = abs(Fw_u) + abs(Fw_v) - abs(Fw_u union Fw_v) >= 4 abs(V_u inter V_v) - 10 - sum_p c(p) , $ <p2-eq-star-sum>
  where the sum is over the vertices $p$ of $V_u union V_v$, and $c(p)$ is the number of the ends $u$, $v$ from which $p$ is remote, minus $1$ if $p$ is counted by $delta(u, v)$. _If $p != u, v$ is related to $u$ and to $v$, then $p$ lies in two of the $F_i$:_ by @p2-lem-three-related (1) there is a $2$-face that contains $u$, $v$, $p$. We claim:
  - $c(p) = 0$ if $p$ lies in only one of $V_u$ and $V_v$. For $p in V_u without V_v$ remote from $u$ lies in only one facet that contains $u$ or $v$.
  - $c(p) = 0$ if $p in {u, v}$, or if $p$ lies in two of the $F_i$. In the second case $p$ is related to $u$ and to $v$.
  - $c(p) <= 1$ if $p != u, v$ lies in exactly one $F_i$. By the remark above $p$ is not related to both. If it is related to one of them, $c(p) = 1$. If it is related to neither, $F_i$ is the only facet that contains $p$ and $u$ or $v$, and $c(p) = 1 + 1 - 1$.
  - $c(p) = 2$ for $p in Y_circle.small$: the facet that contains $u$ and $p$ and the one that contains $v$ and $p$ are different, since $p in.not V_(u v)$.
  - $c(p) = 1$ for $p in Y without Y_circle.small$, since $p$ is not related to both $u$ and $v$, and lies in more than one of the facets that contain $u$ or $v$.

  Let $R_1, ..., R_r$ be the $2$-faces that contain $u v$, $N = sum_i f_0(F_i)$ and $w = sum_k f_0(R_k)$. A vertex $!= u, v$ that lies in two of the $F_i$ lies in exactly one $R_k$ and in exactly two of the $F_i$, and there are $w - 2 r$ such vertices. So $(N - 2 r) - 2 (w - 2 r) = N - 2 w + 2 r$ vertices $!= u, v$ lie in exactly one $F_i$, and $abs(V_(u v)) = N - w + 2$. In the same way a bar $!= u v$ in two of the $F_i$ lies in exactly one $R_k$ and in two of the $F_i$; so
  $ abs(Ed_(u v)) = sum_i (3 f_0(F_i) - 6) - sum_k (2 f_0(R_k) - 3) + 1 = 3 N - 2 w - 3 r + 1 . $
  By @p2-eq-star-sum and the claim, with $abs(V_u inter V_v) = abs(V_(u v)) + abs(Y)$,
  $ abs(Fw_u inter Fw_v) &>= 4 (N - w + 2) - 10 - (N - 2 w + 2 r) + 2 abs(Y_circle.small) + 3 abs(Y without Y_circle.small) \
    &= 3 N - 2 w - 2 r - 2 + 2 abs(Y_circle.small) + 3 abs(Y without Y_circle.small) . $
  The difference of the two numbers is as stated, since $Ed_(u v) subset Fw_u inter Fw_v$.
]

#lemma(name: [extra bars])[
  Let $P$ be an elementary $4$-polytope none of whose facets has a triangular section, and let $u v$ be an edge with $Y = Y_circle.small$.
  + If $x y$ is an extra bar and $x, y in.not Y$, then ${u, v, x, y}$ is a section of $P$.
  + There are at most $2 abs(Y)$ extra bars with an end in $Y$.
] <p2-lem-extra-bars>

#proof[
  Let $x y$ be an extra bar. It lies in a facet $Z' in.rev u$ and in a facet $Z'' in.rev v$, and no facet contains $u$, $v$, $x$, $y$. So $v in.not Z'$ and $u in.not Z''$, and since $x, y in Z' inter Z''$, the vertices $u, v, x, y$ are different. _If $x in.not Y$, then $x$ is related to $u$ and to $v$:_ $x$ lies in some $F_i$, the two facets $F_i != Z'$ contain $u$ and $x$, and the two facets $F_i != Z''$ contain $v$ and $x$.

  (1) So the four vertices are pairwise related, and they lie in no facet. Use @p2-thm-char.

  (2) Every $y in Y$ is remote from $u$ and from $v$. So there is only one facet $Z'(y)$ that contains $u$ and $y$ and only one facet $Z''(y)$ that contains $v$ and $y$. Let $C$ be the set of the elements of $Y$ with given facets $Z' = Z'(y)$ and $Z'' = Z''(y)$, and suppose that $C$ is not empty. All extra bars with an end in $C$ lie in the face $sigma = Z' inter Z''$, which contains neither $u$ nor $v$. The elements of $S = sigma without C$
  are not in $Y$, since they would be in $C$; as before they are related to $u$. If $sigma$ is a $2$-face, the elements of $S$ are therefore pairwise adjacent by @p2-lem-three-related (2), and as $C != emptyset$, there are at most two of them. The $2$-face $sigma$ contains $2 abs(sigma) - 3$ bars, and if $abs(S) = 2$, one of them joins the elements of $S$. So the number of the bars in $sigma$ with an end in $C$ is
  $2 abs(C)$, $2 abs(C) - 1$ or $2 abs(C) - 3$ for $abs(S) = 2, 1, 0$. If $sigma$ is an edge or a vertex, the number is at most $1$. The sum over the sets $C$ is at most $2 abs(Y)$.
]

#proposition(name: [every edge lies in three facets])[
  Let $P$ be an elementary $4$-polytope without section that is not a pyramid, and suppose that no facet of $P$ has a triangular section. Then every edge of $P$ lies in exactly three facets, and $f_3(P) <= f_0(P)$.
] <p2-prop-three-facets>

#proof[
  Let $u v$ be an edge. _We have $Y = Y_circle.small$._ Let $y in Y$ be related to $u$; then it is not related to $v$, since otherwise it would lie in some $F_i$. There is a facet $Z$ that contains $v$ and $y$, and $u in.not Z$, because $y in.not V_(u v)$. By @p2-lem-pyramid $u$ is not related to all vertices of $Z$. So $v$ and $y$ are related by @p2-lem-vertex-facet, a contradiction. The case that $y$ is related to $v$ is the same.

  So by @p2-lem-extra-bars there are at most $2 abs(Y)$ extra bars, as $P$ has no section. By @p2-prop-star-count $r - 3 + 2 abs(Y) <= 2 abs(Y)$, so $r <= 3$. Every edge of a $4$-polytope lies in at least three facets.

  Now we count the pairs of an edge and a facet that contains it. By Euler's formula for the facets
  $ 3 f_1 = sum_F f_1(F) = sum_F (f_0(F) + f_2(F) - 2) = f_(0 3) + 2 f_2 - 2 f_3 . $
  With $f_(0 3) = 3 f_0 + 3 f_3 - 10$ and $f_2 = f_1 + f_3 - f_0$ this gives $f_1 = f_0 + 3 f_3 - 10$. All edges are bars, so $f_1 <= 4 f_0 - 10$, and $f_3 <= f_0$.
]

#lemma[
  Let $P$ be as in @p2-prop-three-facets. Then no two tetrahedral facets of $P$ have a $2$-face in common.
] <p2-lem-two-tetrahedra>

#proof[
  Let $a b c d$ and $a b c e$ be facets. There is exactly one more facet $F_(a b)$ that contains the edge $a b$. The three facets at $a b$ share pairwise a $2$-face; so $F_(a b)$ contains the triangles $a b d$ and $a b e$. In the same way there are facets $F_(a c)$ and $F_(b c)$ that contain $d$ and $e$. These three facets are different, since a facet that is two of them contains $a$, $b$, $c$, $d$. So $d$ and $e$ lie in three common
  facets and are adjacent. The vertices $a$, $b$, $d$, $e$ of $F_(a b)$ are pairwise related. As $F_(a b)$ has no triangular section, every three of them lie in a $2$-face of $F_(a b)$ (@p2-lem-three-related (1)). They are not coplanar, because the $2$-face $a b d$ does not contain $e$. So the four triangles of the tetrahedron $a b d e$ lie in $partial F_(a b)$, and $F_(a b)$ is this tetrahedron. In the same way
  $a c d e$ and $b c d e$ are facets. The five tetrahedra form the boundary of a simplex, so $P$ is a simplex and hence a pyramid, a contradiction.
]

#remark[
  The count takes the place of an argument of Kalai for simplicial polytopes. In his direct proof the union of the stars of the
  vertices of a path is rigid, so by independence it contains every edge between two of its vertices, and the graph is chordal [Kal87, Lemma 9.2]. We compare the two stars at an
  edge by counting. In the simplicial case a vertex of a facet through $u$ is adjacent to $u$. So $Y$ is empty, and the extra bars are edges between two of the $r$ common neighbours of $u$ and $v$ in the facets $F_i$;
  by @p2-prop-star-count there are at least $r - 3$ of
  them, and each gives a section by @p2-lem-extra-bars (1).
] <p2-rem-kalai-step>

#computation(name: [`code/part-2/check_gluings.py bend`])[
  $500$ random gluings with at most $20$ vertices, or their polars, were bent until no facet had a triangular section; this took $6863$ bendings.
  + After every bending $g_2 = 0$, and every section is a section of the polytope before the bending (@p2-prop-bending-elementary).
  + For the $500$ polytopes at the end @p2-lem-star-bars holds at all $7100$ vertices. The inequality of @p2-prop-star-count holds at all $23400$ edges, always with equality (only the inequality is proved and used); $Y != emptyset$ for $5006$ edges. For the edges with $Y = Y_circle.small$ @p2-lem-extra-bars holds, and it gives $14439$ times a section.
  + All $2$-faces of the polytopes at the end are triangles, in agreement with @p2-cor-bent. So the parts of the proofs of @p2-lem-vertex-facet and @p2-lem-extra-bars that concern $2$-faces with more than three vertices are not tested.
] <p2-comp-bending>
