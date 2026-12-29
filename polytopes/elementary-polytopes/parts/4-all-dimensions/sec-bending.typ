#import "notation.typ": *
#import "fig-bending.typ": fig-bending

= Bending a facet <p4-sec-bending>

In this section $P subset bb(R)^d$ is an elementary $d$-polytope, $d >= 4$, with the vertex set $V$ and the facets $F_j$; $F$ is one of the facets, and $Sigma$ is a section of the $(d-1)$-polytope $F$, so $abs(Sigma) = d - 1$. Let $F'$ and $F''$ be the vertex sets of the two pieces of $F$ at
$Sigma$. So $F' union F'' = vert F$ and $F' inter F'' = Sigma$. A pair $p, q$ with $p in F' without Sigma$ and $q in F'' without Sigma$ is called a _crossing_ pair. We move the vertices of $P$ a little such that $F'$ and $F''$ become two facets; see @p4-fig-bending.

#fig-bending() <p4-fig-bending>

#proposition[
  In every neighbourhood of $P$ there is a $d$-polytope $Ph$, with vertices labelled by $V$, whose facets have the following vertex sets: the facets $F_j != F$ of $P$, and $F'$ and $F''$.
] <p4-prop-bending>

We call $Ph$ a _bending of $P$ along $Sigma$_. That $Ph$ is near $P$ means that corresponding vertices are near.

#proof[
  _A smooth point._ We use the notation of @p4-sec-incidence. Consider vectors $vb(V)_i in bb(R)^(d + 1)$, $i in V$, and linear forms $H_j$ for the facets $F_j != F$ and $H'$, $H''$ on $bb(R)^(d + 1)$ as unknowns, with the equations
  $ H_j (vb(V)_i) = 0 quad (i in F_j != F), quad quad H'(vb(V)_i) = 0 quad (i in F'), quad quad H''(vb(V)_i) = 0 quad (i in F'') . $ <p4-eq-bend>
  The realization $P$ with $H' = H'' = H_F$ is a solution. We claim that the differentials of the equations are linearly independent there, even after the equation $H'(vb(V)_q) = 0$ is added for one $q in F'' without Sigma$. A linear dependence consists of numbers $omega_(i j)$, $omega'_i$, $omega''_i$, where we put $omega'_i = 0$ for $i in.not F' union {q}$ and $omega''_i = 0$ for $i in.not F''$.
  The coefficients of the differentials of $vb(V)_i$ and of the forms give
  $ sum_j omega_(i j) H_j + (omega'_i + omega''_i) H_F = 0 , quad sum_i omega_(i j) vb(V)_i = 0 , quad sum_i omega'_i vb(V)_i = 0 , quad sum_i omega''_i vb(V)_i = 0 . $
  So the numbers $omega_(i j)$ for $F_j != F$ and $omega_(i F) = omega'_i + omega''_i$ satisfy @p4-eq-stress for $P$. By @p4-thm-incidence they are zero. Therefore $omega'' = - omega'$, and $omega'$ is supported on $(F' union {q}) inter F'' = Sigma union {q}$. This set is affinely independent, since $Sigma$ is affinely independent and the vertex $q$ is not in $aff Sigma$ (@p4-lem-section (1)). So $sum_i omega'_i vb(V)_i = 0$ gives $omega' = 0$.

  So near $P$ the solutions of @p4-eq-bend form a manifold, and on it the function $phi = H'(vb(V)_q)$ vanishes at $P$ and has a non-zero differential there. Hence there are solutions of @p4-eq-bend arbitrarily near to $P$ with $phi > 0$. We take such a solution, so near to $P$ that the finitely many conditions below hold. The vectors $vb(V)_i$ have positive last coordinates, and after scaling them these are $1$; let $vb(v)_i$ be the new points and
  $Ph$ their convex hull.

  _Signs._ The inequalities $H_j (vb(V)_i) > 0$ for $i in.not F_j$, and $H'(vb(V)_i) > 0$, $H''(vb(V)_i) > 0$ for $i in.not F$, hold at $P$ and persist. The forms that vanish on the points of $Sigma$ form a $2$-dimensional space, which depends continuously on the solution. At $P$ it contains $H_F$ and a form $chi$ with $chi > 0$ on $F' without Sigma$ and $chi < 0$ on $F'' without Sigma$. We continue $chi$ to a form in this
  space at the new solution, with the same signs. Near $P$ the forms $H'$ and $chi$ are a basis of the space, and $H'' = a H' + b chi$ with $a$ near $1$ and $b$ near $0$. From $0 = H''(vb(V)_q) = a phi + b chi(vb(V)_q)$, $a, phi > 0$ and $chi(vb(V)_q) < 0$ we obtain $b > 0$. So $H'' = b chi > 0$ on $F' without Sigma$. On $F'' without Sigma$ we have $H'' = 0$, so $H' = -(b\/a) chi > 0$. Hence
  all forms $H_j$, $H'$, $H''$ are non-negative at all points $vb(V)_i$, and they vanish exactly at the incidences in @p4-eq-bend.

  _The prescribed sets are facets._ The points $vb(v)_i$ are the vertices of $Ph$, since this holds for $P$ and is an open condition. The points of each $F_j$ span a hyperplane at $P$, and so do those of $F'$ and of $F''$, since the pieces of $F$ are $(d-1)$-dimensional. The new points of each of these sets lie in a hyperplane, by @p4-eq-bend, and still span it, if they are near enough. By the signs these hyperplanes support $Ph$, and the
  prescribed sets are the vertex sets of facets of $Ph$.

  _There are no other facets._ Choose a linear order of $V$ in which the elements of $Sigma$ come first, and let $Tr$ be the triangulation of $partial P$ obtained by _pulling_ the vertices in this order: every face $Theta$ of $P$ is triangulated by the simplices $conv({v} union sigma)$, where $v$ is the first vertex of $Theta$ and $sigma$ is a simplex in the triangulation of a face of $Theta$ that does not contain $v$.
  _The vertices of each simplex of $Tr$ lie in one of the prescribed sets._ Every simplex lies in a facet, so this has to be shown only for the simplices $s$ of $Tr$ that lie in $F$, and there it says that $s$ contains no crossing pair. Let $s$ be a simplex of $Tr$ in $F$. Put $s_0 = s$ and $Theta_0 = cl(s_0)$. Since $s_0$ lies in no proper face of $Theta_0$, the first vertex $v_0$ of $Theta_0$ is a vertex of $s_0$. Let $s_1$ be
  the simplex spanned by the other vertices of $s_0$, $Theta_1 = cl(s_1)$, and so on. So the vertices of $s$ are $v_0, v_1, ...$, and $v_i$ is the first vertex of $Theta_i$. Suppose that $s$ contains a crossing pair $p, q$, and let $v_i$ be the first of these vertices that is not in $Sigma$. Then $p$ and $q$ are in $Theta_i$. So $Theta_i$ meets $aff Sigma$, and by @p4-lem-section (1), (2) for the polytope $F$ the intersection is a non-empty face of $conv Sigma$. So
  $Theta_i$ contains an element of $Sigma$, and its first vertex is in $Sigma$, a contradiction.

  Let $g : partial P -> bb(R)^d$ be the map that is affine on each simplex of $Tr$ and maps each vertex of $P$ to the corresponding vertex of $Ph$. Its image lies in the union $X subset partial Ph$ of the prescribed facets. Let $vb(o)$ be an interior point of $P$. If $Ph$ is near enough to $P$, then $vb(o)$ is in the interior of $Ph$, and the segments between $vb(x)$ and $g(vb(x))$, $vb(x) in partial P$, do not contain
  $vb(o)$. So $g$ is homotopic to the inclusion of $partial P$ in $bb(R)^d without {vb(o)}$. Suppose that $X != partial Ph$ and let $vb(z) in partial Ph without X$. The sphere $partial Ph$ without the point $vb(z)$ is contractible; so $g$, and therefore the inclusion, is homotopic to a constant map in $bb(R)^d without {vb(o)}$. But the inclusion is a homotopy equivalence of a $(d-1)$-sphere and
  $bb(R)^d without {vb(o)}$, a contradiction. So $X = partial Ph$, and there are no other facets.
]

#proposition[
  If $Ph$ is near enough to $P$, then $Ph$ is elementary, and every section of $Ph$ is a section of $P$.
] <p4-prop-bending-elementary>

#proof[
  Write $clh(X)$ for the smallest face of $Ph$ that contains $X$. If a set of vertices spans an affine space of dimension $k$ in $P$, then in $Ph$ it spans one of dimension at least $k$, if $Ph$ is near enough. We use this for all sets of vertices.

  (a) _Pairs that are related in $Ph$ are related in $P$, and crossing pairs are not related in $Ph$._ Let $p, q in V$ and $Theta = cl(p, q)$.

  - Let $Theta subset.not F$. Then $F$ does not contain both $p$ and $q$, and the facets that contain $p$ and $q$ are the same in $P$ and in $Ph$. So $clh(p, q) = Theta$ as sets of vertices, and $dim Theta$ in $P$ is at most $dim clh(p, q)$.
  - Let $Theta subset F$ and $p, q in F'$, not both in $Sigma$; the case of $F''$ is the same. The facets of $Ph$ that contain $p$ and $q$ are the facets $F_j != F$ that contain $Theta$, and $F'$. So $clh(p, q) = Theta inter F'$. Suppose that $dim Theta >= 3$. If $Theta$ has vertices on both sides of $aff Sigma$ in $F$, then by @p4-prop-cut (1), applied to $F$, the vertices in $Theta inter F'$ span a space of dimension $dim Theta$; otherwise $Theta subset F'$. So $dim clh(p, q) >= 3$.
  - Let $p, q in Sigma$. Then $p$ and $q$ are related in $F$ by @p4-lem-section (4), so in $P$.
  - Let $p, q$ be crossing. No edge of $F$ joins the two sides of $aff Sigma$ (@p4-lem-section (4)), so $dim Theta >= 2$. The facets of $Ph$ that contain $p$ and $q$ are the facets $F_j != F$ that contain $Theta$. If $dim Theta >= 3$, then $clh(p, q)$ contains $Theta$ and has dimension at least $3$. Let $Theta$ be a $2$-face. By @p4-lem-section (4), $aff Sigma$ divides it along a diagonal, so it has at least four vertices. By @p4-cor-faces the quotient $P \/ Theta$ is a simplex of
    dimension $d - 3$, and $Theta$ lies in exactly $d - 2$ facets, one of which is $F$. The intersection of the other $d - 3 >= 1$ facets is a $3$-face of $P$. All its vertices are in $clh(p, q)$. So $dim clh(p, q) >= 3$, and $p, q$ are not related in $Ph$.

  This proves (a).

  (b) _$g_2(Ph) = 0$._ Fix a framework of Kalai of $Ph$. For each of its bars $x y$ the pair is related in $P$ by (a), so $cl(x, y)$ is an edge or a $2$-face of $P$. An edge of $P$ is $cl(x, y)$ for one pair only. Let $R$ be a $2$-face of $P$ with $r$ vertices. We show that at most $r - 3$ bars $x y$ of $Ph$ have $cl(x, y) = R$. Such pairs $x$, $y$ are not adjacent in $P$.

  _First case: $R subset.not F$, or $R subset F$ has no vertices on one of the two sides of $aff Sigma$ in $F$._ Let $x y$ be a bar of $Ph$ with $cl(x, y) = R$. If $R subset.not F$, then $clh(x, y) = R$ by (a). If $R subset F' $, then $x$ and $y$ are not both in $Sigma$: otherwise by @p4-lem-section (3), applied to the section $Sigma$ of $F$ and to $sigma = {x, y}$, the face $R = cl(x, y)$ would have vertices on both sides. So $clh(x, y) = R inter F' = R$ by (a). The same holds for $F''$. So if there is such a bar, then
  $R$ is a $2$-face of $Ph$. It is a polygon near the polygon $R$ in $P$, so it has the same edges. Its bars that are not edges are $r - 3$ diagonals.

  _Second case: $R subset F$ has vertices on both sides._ Then $aff Sigma$ divides $R$ along a diagonal $u w$ with $u, w in Sigma$ into polygons with the vertex sets $R inter F'$ and $R inter F''$ and $r'$ and $r''$ vertices, $r' + r'' = r + 2$. By (a) crossing pairs are not bars. The pair $u w$ is at most one bar. Let $x y$ be a bar with $cl(x, y) = R$ and $x, y in F'$, not both in $Sigma$. By (a), $clh(x, y) = R inter F'$. So if there is such a bar, then $R inter F'$ is a $2$-face of $Ph$. It has the same edges as
  the polygon $R inter F'$ in $P$, namely edges of $P$ and $u w$. So there are at most $r' - 3$ such bars, and at most $r'' - 3$ for $F''$. Since $u$, $w$ are the only elements of $Sigma$ in $R$, these are all bars. Together there are at most $1 + (r' - 3) + (r'' - 3) = r - 3$.

  So $bars(Ph) <= f_1(P) + sum_R (f_0(R) - 3) = bars(P)$. Since $Ph$ and $P$ have the same number of vertices, $g_2(Ph) <= g_2(P) = 0$. By @p4-thm-rigid, $g_2(Ph) >= 0$.

  (c) _Sections._ Let $S$ be a section of $Ph$. Its elements are pairwise related in $Ph$ by @p4-lem-section (4), so in $P$ by (a). Suppose that $S$ lies in a facet of $P$. This facet is $F$, because the other facets of $P$ are facets of $Ph$. Since $F'$ and $F''$ are facets of $Ph$, the set $S$ is contained in neither of them; so it contains a crossing pair. By (a) this pair is not related in $Ph$, a contradiction. So $S$ lies in no facet of
  $P$, and it is a section of $P$ by @p4-thm-cliques.
]

#corollary[
  For every elementary $d$-polytope $P$, $d >= 4$, there is a sequence $P = P_0, P_1, ..., P_k$ in which $P_(i+1)$ is a bending of $P_i$ and elementary, such that no facet of $P_k$ has a section. If $P$ has no section, then no $P_i$ has a section.
] <p4-cor-bendings>

#proof[
  As long as a facet has a section, bend it. Every bending increases the number of facets by one and does not change the number of vertices; so the process ends. The last statement follows from @p4-prop-bending-elementary.
]

The next lemma undoes a bending. It is used in the induction in @p4-sec-classification.

#lemma[
  Let $d >= 5$, and suppose that the elementary $(d-1)$-polytopes without section are exactly the elements of $BB_(d-1)$. Let $P$ be an elementary $d$-polytope without section, and let $Ph$ be a bending of $P$. If $Ph in BB_d$, then $P in BB_d$.
] <p4-lem-back-step>

#proof[
  Let $F$, $Sigma$, $F'$, $F''$ be as above. The polytope $Ph$ is not a simplex: $P$ has the same number of vertices and has the facet $F$, which is not a simplex.

  _$Ph = a * C$ is a pyramid over a facet $C$._ If $C = F'$, then $F'' without Sigma = {a}$, and $F$ contains all vertices of $P$, which is impossible. For the same reason $C != F''$. So $C$ is a facet of $P$ that contains all vertices except $a$, and $P = a * C$. By @p4-cor-faces $C$ is elementary, and by @p4-lem-pyramid it has no section. So $C in BB_(d-1)$ and $P in BB_d$.

  _$Ph$ is not a pyramid._ Then $Ph = hyp(d + 1)$ by @p4-lem-blocks (2). We show that this is impossible. The facets $F'$ and $F''$ of $Ph$ intersect in the set $Sigma$ of $d - 1$ affinely independent points. So $conv Sigma$ is a ridge of $Ph$ and a simplex. We use the facets $T_i$, $O_i$ of @p4-sec-hypersimplex. Two facets $T_i$, $T_j$ have one vertex in common, $O_i inter O_j = hyp(d - 1)$ is not a simplex since $d - 1 >= 4$, and $T_i inter O_i = emptyset$. So the two facets are $O_i$ and $T_j$ with $i != j$. Let
  $k != i, j$. The vertex $j k$ lies in exactly $d + 1$ facets of $Ph$, namely $T_j$, $T_k$ and $O_l$ with $l != j, k$. Among them are $O_i$ and $T_j$, which are replaced by one facet in $P$. So $j k$ lies in only $d$ facets of $P$ and is a simple vertex. By @p4-cor-no-section (2) $P$ has a section, a contradiction.
]

#remark[
  It would be simpler if every section $Sigma$ of a facet $F$ of an elementary polytope $P$ were part of a section $Sigma union {w}$ of $P$, because then a polytope without section would have no facet with a section. This is false. For $d = 4$ let $P$ be the polytope with the vertices $0, ..., 6$ and the facets
  $ 012345, quad 0126, quad 0136, quad 02346, quad 1256, quad 1356, quad 2456, quad 3456 . $
  It is elementary, ${0, 4, 6}$ is a section of the facet $02346$, a pyramid with apex $6$, and no set ${0, 4, 6, w}$ is a section of $P$. (A bending along ${0, 4, 6}$ replaces this facet by the simplices $0246$ and $0346$; the quadrilateral $0 2 4 3$ is divided along $04$, and $2$ and $3$ are no longer related.) For $d = 5$ an example has the vertices $0, ..., 7$ and the facets
  $ 01345, quad 012346, quad 03456, quad 12347, quad 13457, quad 23467, quad 0123567, quad 0124567, quad 34567 , $
  with the section ${0, 2, 3, 4}$ of the facet $012346$. Both polytopes have sections. In these and in all other examples that we found (@p4-sec-checks) the section $Sigma$ of $F$ contains two vertices that are not adjacent. Both polytopes are obtained from three simplices by two gluings, with $m = 1$ and $m = 2$ for $d = 4$ and with $m = 2$ and $m = 3$ for $d = 5$; so the lists belong to elementary polytopes by @p4-thm-gluing.
] <p4-rem-extend>

If the elements of the section $Sigma$ of $F$ are pairwise adjacent, then there is always a vertex $w in.not F$ such that $Sigma union {w}$ is a section of $P$. This is @p4-conj-extend. Its proof uses the classification, so it cannot be used to avoid the bendings.
