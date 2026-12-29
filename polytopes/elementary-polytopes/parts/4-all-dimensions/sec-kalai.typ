#import "notation.typ": *

= Two conjectures of Kalai <p4-sec-kalai>

In 1994 Kalai stated the following conjectures [Kal94, Conj. 11 and 12]. We quote the numbers of the author's version of [Kal94]; we have not compared them with the printed version.

#conjecture(name: "Kalai [Kal94, Conj. 11, last sentence]")[
  Every elementary polytope can be realized with rational coordinates.
] <p4-conj-rational>

#conjecture(name: "Kalai [Kal94, Conj. 12]")[
  + The graph of every elementary $d$-polytope is $(d + 1)$-colourable.
  + Every graph obtained by triangulating (with no new vertices) the $2$-faces of an elementary $d$-polytope is $(d + 1)$-colourable.
] <p4-conj-colour>

The first two sentences of [Kal94, Conj. 11] concern $g_2$ for abstract polytopes and are not treated here. For $d = 3$ every polytope is elementary, @p4-conj-rational follows from Steinitz' theorem, and both parts of @p4-conj-colour are equivalent to the four colour theorem. Kalai repeated @p4-conj-colour (2) in [Kal13], where it is called an old conjecture. In this section we prove @p4-conj-rational and @p4-conj-colour (1) for all $d$. In
@p4-sec-counterexample we show that @p4-conj-colour (2) is false for every $d >= 4$.

For simplicial polytopes of dimension $d >= 4$ the elementary polytopes are the stacked ones (@p4-thm-stacked), and the statements are clear. For the multiplexes of Bisztriczky, @p4-conj-colour (1) is contained in [BBS02, Prop. 2.9 of the arXiv version].

== Rational realizations <p4-sec-rational>

#theorem(name: [for $d = 4$ contained in @p2-thm-rational])[
  Every elementary $d$-polytope, $d >= 3$, has a realization with rational coordinates.
] <p4-thm-rational>

#proof[
  For $d = 3$ this holds for every $3$-polytope, by Steinitz' theorem and its proof [Zie95, Lecture 4], [Grü03, §13.1]. Let $d >= 4$. The elements of $BB_d$ have rational realizations: this holds for the $3$-polytopes $K$, the hypersimplices are defined by points with coordinates $0$ and $1$ (omit one coordinate to obtain points in $bb(R)^(m - 1)$), and the pyramid over a rational polytope can be chosen rational.

  By @p4-thm-decomposition and induction on the number of gluings it is enough to show: _if $Q_1$ and $Q_2$ have rational realizations and the vertex condition holds, then the polytope $P$ of @p4-thm-gluing (2) has a rational realization._ In that theorem the realizations of $Q_1$ and $Q_2$ are arbitrary. We take rational ones and go through the choices in the proof.

  - _Tent form._ The facets of $Q_k$ are spanned by rational points; so the forms $H_T, H_1, ..., H_d$ can be chosen with rational coefficients. Then $ell$ is rational, and so are the new coordinates $(xi, t)$ of all vertices.
  - _The point $xi^0$._ The face $T_M$ of $Delta$ is spanned by rational points, so $xi^0$ can be chosen rational in its relative interior, for example as the barycentre. The map $psi$ of @p4-eq-psi then maps rational points with $t <= 0$ to rational points, and the points $(xi^0, plus.minus 1)$ are rational.
  - _Case 3._ The number $t_0$ can be chosen rational. The points $phi(xi, t) = (xi, t) \/ (t + t_0)$ are rational if $(xi, t)$ is, and $o'' = (vb(0), 1)$.

  So all vertices of $P$ have rational coordinates in $bb(R)^d times bb(R)$. They lie in a rational hyperplane, and a projection that omits one coordinate and is injective on this hyperplane gives a rational realization in $bb(R)^d$.
]

#remark[
  The rational realizations are even dense in the realization space. For $d = 4$ this is contained in @p2-thm-rational, and for all $d$ it is proved in Part V (@p5-thm-dense).
]

== Colouring the graph <p4-sec-colouring>

For a triangulation $Tr$ of the $2$-faces of a polytope $P$ without new vertices let $Gr(P, Tr)$ be the graph whose nodes are the vertices of $P$ and whose edges are the bars, that is, the edges of $P$ and the diagonals used by $Tr$.

#proposition[
  Let $P$ be an elementary $d$-polytope, $d >= 3$, with a triangulation $Tr$ of its $2$-faces, and let $Sigma$ be a section of $P$ such that any two elements of $Sigma$ are joined by a bar. Then $Tr$ induces triangulations $Tr_1$, $Tr_2$ of the $2$-faces of the two pieces $Q_1$, $Q_2$. If $Gr(Q_1, Tr_1)$ and $Gr(Q_2, Tr_2)$ are $(d + 1)$-colourable, so is $Gr(P, Tr)$.
] <p4-prop-compatible>

We call such a section _compatible_ with $Tr$.

#proof[
  By @p4-lem-section (4) a $2$-face with vertices on both sides of $aff Sigma$ meets $aff Sigma$ in a diagonal with ends in $Sigma$. By assumption it is a bar. So $Tr$ induces triangulations of the two parts of this $2$-face, and by @p4-prop-cut (1) of all $2$-faces of $Q_1$ and $Q_2$. No bar of $P$ joins the two sides: edges do not by @p4-lem-section (4), and a diagonal that does would cross the bar in $aff Sigma$. So every bar of $P$ lies in $Q_1$ or in $Q_2$ and is a bar there. Take $(d + 1)$-colourings of the two graphs. The $d$ elements of $Sigma$ are pairwise adjacent in both graphs. So they have
  $d$ different colours in each of them, and after a permutation of the colours of the second graph the two colourings agree on $Sigma$. Together they are a colouring of $Gr(P, Tr)$.
]

#theorem(name: "depends on the four colour theorem")[
  Let $P$ be an elementary $d$-polytope, $d >= 3$. Then $P$ has a triangulation $Tr$ of its $2$-faces without new vertices such that $Gr(P, Tr)$ is $(d + 1)$-colourable. In particular, the graph of $P$ is $(d + 1)$-colourable.
] <p4-thm-colour>

#proof[
  We use the four colour theorem [AH77], [RSST97]. For $d = 3$ the graph $Gr(P, Tr)$ is planar for every $Tr$, since diagonals of the same polygon in $Tr$ do not cross. So it is $4$-colourable. Let $d >= 4$.

  _The elements of $BB_d$._ Here we show the statement for every $Tr$. The $2$-faces of a pyramid $a * C$ are those of $C$ and triangles, and $a$ is adjacent to all vertices of $C$. So $Gr(a * C, Tr)$ arises from a graph $Gr(C, Tr')$ by adding a node that is joined to all others, and one more colour is enough. So $Gr(pyr^(d - 3)(K), Tr)$ has a colouring with $4 + (d - 3) = d + 1$ colours. The $2$-faces of $hyp(m)$, $m >= 5$, are triangles, and two vertices $i j$, $k l$ are adjacent if and only if they have a common node. Give the vertex $i j$
  the colour $i + j mod m$. Two adjacent vertices $i j$, $i k$ get different colours, because $j != k$. So $m$ colours are enough for $hyp(m)$ and $m + (d - m + 1) = d + 1$ colours for $pyr^(d - m + 1)(hyp(m))$. The simplex has $d + 1$ vertices.

  _Gluing._ By @p4-thm-decomposition and induction on the number of vertices we may assume that $P$ has a section $Sigma$ whose pieces $Q_1$, $Q_2$ have triangulations $Tr_1$, $Tr_2$ with $(d + 1)$-colourable graphs. A $2$-face of $P$ is a $2$-face of a piece, or it is divided by $aff Sigma$ along a diagonal into two polygons that are $2$-faces of $Q_1$ and $Q_2$ (@p4-prop-cut (1), @p4-lem-section (4)). So $Tr_1$ and $Tr_2$ define a triangulation $Tr$ of the $2$-faces of $P$. By @p4-lem-section (4) any two elements $x$, $y$ of $Sigma$ are adjacent or $x y$ is a diagonal in $aff Sigma$ of a $2$-face that is divided; so
  $x y$ is a bar. So $Sigma$ is compatible with $Tr$, and @p4-prop-compatible gives the claim.
]

#remark[
  The colouring in the proof has the additional property that the elements of each section used in the decomposition have different colours. The proof works for the triangulations of the $2$-faces that contain all diagonals in the sections along which one cuts. It says nothing on a triangulation that uses, in some $2$-face, a diagonal that crosses a section. The next section shows that this is not only a defect of the proof.
] <p4-rem-crossing-bars>
