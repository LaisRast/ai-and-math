#import "notation.typ": *
#import "fig-slice.typ": fig-slice

= Dimension $4$: the points that occur <p6-sec-prelim>

== Sections and gluings, recalled <p6-sec-sections>

For a face $Theta$ of a polytope $P$ we write $P \/ Theta$ for the quotient; $P \/ v$ is the vertex figure of a vertex $v$. A vertex of a $4$-polytope is _simple_ if it has four neighbours, or equivalently if it lies in four facets; $N(v)$ is the set of the neighbours of $v$. The number of the neighbours of $v$ in a face $F$ is $deg_F (v)$. We write $pyr(K)$ for the pyramid over $K$. The hypersimplex $hyp$ has the ten vertices $i j$, $1 <= i < j <= 5$, and as facets the five tetrahedra $T_i = {i j : j != i}$ and the five octahedra $O_i = {j k : j, k != i}$.

We recall what we need on sections (@p4-def-section, @p4-prop-cut) and gluings (@p4-def-gluing, @p4-thm-gluing). A section $S$ of a $4$-polytope $P$ is a set of four vertices such that every three of them lie in a common facet, but no facet contains $S$. It cuts $P$ into two pieces $Q_1$, $Q_2$ with the common facet $conv S$, a tetrahedron, and $P$ is elementary if and only if both pieces are. Let $m = m(S)$ be the number of the triangles of $conv S$ that are not $2$-faces of $P$. For each of these triangles $t$ the facets of $Q_1$ and $Q_2$ that contain $t$, other than $conv S$, are the two parts of one facet of $P$. We say that they are _merged_ along $t$. Different triangles belong to different facets of $P$, and all other facets of $Q_1$ and $Q_2$ except $conv S$ are facets of $P$. Conversely, two $4$-polytopes can be glued along tetrahedral facets such that a given set of triangles is merged, if the vertex condition holds: there is no vertex $p$ of the common facet that is simple in both polytopes and for which all three triangles at $p$ are merged. This condition holds if $m <= 2$. If $w$ is a simple vertex of $P$ and $P$ is not a simplex, then $N(w)$ is a section, and one of its pieces is the simplex $conv(N(w) union {w})$ (@p4-cor-no-section (2)).

By @p2-cor-classification an elementary $4$-polytope without section is a simplex, a pyramid $pyr(K)$ over a $3$-polytope $K$ without triangular section, not a tetrahedron, or the hypersimplex $hyp$. We call these polytopes _blocks_. In the second case all vertices of $K$ have degree at least $4$ (@p4-lem-blocks (3)), so $f_0 (K) >= 6$ and $f_1 (K) >= 12$. Every elementary $4$-polytope $P$ can be cut along sections until all pieces are blocks. All sections that are used are sections of $P$. The pieces and the sections are the nodes and the edges of a tree, where a section joins the two pieces that contain it as a facet (@p4-lem-tree). The section is then called a _seam_ of the two pieces. A _leaf_ is a piece with only one seam. If a leaf is a simplex and $w$ is its vertex that is not in the seam, then $w$ is a simple vertex of $P$, and the seam is $N(w)$.

== The coordinates $x$, $y$, $z$ <p6-sec-coordinates>

For an elementary $4$-polytope $P$ let $r(e)$ be the number of the facets that contain the edge $e$. Then
$ x = sum_R (f_0(R) - 3) , quad quad y = sum_e (r(e) - 3) , quad quad z = sum_(v in F) (deg_F (v) - 3) , $ <p6-eq-meaning>
where the last sum is over the pairs of a vertex $v$ and a facet $F$ containing it. The first equation is the definition of "elementary", $g_2 (P) = f_1 + sum_R (f_0 (R) - 3) - 4 f_0 + 10 = 0$, and the second one is the first for $P^*$. For the third, $sum_(v in F) deg_F (v) = 2 f_(1 3)$. By Euler's formula for the facets $f_(1 3) = f_(0 3) + 2 f_2 - 2 f_3$, and $f_(0 3) = 3 f_0 + 3 f_3 - 10$ by @p4-eq-incidences. So the sum is $2 f_(1 3) - 3 f_(0 3) = 4 f_2 - 4 f_3 - f_(0 3)$, and this is $z$, since $f_2 - f_3 = f_1 - f_0$. Polarity exchanges $x$ and $y$ and fixes $z$.

With $a = f_0 - 5$, $b = f_3 - 5$, $c = f_1 - 10$ we have $x = 4 a - c$, $y = a + 3 b - c$, $z = 4 c - 7 a - 3 b$, and conversely
$ a = 1/6 (3 x + y + z) , quad quad b = 1/6 (x + 3 y + z) , quad quad c = x + 2/3 (y + z) . $ <p6-eq-abc>
So $a, b, c$ are integers if and only if $(x, y, z)$ is in the lattice
$ LL = {(x, y, z) in ZZ^3 : x equiv y equiv -z mod 3, quad x + y + z equiv 0 mod 2} . $

#lemma[
  Let $P$ be the gluing of the elementary $4$-polytopes $Q_1$, $Q_2$ with $m$ merged triangles, and let $k$ be the number of the edges of the seam that are not edges of $P$. Then
  $ (x, y, z)(P) = (x, y, z)(Q_1) + (x, y, z)(Q_2) + (k, thin 6 - 3 m + k, thin 3 m - 4 k) . $
  An edge of the seam is not an edge of $P$ if and only if both triangles of the seam that contain it are merged and it lies in exactly three facets of $Q_1$ and in exactly three facets of $Q_2$.
] <p6-lem-gluing>

#proof[
  We have $f_0(P) = f_0(Q_1) + f_0(Q_2) - 4$, $f_1(P) = f_1(Q_1) + f_1(Q_2) - 6 - k$ and $f_3(P) = f_3(Q_1) + f_3(Q_2) - 2 - m$. So $(a, b, c)$ is additive up to the summand $(1, 3 - m, 4 - k)$, which gives the first statement. Let an edge of the seam lie in $r_i$ facets of $Q_i$, and let $j <= 2$ of its two triangles be merged. The facet $conv S$ is counted in both $r_i$ and is not a facet of $P$. So the segment lies in $r_1 + r_2 - 2 - j$ facets of $P$. If it is not an edge, then the smallest face that contains it is a $2$-face (@p4-lem-section (3)), and it lies in exactly two facets. So it is an edge if and only if this number is at least $3$. As $r_i >= 3$, this fails only for $j = 2$, $r_1 = r_2 = 3$.
]

If an edge is lost, two triangles are merged. So for $m <= 2$ the last vector in the lemma is
$ (0, 6, 0) thin (m = 0) , quad (0, 3, 3) thin (m = 1) , quad (0, 0, 6) "or" (1, 1, 2) thin (m = 2) . $ <p6-eq-deltas>

== The points that occur <p6-sec-points>

Let $HH$ be the set of all sums, with at least one summand, of the vectors
$ (6, 0, 0), quad (0, 6, 0), quad (0, 0, 6), quad (0, 3, 3), quad (3, 0, 3), quad (1, 1, 2) . $

#lemma[
  Let $(x, y, z) in LL$ with $x, y, z >= 0$, not all zero. Then $(x, y, z) in.not HH$ if and only if $z = 1$, or $z in {0, 2, 4}$ and $x equiv z\/2 + 3 mod 6$. In the second case also $y equiv z\/2 + 3 mod 6$.
] <p6-lem-semigroup>

#proof[
  Every such point can be written uniquely as $(r + 3 p, r + 3 q, 2 r + 3 s)$ with $r in {0, 1, 2}$, $p, q >= 0$ and an integer $s$, where $p + q + s$ is even. Let $HH_0$ be the set of the sums, possibly empty, of the first five vectors. All of them have $r = 0$, and a point $(3 p, 3 q, 3 s)$ with $p, q, s >= 0$ and $p + q + s$ even is in $HH_0$ if and only if it is not true that $s = 0$ and $p$, $q$ are odd. Indeed, if $p$ and $q$ are odd, one needs $(3, 0, 3)$ and $(0, 3, 3)$, so $s >= 2$, and this is sufficient; if exactly one of them is odd, then $s$ is odd, and one of these two vectors is enough; and
  if both are even, then $s$ is even. Since $3 dot (1, 1, 2) = (0, 3, 3) + (3, 0, 3)$, the set $HH union {0}$ is the union of the sets $r (1, 1, 2) + HH_0$, $r = 0, 1, 2$. So the points that are not in it are those with $s < 0$, that is, $r = 2$, $s = -1$ and $z = 1$; and those with $s = 0$, that is, $z = 2 r$, for which $p$ and $q$ are odd.
]

#fig-slice() <p6-fig-slice>

So @p6-thm-main says that a point other than $0$ belongs to an elementary $4$-polytope if and only if it is in $HH$ and is not one of $(0, 0, 6)$, $(0, 0, 12)$, $(0, 0, 18)$, $(0, 0, 42)$. By @p6-eq-abc the point $(0, 0, 6 t)$ has $a = b = t$ and $c = 4 t$, so $f_0 = f_3 = 5 + t$. See @p6-fig-slice.

#proposition[
  If $P$ is an elementary $4$-polytope other than the simplex, then $(x, y, z)(P) in HH$.
] <p6-prop-in-semigroup>

#proof(title: [Proof from @p6-thm-inequality])[
  We use induction on $a + b$. The point is not $0$, because $a = f_0 (P) - 5 > 0$. Suppose that it is not in $HH$. By @p6-lem-semigroup $z <= 4$. So by @p6-thm-inequality $P$ or $P^*$ has a section with $m <= 2$. As $HH$ is invariant under the exchange of $x$ and $y$, we may assume that it is $P$. For the pieces $a_1 + b_1 + a_2 + b_2 = a + b - 4 + m < a + b$. So their points are in $HH union {0}$, and by @p6-lem-gluing and @p6-eq-deltas the point of $P$ is in $HH$, a contradiction.
]
