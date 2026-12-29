#import "notation.typ": *

= The inequality <p6-sec-inequality>

In this section we prove @p6-thm-inequality. Let $P$ be an elementary $4$-polytope other than the simplex such that all sections of $P$ and of $P^*$ have $m >= 3$. The assumption $z(P) <= 5$, which leads to a contradiction, is used only in @p6-sec-end-inequality.

The pyramid over the octahedron shows that the bound is best possible: it has $f = (7, 18, 20, 9)$, so $(x, y, z) = (0, 6, 6)$, and no section. Its polar is the pyramid over the cube, and the sections of this polytope have $m = 4$: a section of $pyr(K)$ with the apex $o$ consists of $o$ and three vertices of $K$ that lie pairwise, but not all three, in common faces @p2-thm-pyr-sections. For the cube no two of them are adjacent, so none of the four triangles is a $2$-face.

== Costs <p6-sec-costs>

The _cost_ of a pair $(v, F)$ of a vertex $v$ and a facet $F$ containing it is $deg_F (v) - 3 >= 0$. By @p6-eq-meaning $z$ is the sum of all costs. The cost of a vertex $v$ is the sum over all facets that contain it. In the vertex figure it is the sum of $f_0 (R) - 3$ over the $2$-faces $R$, so by Euler's formula
$ cost(v) = 2 f_0(P \/ v) - f_2(P \/ v) - 4 . $ <p6-eq-cost>

#lemma[
  + At a simple vertex $w$ of $P$ at most one facet is a tetrahedron.
  + A facet that is a tetrahedron contains at most one simple vertex of $P$.
  + Let $w$ be a simple vertex and $F$ a facet at $w$ that is not a tetrahedron, and let $w x y$ and $w y u$ be triangles and $2$-faces of $F$. Then $(y, F)$ has cost at least $1$.
  + A facet with five vertices that has two disjoint pairs of non-adjacent vertices is a pyramid over a quadrilateral. The pair of its apex and this facet has cost $1$.
] <p6-lem-costs>

#proof[
  (1) $N(w)$ is a section, since $P$ is not a simplex. A triangle $t subset N(w)$ is a $2$-face of $P$ if and only if the facet that contains $w$ and $t$ is the tetrahedron on $t union {w}$. So $m(N(w))$ is the number of the facets at $w$ that are not tetrahedra, and $m >= 3$. Statement (2) is (1) for $P^*$. (3) The vertex $w$ has degree $3$ in $F$, with the neighbours $x, y, u$. Suppose that $y$ also has degree $3$ in $F$. Then its neighbours are $w, x, u$. The third $2$-face of $F$ at $y$ contains $x, y, u$, and the third one at $w$ contains $x, w, u$. They are different, so $x u$ is an edge, and both are triangles. So $F$ is a tetrahedron, a contradiction.
  (4) The fifth vertex is the only one that can have degree $4$. The bipyramid over a triangle has only one pair of non-adjacent vertices, and the only other $3$-polytope with five vertices is the pyramid over a quadrilateral.
]

== Ends of the tree of pieces <p6-sec-ends>

We fix a decomposition of $P$ into blocks.

#lemma[
  + A leaf that is not a simplex has costs of at least $3$ at vertices outside its seam.
  + If a leaf is a simplex, then at least three of the four triangles of its seam are merged.
] <p6-lem-leaves>

#proof[
  (1) For a vertex $v$ of a leaf $B$ outside its seam $P \/ v = B \/ v$. Let $B = pyr(K)$. The seam is the pyramid over a triangle of $K$, because $K$ is not a tetrahedron. So at least three vertices of $K$ are not in it. For each of them $B \/ v$ is a pyramid over a polygon with $deg_K (v) >= 4$ vertices, so the cost is at least $1$. For $B = hyp$ there are six vertices outside the seam, and the vertex figures are triangular prisms, with cost $3$. (2) The seam is $N(w)$ for a simple vertex $w$, and $m >= 3$.
]

Let $B$ be a block, and let some seams $T_i$ of $B$ belong to leaves that are simplices, with the vertices $w_i in.not T_i$. For a triangle $t$ of $B$ that lies in one of these $T_i$ let $mu(t) = 1$ if $t$ is not a $2$-face of $P$, and $mu(t) = 0$ if it is. So $mu(t) = 1$ if and only if the two parts of $partial P$ on the two sides of $t$ belong to one facet. By @p6-lem-leaves (2) at least three of the four triangles of every $T_i$ have $mu = 1$. If $mu(t) = 0$ and $t subset T_i$, then the tetrahedron on $t union {w_i}$ is a facet of $P$.

Let $v$ be a vertex of $B$ such that all seams of $B$ at $v$ belong to such leaves. Then we know the vertex figure $P \/ v$. We call the facets of $B$ that are not seams, and the tetrahedra on $t union {w_i}$ for the triangles $t subset T_i$, the _parts_. The facets of $P$ at $v$ arise from the parts at $v$: two parts are joined if they lie on the two sides of a triangle $t in.rev v$ with $mu(t) = 1$. Every tetrahedron is joined to other parts only across its triangle in $B$, so the joins form a forest. If a part at $v$ is the tetrahedron on $t union {w_i}$, then $v in t$. So the parts at $v$ that belong to one facet are joined across triangles that contain $v$. Therefore
$ f_2 (P \/ v) = ("number of the parts at" v) - ("number of the triangles" t in.rev v "with" mu(t) = 1) . $ <p6-eq-count-facets>
The neighbours of $v$ in $P$ are the $w_i$ with $v in T_i$ and those neighbours $u$ of $v$ in $B$ for which the edge $v u$ lies in at least three facets of $P$. This number is found in the same way from the parts and the triangles that contain both $v$ and $u$. If it is $2$, we say that $u$ _vanishes_ at $v$; then $v u$ is not an edge of $P$.

An _end_ is a block $B$ that has at least one seam to a leaf that is a simplex and at most one seam that does not belong to such a leaf. If the latter exists, we call it $S_0$. The _outer_ vertices of the end are the vertices of $B$ that are not in $S_0$. The _own costs_ of the end are the costs of the pairs $(v, F)$ for which $v$ is an outer vertex, or $F$ is a union of parts of $B$, so that $F$ is not continued behind $S_0$. In both cases $F$ contains a vertex of $B$ or of one of its leaves that is not in $S_0$. The aim of the next three subsections is the following statement.

#proposition[
  If $S_0$ exists, then the own costs of the end are at least $3$; or they are at least $2$, and there are two further costs, which are not own costs, at vertices of $S_0$ in facets that contain an outer vertex or a vertex $w_i$ of the end. In the second case $B$ is a simplex or a pyramid.
] <p6-prop-ends>

== Ends whose block is a simplex <p6-sec-ends-simplex>

Let $B$ be the simplex on ${1, ..., 5}$, $T_i = B without {i}$, $t_(i j) = B without {i, j}$ and $mu_(i j) = mu(t_(i j))$. We consider the vertex $5$ and suppose that all seams of $B$ at $5$ belong to leaves that are simplices. Let $J subset {1, 2, 3, 4}$ be the set of the $i$ for which $T_i$ is such a seam, and $s = abs(J) >= 1$. The triangles at $5$ with a value $mu$ are the $t_(i j)$ for the pairs ${i, j} subset {1, 2, 3, 4}$ that meet $J$. We denote the sum of these values by $abs(mu)$. The parts at $5$ are the $T_i$ with $i in.not J$ and three tetrahedra for each $i in J$. With the number $nu$ of the elements of ${1, 2, 3, 4}$ that vanish at $5$ we get
$ f_0(P \/ 5) = 4 + s - nu , quad quad f_2(P \/ 5) = 4 + 2 s - abs(mu) , quad quad cost(5) = abs(mu) - 2 nu . $ <p6-eq-simplex>
The parts that contain $5$ and $l <= 4$ are the $T_i$ with $i in.not J$, $i != l$, and two tetrahedra for each $i in J$, $i != l$. So $l$ vanishes if and only if
$ sum_(i <= 4, thin i != l) cases(2 &"if" i in J, 1 &"if" i in.not J) - sum_(i, j != l) mu_(i j) = 2 . $ <p6-eq-vanish>
By @p6-lem-leaves (2) every $i in J$ lies in at least two pairs ${i, j} subset {1, 2, 3, 4}$ with $mu_(i j) = 1$.

#lemma[
  The case $s = 1$ does not occur. If $s >= 2$, then up to the numbering one of the following cases occurs.
  #figure(kind: "none", supplement: none, table(
    columns: 5, align: (center, left, center, center, left),
    table.header[$J$][pairs with $mu = 1$][vanish at $5$][$cost(5)$][case],
    [$1, 2$], [$12, 13, 23$], [$4$], [$1$], [(A)],
    [$1, 2$], [$12, 13, 24$], [none], [$3$], [],
    [$1, 2, 3$], [$12, 13, 23$], [none], [$3$], [],
    [$1, 2, 3$], [four pairs], [none], [$4$], [],
    [$1, 2, 3$], [all except $14$], [$1$], [$3$], [],
    [$1, 2, 3$], [all except $12$], [$1, 2$], [$1$], [(C)],
    [$1, 2, 3$], [all], [$1, 2, 3$], [$0$], [(D)],
    [$1, 2, 3, 4$], [at least four pairs], [none], [$abs(mu) >= 4$], [],
  ))
] <p6-lem-simplex-table>

#proof[
  _$s = 1$, $J = {1}$._ By @p6-eq-vanish the vertex $2$ vanishes if and only if $mu_(1 3) = mu_(1 4) = 1$, and similarly for $3$ and $4$. If all three values are $1$, then $f_0(P \/ 5) = 2$, which is impossible. So we may assume that $mu_(1 2) = mu_(1 3) = 1$ and $mu_(1 4) = 0$. Then only $4$ vanishes and $5$ is a simple vertex. The tetrahedron on $t_(1 4) union {w_1}$ is a facet with the two simple vertices $w_1$ and $5$, against @p6-lem-costs (2).

  _$s = 2$, $J = {1, 2}$._ The pairs are $12, 13, 14, 23, 24$. By @p6-eq-vanish $1$ vanishes if and only if $mu_(2 3) = mu_(2 4) = 1$; $2$ if and only if $mu_(1 3) = mu_(1 4) = 1$; $3$ if and only if $mu_(1 2) = mu_(1 4) = mu_(2 4) = 1$; and $4$ if and only if $mu_(1 2) = mu_(1 3) = mu_(2 3) = 1$. If $abs(mu) = 5$, all four vanish and $f_0(P \/ 5) = 2$, which is impossible. If $abs(mu) = 4$, exactly two vanish: $1$ and $2$ if $mu_(1 2) = 0$, $1$ and $3$ if $mu_(1 3) = 0$, and similarly for the other pairs. So $5$ is simple. The pair with $mu = 0$ gives a tetrahedral facet that contains $5$ and a vertex $w_i$, against
  @p6-lem-costs (2). As $1$ and $2$ lie in at least two pairs each, the only other possibility is $abs(mu) = 3$ with $mu_(1 2) = 1$, one pair $1 j$ and one pair $2 j'$. The first line of the table is $j = j'$, the second one $j != j'$.

  _$s = 3$, $J = {1, 2, 3}$._ All six pairs have a value. The left hand side of @p6-eq-vanish for $l = 4$ is $6 - (mu_(1 2) + mu_(1 3) + mu_(2 3)) >= 3$. So $4$ does not vanish. The vertex $1$ vanishes if and only if $mu_(2 3) = mu_(2 4) = mu_(3 4) = 1$, and similarly for $2$ and $3$. Each of $1, 2, 3$ lies in at least two pairs with $mu = 1$. So $abs(mu) = 3$ is possible only for $12, 13, 23$. If $1$ vanishes, then the three pairs above and two pairs at $1$ have $mu = 1$; so nothing vanishes for $abs(mu) <= 4$. For $abs(mu) = 5$ the pair with $mu = 0$ is up to numbering $14$ or $12$, and the table follows.

  _$s = 4$._ The left hand side of @p6-eq-vanish is at least $6 - 3$, so nothing vanishes. Each of the four numbers lies in at least two pairs with $mu = 1$, so $abs(mu) >= 4$.
]

In the cases (A), (C), (D) there are further own costs. Let $i, j in J$ with $mu_(i j) = 1$, let ${1, 2, 3, 4} = {i, j, l, n}$, and suppose that $l$ vanishes at $5$. The two tetrahedra on $t_(i j) union {w_i}$ and $t_(i j) union {w_j}$ are joined along $t_(i j) = {l, n, 5}$ and to nothing else. So $F = conv{w_i, w_j, l, n, 5}$ is a facet of $P$. Neither $w_i w_j$ nor $l 5$ is an edge. By @p6-lem-costs (4) $F$ is a pyramid with the apex $n$, and _the pair $(n, F)$ has cost $1$._ This gives
- in (A) one such cost, with the apex $3$ ($i j = 12$, $l = 4$);
- in (C) two such costs, with the apex $4$ ($i j = 13$, $l = 2$ and $i j = 23$, $l = 1$);
- in (D) three such costs, with the apex $4$.

#proof(title: [Proof of @p6-prop-ends if $B$ is a simplex])[
  Let $S_0 = T_5$. The vertex $5$ is outer, and the costs just described are own costs. So the own costs are at least $3$ except in the case (A), where they are at least $2$. Consider (A). Here $mu_(1 4) = mu_(2 4) = 0$. By @p6-lem-leaves (2) the other three triangles of $T_1$ and of $T_2$ have $mu = 1$, in particular $t_(1 5)$ and $t_(2 5)$. So the tetrahedron on $t_(1 5) union {w_1} = {2, 3, 4, w_1}$ is a part of a facet $H_1$ of $P$ that is not a tetrahedron. The triangle $w_1 2 3$ is a $2$-face of $P$, because it is a face of the facet on $t_(1 4) union {w_1} = {2, 3, 5, w_1}$. The triangle $w_1 3 4$ is a $2$-face of $P$, because it is a face of the pyramid $F$ with
  the apex $3$. Both are faces of $H_1$. By @p6-lem-costs (3) the pair $(3, H_1)$ has cost at least $1$. In the same way the tetrahedron on ${1, 3, 4, w_2}$ is a part of a facet $H_2$, and $(3, H_2)$ has cost at least $1$. The triangles $t_(1 5)$ and $t_(2 5)$ of the section $S_0$ are different, so $H_1 != H_2$.
]

== Ends whose block is the hypersimplex <p6-sec-ends-hyp>

#lemma[
  An end whose block is $hyp$ has own costs of at least $6$, also if $S_0$ does not exist.
] <p6-lem-ends-hyp>

#proof[
  We may assume that $S_0 = T_5$ if it exists. Consider the six vertices $v = i j$ with $i, j <= 4$. They are outer. The figure $B \/ v$ is a triangular prism whose triangles belong to $T_i$ and $T_j$, and the only seams that $v$ can lie in are $T_i$ and $T_j$. Let $T_i$ be the seam of a leaf. By @p6-lem-leaves (2) two or three of its triangles at $v$ have $mu = 1$. An edge at $v$ in $T_i$ lies in three facets of $B$, one of which is $T_i$. So its end vanishes at $v$ if and only if both triangles of $T_i$ that contain the edge have $mu = 1$. By @p6-eq-cost and @p6-eq-count-facets the leaf changes the cost of $v$ by $2 (1 - nu) - (2 - epsilon) = epsilon - 2 nu$, where $epsilon$ is the number of the triangles with $mu = 1$ and $nu$ the number of the vertices
  that vanish. For $epsilon = 2$ we have $nu = 1$ and the change is $0$; for $epsilon = 3$ we have $nu = 3$ and the change is $-3$.

  The prism has cost $3$. So the change is $-3$ for at most one of $T_i$, $T_j$. Suppose that it is $-3$ for $T_i$ and that $T_j$ is also the seam of a leaf. Then the change for $T_j$ is $0$, and $f_0(P \/ v) = 6 + 2 - 3 - 1 = 4$, so $v$ is simple. One of the triangles of $T_j$ at $v$ has $mu = 0$. It gives a tetrahedral facet that contains $v$ and the simple vertex of the leaf at $T_j$, against @p6-lem-costs (2). So if $cost(v) < 3$, exactly one of $T_i$, $T_j$ is the seam of a leaf. If $n$ of the four facets $T_1, ..., T_4$ are seams of leaves, this holds for $n (4 - n) <= 4$ of the six vertices. The other ones, at least two, have cost $3$.
]

== Ends whose block is a pyramid <p6-sec-ends-pyramid>

Let $B = pyr(K)$ with the apex $o$. The seams of $B$ are pyramids over triangles of $K$. Let $S_0 = pyr(tau_0)$, if it exists. We say that a leaf at $pyr(R)$ is _merged_ if $mu(R) = 1$.

Let $v$ be an outer vertex in $K$ and $n = deg_K (v) >= 4$. Let $v$ lie in the seams of $s$ leaves, $s_1$ of them merged and $s_0 = s - s_1$ not merged. For the edges $v e$ of $K$ at $v$ let $mu(e) = mu(o v e)$ if this triangle lies in the seam of a leaf, and $mu(e) = 0$ otherwise. Let $abs(mu)$ be the sum of the $mu(e)$. The parts at $v$ are the facets of $B$ at $v$, which are $K$ and $n$ pyramids, where $s$ of the pyramids are replaced by three tetrahedra each. Consider the parts and the triangles with $mu = 1$ that contain $v$ and $e$: a leaf at the edge $v e$ replaces one part by two, and if it is merged, one more triangle has $mu = 1$. So $v e$ lies in $3 - mu(e) + ("number of the leaves at" v e "that are not merged")$ facets. Hence
#align(center)[$e$ vanishes at $v$ if and only if $mu(e) = 1$ and no leaf at $v e$ is not merged.]
In the same way $o v$ lies in $n + s - abs(mu)$ facets. Let $alpha = 1$ if $o$ vanishes at $v$, that is, if $abs(mu) = n + s - 2$, and $alpha = 0$ otherwise. With the number $nu$ of the $e$ that vanish we get $f_0(P \/ v) = n + 1 + s - nu - alpha$ and $f_2(P \/ v) = n + 1 + 2 s - s_1 - abs(mu)$, so
$ cost(v) = (n - 3 + s_1 - nu) + (abs(mu) - nu - 2 alpha) . $ <p6-eq-pyramid>
The first bracket is the cost of $v$ in the facet that contains $K$. So both brackets are non-negative.

#lemma[
  If $v$ lies in the seam of a leaf that is not merged, then $cost(v) >= 3$.
] <p6-lem-not-merged>

#proof[
  Let $R$ be the triangle of such a leaf. As $mu(R) = 0$, the other three triangles of its seam have $mu = 1$ by @p6-lem-leaves (2). So $mu(e) = 1$ for the two edges $v e$ in $R$, and these $e$ do not vanish. The $s_0$ triangles of the leaves that are not merged contain at least $s_0 + 1$ of the $n$ edges at $v$, and all $n$ if $s_0 = n$. So $abs(mu) - nu >= min(s_0 + 1, n)$.

  _Let $alpha = 0$._ If $s_0 >= 2$, the second bracket is at least $3$. If $s_0 = 1$, it is at least $2$, and we show that the first one is at least $1$. At most $n - 2$ of the $e$ vanish, so the first bracket is at least $s_1 - 1$, which is enough for $s_1 >= 2$. If $s_1 = 0$, then $nu = 0$, and it is $n - 3 >= 1$. If $s_1 = 1$, then $nu <= 2$, and it is at least $n - 4$. It is zero only for $n = 4$ and $nu = 2$. In this case all four $mu(e)$ are $1$, so $abs(mu) = 4 = n + s - 2$ and $alpha = 1$, a contradiction.

  _Let $alpha = 1$._ Then $n + s - 2 = abs(mu) <= n$, so $s <= 2$. If $s = 1$, then $abs(mu) <= 2 < n - 1$, a contradiction. So $s = 2$ and all $n$ values are $1$. The triangles of two leaves contain at most four edges at $v$, so $n = 4$ and the two triangles have only $v$ in common. If $s_0 = 2$, then $nu = 0$ and $cost(v) = 1 + 2 = 3$. If $s_0 = 1$, then $s_1 = 1$, $nu = 2$ and $f_0(P \/ v) = 4 + 1 + 2 - 2 - 1 = 4$. So $v$ is simple. It lies in the tetrahedral facet $conv(R union {w})$ of the leaf that is not merged, together with the simple vertex $w$ of this leaf, against @p6-lem-costs (2).
]

So if some leaf at the end is not merged, the own costs are at least $3$, because its triangle $R != tau_0$ has an outer vertex. _From now on let all leaves at $B$ be merged._ Let $C$ be the union of $B$ and these leaves; it is a piece of $P$ at $S_0$, or $C = P$. The parts on $K$ and on all $R union {w}$ belong to one facet of $C$. It contains all vertices of $C$ except $o$. So $C = pyr(K')$ for a $3$-polytope $K'$ with $f_0(K') = f_0(K) + ("number of the leaves") >= 7$.

#lemma[
  Let $S_0$ exist, let all leaves be merged, and suppose that the own costs are at most $2$. Then $K'$ is the polytope $Y$ with the vertices $x_1, x_2, x_3, q, v, v', u$ and the $2$-faces
  $ tau_0 = x_1 x_2 x_3 , quad x_1 x_2 q , quad x_1 v q , quad x_2 v' q , quad q v u v' , quad x_2 x_3 u v' , quad x_1 x_3 u v . $
] <p6-lem-exceptional>

#proof[
  _Notation._ Now $tau_0 = {x_1, x_2, x_3}$ is a $2$-face of $K'$. Let $A_i$ be the $2$-face of $K'$ that shares with $tau_0$ the edge without $x_i$, and $D_i = deg_(K') (x_i)$. The $2$-faces other than $tau_0, A_1, A_2, A_3$ are called _free_. A free face contains at most one $x_i$, since otherwise it would contain an edge of $tau_0$. For a free face $R$ the facet $pyr(R)$ of $C$ has no triangle in $S_0$, so it is a facet of $P$, and $(o, pyr(R))$ has the cost $f_0(R) - 3$, which is an own cost. For a vertex $v in.not tau_0$ of $K'$ the figure $P \/ v = C \/ v$ is a pyramid over a polygon, and
  $cost(v) = deg_(K') (v) - 3$; this cost belongs to the facet that contains $K'$. Let $O$ be the set of the vertices outside $tau_0$ of degree $3$, and $H$ the set of those of larger degree. The elements of $O$ are simple in $P$.

  (i) _Each $v in O$ lies in at least two $2$-faces of $K'$ that are free with more than three vertices, or are one of the $A_i$._ Indeed, the facets of $P$ at $v$ are the one that contains $K'$, which is not a tetrahedron, and the three that contain $pyr(R)$ for the $2$-faces $R in.rev v$ of $K'$. By @p6-lem-costs (1) at most one of them is a tetrahedron.

  (ii) _A free triangle contains at most one element of $O$_ by @p6-lem-costs (2), since the pyramid over it is a facet of $P$. As it contains at most one $x_i$, it contains an element of $H$.

  _Counting._ Let $theta$ be the number of the free triangles and $kappa$ that of the other free faces, $zeta = sum_(v in H) (deg v - 3)$ and $h = f_0(K') - 3 >= 4$. The own costs are at least $zeta + kappa$, so $zeta + kappa <= 2$; if a free face has more than four vertices, then $kappa = 1$ and $zeta = 0$. The polytope $K'$ has $4 + theta + kappa$ two-dimensional faces and $1/2 (D_1 + D_2 + D_3 + 3 h + zeta)$ edges. At $x_i$ there are $D_i - 3$ free faces. So $D_1 + D_2 + D_3 = 9 + I$, where $I$ is the number of the pairs of an $x_i$ and a free face that contains it. Euler's formula gives
  $ h = 1 + 2 theta + 2 kappa - zeta - I >= 4 . $ <p6-eq-h>

  _$zeta = 0$._ Then $theta = 0$ by (ii), and @p6-eq-h gives $kappa = 2$ and $I <= 1$. Both free faces are quadrilaterals, and $h = 5 - I$. If $I = 0$, both have all their vertices among the five vertices outside $tau_0$, and if $I = 1$, one has four and the other three vertices among four. In both cases they have three common vertices, which is impossible.

  _$zeta = 1$._ Then $H = {q}$ with $deg q = 4$, and $kappa <= 1$. By (ii) every free triangle has the form ${v, x_i, q}$ with $v in O$. So $I = theta + epsilon$, where $epsilon <= 1$ is the number of the $x_i$ in the free face $Q$ that is not a triangle, and $h = theta + 2 kappa - epsilon$.
  - Let $kappa = 0$. Then $theta = h >= 4$. So all four faces at $q$ are free triangles, and the neighbours of $q$ are alternately in $O$ and in $tau_0$. An element of $O$ among them lies in two free triangles, against (i).
  - Let $kappa = 1$ and $theta >= 3$. Then three consecutive faces at $q$ are free triangles, and one of the two middle neighbours of $q$ is an element of $O$ in two free triangles, against (i).
  - So $kappa = 1$, $theta = 2$, and @p6-eq-h gives $epsilon = 0$, $h = 4$. The face $Q$ is a quadrilateral without $x_i$, so its vertices are $q$ and the three elements of $O$. If the two free triangles at $q$ are neighbours, then by (i) their common edge ends in some $x_i$, and they are $x_i v q$ and $x_i v' q$ with $v != v'$. The other two faces at $q$ share an edge $q u$. One of them is $Q$, so $u in O$, and $u != v, v'$. The other one contains $q$, $u$ and one of $v$, $v'$, so it has three vertices in common with $Q$, which is impossible. So the triangles are not neighbours, and $Q$ is between them.
    Hence the neighbours of $q$ in $Q$ are elements $v, v'$ of $O$, and the triangles are, up to the numbering, $x_1 v q$ and $x_2 v' q$. The fourth face at $q$ contains $x_1, q, x_2$, so it is $A_3 = x_1 x_2 q$. Let $u$ be the fourth vertex of $Q$. It is adjacent to $v$ and $v'$. The third face at $v'$ contains $x_2, v', u$ and is not free, so it is $A_1$. In the same way $A_2$ contains $x_1, v, u$. So $A_1 inter A_2$ contains $x_3$ and $u$, and $x_3 u$ is an edge. All vertices are used, and $K' = Y$.

  _$zeta = 2$._ Then $kappa = 0$, and by (i) every $v in O$ lies in two of the $A_i$. The intersection of these is an edge $v x_l$, and $x_l$ has degree $3$. Different elements of $O$ belong to different $l$. So $abs(O) <= 3$.
  - If $H$ has one element, of degree $5$, then $h >= 4$ gives $abs(O) = 3$. So all $D_i$ are $3$, and the sum of all degrees is $9 + 9 + 5$, which is odd, a contradiction.
  - Let $H = {q_1, q_2}$, both of degree $4$. If $abs(O) = 3$, then $h = 5$, all $D_i$ are $3$ and $I = 0$, so $theta = 3$ by @p6-eq-h. The free triangles contain no $x_i$, so by (ii) all three contain $q_1$ and $q_2$, but only two faces can contain both. If $abs(O) = 2$, then $h = 4$ and $2 theta = 5 + I$ by @p6-eq-h, so $theta >= 3$. We may assume $D_1 = D_2 = 3$. So only $x_3$ lies in free faces. By (i) each element of $O$ lies in at most one free triangle. A free triangle without element of $O$ is ${x_3, q_1, q_2}$. So $theta = 3$ and $I = 1$. Then only this triangle contains $x_3$, and the other
    two also contain $q_1$ and $q_2$. Again three faces contain $q_1$ and $q_2$, a contradiction.
]

#proof(title: [Proof of @p6-prop-ends if $B$ is a pyramid])[
  By @p6-lem-not-merged and @p6-lem-exceptional we may assume that all leaves are merged and $C = pyr(Y)$. The pairs of $q$ with the facet containing $K'$ and of $o$ with the pyramid over $q v u v'$ have cost $1$ each. These are two own costs. The edges $o x_1$ and $o x_2$ lie in $deg_Y (x_1) = deg_Y (x_2) = 4$ facets of $C$, so they are edges of $P$ (@p6-lem-gluing). Let $G$ be the facet of $P$ that contains the pyramid over $A_1 = x_2 x_3 u v'$. If $G$ is equal to this pyramid, then $deg_G (o) = 4$. Otherwise it is the union of this pyramid and a $3$-polytope behind $S_0$ along the triangle $o x_2 x_3$. In both of them $o$
  has degree at least $4$ and $3$, respectively, and of the common edges $o x_2$, $o x_3$ at most the second one is not an edge of $P$. So $deg_G (o) >= 4 + 3 - 2 - 1 = 4$. So $(o, G)$ has cost at least $1$, and the same holds for the facet that contains the pyramid over $A_2$. The two facets are different, since the triangles $o x_2 x_3$ and $o x_1 x_3$ of $S_0$ are different, and they are none of the two facets above. If one of these two costs is an own cost, then the own costs are at least $3$.
]

With @p6-lem-ends-hyp this completes the proof of @p6-prop-ends.

== End of the proof of the inequality <p6-sec-end-inequality>

#proof(title: [Proof of @p6-thm-inequality])[
  We suppose that $z(P) <= 5$.

  _One piece._ $P$ is a block. By @p6-eq-xyz $z(pyr(K)) = f_1(K) - 6 >= 6$, and $z(hyp) = 30$.

  _Two pieces._ Two simplices have only simple vertices, and the vertex condition gives $m <= 2$, which is excluded. If none of the pieces is a simplex, then $z >= 6$ by @p6-lem-leaves (1). For a simplex and $hyp$ the six vertices outside the seam have cost $3$ each. Let the pieces be a simplex and $pyr(K)$ with the seam $pyr(tau)$. By @p6-lem-gluing $z = f_1(K) - 6 + 3 m - 4 k$. The edges $o x$ with $x in tau$ lie in at least four facets of $pyr(K)$. So only edges of $tau$ can be lost, and $k <= 3$. For $m = 4$ we get $z >= 6 + 12 - 12 = 6$. For $m = 3$ the edges that are in two merged triangles are the three edges at one vertex of the seam; so $k <= 2$ and $z >= 6 + 9 - 8 = 7$.

  _At least three pieces._ If two leaves are not simplices, then $z >= 6$ by @p6-lem-leaves (1). So let at most one leaf $L$ be not a simplex. Remove all leaves from the tree of pieces. The rest is a tree $cal(T)'$ with at least one node.

  (a) _$cal(T)'$ has at least two nodes._ Let $B_1$, $B_2$ be two leaves of $cal(T)'$. Each of them has exactly one neighbour in $cal(T)'$, and at least one leaf of the original tree as a neighbour.

  Suppose first that all leaves are simplices. Then $B_1$ and $B_2$ are ends with a seam $S_0$, and @p6-prop-ends applies to both. An own cost of the first end is not one of the second: it belongs to a pair $(v, F)$ where $F$ contains a vertex strictly on the side of the first end, so $F$ is not a union of parts of the second end; and if $v$ is an outer vertex of the first end, it is not in the second one, while otherwise $F$ is a union of parts of the first end and contains no outer vertex of the second one. A further cost of the first end belongs to a vertex $p in S_0$ and a facet that is not a union of parts of the second end. If $p$ is a vertex of $B_2$, then it lies in all
  seams between $B_1$ and $B_2$, so it is not an outer vertex of $B_2$. So this cost is not an own cost of the second end. If both ends have own costs of at least $3$, then $z >= 6$. Otherwise one of them has own costs of at least $2$ and two further costs, and the other one has own costs of at least $2$. So $z >= 6$ again.

  Suppose that $L$ is not a simplex. One of $B_1$, $B_2$, say $B_1$, is not adjacent to $L$. It is an end with a seam $S_0$, and its own costs and further costs are at least $3$ together. The leaf $L$ has costs of at least $3$ at vertices $v$ outside its seam. These are different from the others: $v$ is not in the end, and a vertex of $S_0$ in $L$ lies in the seam of $L$. So $z >= 6$.

  (b) _$cal(T)'$ has one node $B$._ If one leaf $L$ is not a simplex, then $B$ is an end whose seam $S_0$ belongs to $L$, and $z >= 3 + 3$ as in (a). Let all leaves be simplices, so that $S_0$ does not exist.

  If $B = hyp$, then $z >= 6$ by @p6-lem-ends-hyp. Let $B = pyr(K)$. If a leaf is not merged, the three vertices of its triangle in $K$ have cost at least $3$ by @p6-lem-not-merged. If all leaves are merged, then $P = pyr(K')$ with $f_0(K') >= 7$, and $z = f_1(K') - 6$. Suppose that $f_1(K') <= 11$. Then $f_0(K') = 7$, $f_1(K') = 11$, $f_2(K') = 6$, and $K'$ has six vertices of degree $3$ and one of degree $4$. By @p6-lem-costs (2) a triangle of $K'$ contains at most one vertex of degree $3$. So $K'$ has no triangle, and $22 = 2 f_1(K') >= 4 dot 6$, a contradiction. So $z >= 6$.

  Let $B$ be the simplex on ${1, ..., 5}$, and let $J$ be the set of the $i$ for which $T_i$ is a seam. So $abs(J) >= 2$. @p6-lem-simplex-table can be applied to every vertex $v$ in place of $5$, with $s = abs(J without {v})$. So $s != 1$ for all $v$, and $abs(J) >= 3$.
  - $abs(J) = 5$. All five vertices have cost at least $4$.
  - $abs(J) = 4$. For the vertex $p in.not J$ we have $s = 4$ and $cost(p) >= 4$. As $z <= 5$, at least three of the $v in J$ have cost $0$, so the case (D) holds for them. This means that $mu = 1$ for all pairs that do not contain $v$. Every pair in $J$ avoids one of these three vertices. So all six pairs in $J$ have $mu = 1$, and by @p6-eq-simplex $cost(p) = 6$, a contradiction.
  - $abs(J) = 3$. The three $v in J$ have $s = 2$, so their costs are at least $1$. So the other two vertices $p$, $p'$, for which $s = 3$, have together costs of at most $2$. By the table each has cost $0$ or $1$, so (C) or (D) holds for $p$. As shown after @p6-lem-simplex-table, this gives at least two costs at the apex, which is the vertex $p'$. So $cost(p') >= 2$, a contradiction.

  So $z(P) <= 5$ is impossible.
]
