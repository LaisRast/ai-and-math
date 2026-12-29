#import "notation.typ": *

= The classification <p4-sec-classification>

== Polytopes without section and the decomposition theorem <p4-sec-main-theorems>

#theorem(name: [classification; for $d = 4$ @p2-cor-classification])[
  Let $d >= 4$. The elementary $d$-polytopes without section are exactly the elements of $BB_d$, that is,
  - the $d$-simplex,
  - the iterated pyramids $pyr^(d - 3)(K)$ over the $3$-polytopes $K$ that are not tetrahedra and have no triangular section, equivalently, whose graph is $4$-connected,
  - the iterated pyramids $pyr^(d - m + 1)(hyp(m))$ over the hypersimplices, $5 <= m <= d + 1$.
  In particular, $hyp(d + 1)$ is the only elementary $d$-polytope without section that is not a pyramid.
] <p4-thm-classification>

The last sentence holds because the simplex is a pyramid, and in the other two families only $pyr^0 (hyp(d + 1))$ is not one.

#proof[
  By @p4-lem-blocks (1) the elements of $BB_d$ are elementary and have no section. For the converse we use induction on $d$. The case $d = 4$ is @p2-cor-classification. Let $d >= 5$, suppose that the theorem holds in dimension $d - 1$, and let $P$ be an elementary $d$-polytope without section. By @p4-cor-bendings there is a sequence $P = P_0, P_1, ..., P_k$ of bendings such that all $P_i$ are elementary and have no section, and no facet of $P_k$ has a section. We show that $P_k in BB_d$. Then @p4-lem-back-step gives $P_(k - 1) in BB_d$, ...,
  $P_0 = P in BB_d$.

  The facets of $P_k$ are elementary (@p4-cor-faces) and have no section, so by induction they are in $BB_(d - 1)$. Suppose first that a facet of $P_k$ is a pyramid and not a simplex. Then $P_k$ satisfies the assumptions (i) to (iv) of @p4-sec-pyramid-facets, so it is a pyramid $a * C$ by @p4-prop-pyramid. The base $C$ is elementary and has no section (@p4-lem-pyramid), so $C in BB_(d - 1)$ and $P_k in BB_d$. Otherwise all facets of $P_k$ are simplices or elements of $BB_(d - 1)$ that are not pyramids. Since $d - 1 >= 4$, the latter
  are copies of $hyp(d)$. So $P_k$ is a simplex, or $P_k = hyp(d + 1)$ by @p4-prop-hypersimplex.
]

#theorem(name: [decomposition theorem; for $d = 4$ @p2-cor-decomposition])[
  Let $d >= 4$. A $d$-polytope is elementary if and only if it can be obtained from polytopes in $BB_d$ by repeated gluing along simplex facets with the vertex condition (@p4-def-gluing).
] <p4-thm-decomposition>

#proof[
  By @p4-thm-gluing (3) and @p4-lem-blocks (1), polytopes that are obtained in this way are elementary. Conversely let $P$ be elementary. If $P$ has no section, then $P in BB_d$ by @p4-thm-classification. If $P$ has a section, then the pieces are elementary by @p4-prop-additive and have fewer vertices than $P$, and $P$ is a gluing of them with the vertex condition by @p4-thm-gluing (1). Use induction on the number of vertices.
]

#remark[
  Paffenholz and Werner call it an interesting open problem to characterize all elementary polytopes [PW06], and Adiprasito, Burens and Nevo ask for which $d$-polytopes the toric number $g_k$ vanishes, $1 <= k <= d\/2$ [ABN18, Problem 1.1]. @p4-thm-decomposition is a recursive answer for $g_2$ and all $d >= 4$. For $d = 3$ every polytope is elementary.
] <p4-rem-problem>

#remark[
  The decomposition in @p4-thm-decomposition need not be unique: for $d = 4$ the pyramid over a cube has different decompositions @p2-rem-decomposition (4). In @p4-sec-uniqueness we show for all $d$ that the pieces are unique if one cuts only along sections with $m <= d - 1$ (@p4-thm-unique), and that without this restriction only the number of vertices is left as an additive invariant (@p4-thm-additive). For $d = 4$ this is shown in Part III.
] <p4-rem-unique>

#remark[
  _What the proof uses._ The induction starts with the theorem for $d = 4$ of Part II. Its proof uses bendings too, so that one can assume that no facet has a section, but then it goes another way: it shows that every edge lies in only three facets and uses the polar. The methods of @p4-sec-pyramid-facets and @p4-sec-hypersimplex-facets use $d >= 5$ in several places. For example, the facets of the vertex figure $P \/ e$ must have dimension at least $3$ for (D1). The incidence equations enter only through @p4-prop-bending. Polarity is not used in the induction step.
] <p4-rem-what-is-used>

== Polars <p4-sec-polars>

#corollary(name: [for $d = 4$ @p2-cor-S])[
  Let $P$ be an elementary $d$-polytope, $d >= 4$. Then $P$ is a simplex, or $P$ has a section, or its polar $P^*$ has a section.
] <p4-cor-polar>

The polar is also elementary, by @p4-thm-polar.

#proof[
  Let $P$ be not a simplex and without section. By @p4-thm-classification $P = pyr^j (B)$, where $B$ is a $3$-polytope $K$ or $hyp(m)$, $m >= 5$. The polar of a pyramid over $B$ is a pyramid over $B^*$. By @p4-lem-pyramid (2) it is enough to show that $B^*$ has a section. The polytope $B$ has a facet that is a simplex: for $hyp(m)$ this is $T_i$. For $K$ suppose that all $2$-faces have at least four vertices. Then $2 f_1 >= 4 f_2$, and since all vertices have at least four neighbours, $2 f_1 >= 4 f_0$. So $f_0 + f_2 <= f_1$, against Euler's formula. So $B^*$ has a simple
  vertex, and $B^*$ is not a simplex. By @p4-cor-no-section (2) it has a section.
]

== The graph, and two special classes <p4-sec-special-classes>

By @p4-cor-no-section an elementary $d$-polytope other than the simplex has no section if and only if its graph is $(d + 1)$-connected. So @p4-thm-classification says:

#corollary[
  Let $d >= 4$. The elementary $d$-polytopes with $(d + 1)$-connected graph are the elements of $BB_d$ other than the simplex. The only one among them that is not a pyramid is $hyp(d + 1)$.
] <p4-cor-graph>

A $d$-polytope is _$2$-simplicial_ if all its $2$-faces are triangles, and _$(d - 2)$-simple_ if every edge lies in exactly $d - 1$ facets. For $2$-simplicial polytopes $g_2 = f_1 - d f_0 + binom(d + 1, 2)$.

#definition(name: [for $d = 4$ @p2-def-edge-condition])[
  In @p4-def-gluing the _edge condition_ is: there is no edge $p q$ of $T_1$ such that $p q$ lies in exactly $d - 1$ facets of $Q_1$, $beta(p) beta(q)$ lies in exactly $d - 1$ facets of $Q_2$, and all $d - 2$ facets of $T_1$ that contain $p q$ are in $M$.
] <p4-def-edge-condition>

#corollary(name: [for $d = 4$ @p2-cor-two-simplicial])[
  Let $d >= 4$. The $2$-simplicial elementary $d$-polytopes are exactly the polytopes that can be obtained by repeated gluing with the edge condition from simplices, from the iterated pyramids $pyr^(d - 3)(K)$ over simplicial $3$-polytopes $K$ with $4$-connected graph, and from $pyr^(d - m + 1)(hyp(m))$, $5 <= m <= d + 1$.
] <p4-cor-two-simplicial>

#proof[
  _The edge condition implies the vertex condition._ If the vertex condition fails at $p$ and $q$ is another vertex of $T_1$, then the edges $p q$ and $beta(p) beta(q)$ lie in exactly $d - 1$ facets, because $p$ and $beta(p)$ are simple, and all facets of $T_1$ that contain $p q$ contain $p$, so they are in $M$.

  _A gluing $P$, with the vertex condition, of two elementary $2$-simplicial polytopes $Q_1$, $Q_2$ is $2$-simplicial if and only if the edge condition holds._ Let $Sigma$ be the section of $P$ formed by the identified vertices. By @p4-prop-cut (1) a $2$-face of $P$ without vertices on one of the two sides is a $2$-face of a piece, so a triangle. By @p4-lem-section (4) a $2$-face with vertices on both sides has a diagonal with both ends in $Sigma$, and by @p4-lem-section (3) for every pair in $Sigma$ that is not an edge of $P$ the smallest face that contains it is a $2$-face with vertices on both sides. So $P$ is $2$-simplicial
  if and only if all pairs in $Sigma$ are edges of $P$. Let $x y$ be such a pair. Let $n_k$ be the number of the facets of $Q_k$ other than $T_k$ that contain it; so $n_k >= d - 2$, since an edge lies in at least $d - 1$ facets. Let $m_(x y) <= d - 2$ be the number of the elements of $M$ that contain $x$ and $y$. By the definition of the gluing $x$ and $y$ lie in exactly $n_1 + n_2 - m_(x y)$ common facets of $P$. If $x y$ is an edge of $P$, this number is at least $d - 1$, and if it is a diagonal of a $2$-face, the number is $d - 2$ by @p4-cor-faces. So $x y$ is not an edge
  of $P$ if and only if $n_1 = n_2 = m_(x y) = d - 2$, that is, if and only if the edge condition fails at $x y$.

  _Conclusion._ The polytopes $hyp(m)$, $m >= 5$, are $2$-simplicial, and a pyramid over a polytope is $2$-simplicial if and only if the polytope is. So the elements of $BB_d$ that are $2$-simplicial are the ones in the statement, and polytopes obtained from them by gluing with the edge condition are $2$-simplicial and elementary. Conversely let $P$ be $2$-simplicial and elementary with a section. No $2$-face of $P$ is divided by the section. So the pieces are $2$-simplicial by @p4-prop-cut (1), and the edge condition holds. Use induction on the number of vertices, and @p4-thm-classification.
]

#corollary[
  Let $d >= 4$, and let $P$ be a $(d - 2)$-simple $d$-polytope that is neither a simplex nor $hyp(d + 1)$.
  + If $P$ is elementary, then $P$ has a section.
  + If the graph of $P$ is $(d + 1)$-connected, then $g_2(P) > 0$.
  The polytope $hyp(d + 1)$ is $2$-simplicial, $(d - 2)$-simple and elementary, and its graph is $(d + 1)$-connected.
] <p4-cor-two-simple>

#proof[
  (2) follows from (1) and @p4-cor-no-section. In $hyp(d + 1)$ the edge between $i k$ and $j k$ lies in the facets $T_k$ and $O_l$, $l != i, j, k$; these are $d - 1$ facets. The other statements on $hyp(d + 1)$ are in @p4-lem-blocks and @p4-sec-hypersimplex. For (1) suppose that $P$ is elementary, without section and not a simplex. By @p4-thm-classification, if $P$ is not $hyp(d + 1)$, then $P = c * B$ is a pyramid over a polytope $B$ of dimension $d - 1$ that is not a simplex and has no section. Let $x$ be a vertex of $B$. By @p4-cor-no-section (2) it is not simple in $B$. So it lies in at least
  $d$ facets of $B$, and the edge $c x$ of $P$ lies in at least $d$ facets of $P$. So $P$ is not $(d - 2)$-simple.
]
