#import "notation.typ": *

= Removal moves in all dimensions <p5-sec-prelim>

We use the notation of Part IV: sections and their pieces (@p4-def-section, @p4-prop-cut), gluings and the vertex condition (@p4-def-gluing, @p4-thm-gluing), the iterated pyramids $E * B$ with the set $E$ of apexes, the hypersimplex $hyp(m)$ with its facets $T_i$, $O_i$ and its vertices $i l$ (@p4-sec-hypersimplex), and the set $BB_d$ of the building blocks, which are the elementary $d$-polytopes without section (@p4-thm-classification, @p4-lem-blocks). For a set $X$ of vertices $cl(X)$ is the smallest face that contains $X$, $N(v)$ is the set of the neighbours of the vertex $v$, and $N[v] = N(v) union {v}$. A vertex is _simple_ if it lies in exactly $d$ facets; then it has $d$ neighbours, each of them is missed by exactly one of the $d$ facets, and any two of these facets share a ridge.

== Sections: two additions <p5-sec-sections>

Let $Sigma$ be a section of the $d$-polytope $P$, $d >= 3$, with the pieces $Q_1$, $Q_2$. Let $M(Sigma)$ be the set of the ridges of $conv Sigma$ that are not faces of $P$, and $m = m(Sigma)$ their number. By @p4-prop-cut (3) _a facet $G$ of $P$ has vertices strictly on both sides of $Sigma$ if and only if $G inter conv Sigma$ is a ridge of $conv Sigma$ in $M(Sigma)$_; then it is called _cut_. A cut facet has $d - 1$ vertices in $Sigma$ and at least one on each side. So _a facet that is a simplex is never cut._ Counting vertices and facets gives
$ f_0(Q_1) + f_0(Q_2) = f_0(P) + d , quad quad f_(d - 1)(Q_1) + f_(d - 1)(Q_2) = f_(d - 1)(P) + 2 + m , $ <p5-eq-counts>
and therefore
$ lambda(P) = lambda(Q_1) + lambda(Q_2) + d - m . $ <p5-eq-lambda-additive>

If $FF$ is a set of pairwise non-crossing sections of $P$, then the facets $conv Sigma$, $Sigma in FF$, of a piece of $P$ at $FF$ (@p4-lem-tree) are called its _seams_. A piece with exactly one seam $conv Sigma$ is a _leaf_; it is one of the two pieces of $P$ at $Sigma$.

#lemma(name: "pieces without section")[
  Let $P$ be a $d$-polytope with a section, $d >= 3$, and let $B$ be a polytope with the fewest vertices among all pieces of all sections of $P$. Then $B$ has no section.
] <p5-lem-smallest>

#proof[
  Let $B$ be a piece at $Sigma$ and $Q$ the other one. Suppose that $Sigma'$ is a section of $B$. The simplex $conv Sigma$ is a facet of $B$, so it is not cut by $Sigma'$, and there is a piece $B''$ of $B$ at $Sigma'$ that does not contain $conv Sigma$. By @p4-lem-sections-of-pieces (1) $Sigma'$ is a section of $P$. We have $P inter aff Sigma' = conv Sigma' subset B$. So $aff Sigma'$ does not meet the interior of $Q$, and $Q$ lies on
  the side of $aff Sigma'$ that contains $Sigma without Sigma'$, which is not empty. So $B''$ is a piece of $P$ at $Sigma'$. It has fewer vertices than $B$, a contradiction.
]

== Removal moves <p5-sec-moves>

For $d = 4$ the removal moves were defined in Part II (@p2-thm-move). The definition works for all $d$. Let $P$ be a $d$-polytope, $d >= 3$, that is not a simplex.

#definition[
  The _removal move of type_ I at a simple vertex $v$ of $P$ replaces $P$ by $conv(vert P without {v})$; let $q$ be the number of the simplices among the $d$ facets at $v$. The _removal move of type_ II at a facet $T$ of $P$ that is a simplex is the move of type I at the vertex $T$ of $P^*$, followed by polarity; so $q$ is the number of the vertices of $T$ that are simple in $P$.
  A move with $q = 0$ is a _flip_. A _light element_ of $P$ is a simple vertex or a facet that is a simplex.
] <p5-def-moves>

Moves of type II are operations on combinatorial types. If $v$ is a simple vertex of $P$, then $N(v)$ is a section (@p4-cor-no-section (2)). One side of it is ${v}$, and the pieces are the simplex $conv N[v]$ and $conv(vert P without {v})$. So by @p4-prop-cut the move of type I does the following to the facets. It deletes the $q$ simplices among the facets at $v$, it deletes $v$ from the other facets at $v$, and it adds one facet, the simplex on $N(v)$. All other facets are kept. Dually,
$ #block(width: 78%)[#align(center)[a move of type II at $T$ deletes the facet $T$ and the $q$ vertices of $T$ that are simple in $P$, and it adds one vertex $w$, which lies in exactly the $d$ facets of $P$ adjacent to $T$.]] $ <p5-eq-type-two>
In both cases $f_0 + f_(d - 1)$, and so $lambda(P)$, drops by $q$. By @p5-eq-lambda-additive this means
$ m(N(v)) = d - q . $ <p5-eq-m-q>
More precisely, let $F_i$ be the facet at $v$ that does not contain the neighbour $n_i$. _It is a simplex if and only if the ridge $N(v) without {n_i}$ of $conv N(v)$ is a face of $P$._ Indeed, if the ridge is a face, then $F_i$ is not cut, so it has no vertices outside $N[v]$; and if $F_i$ is a simplex, its subsets are faces.

#lemma[
  Let $P'$ be the result of a removal move of $P$. Then $P$ is elementary if and only if $P'$ is.
] <p5-lem-move-elementary>

#proof[
  For type I use that $g_2$ is additive for the section $N(v)$ (@p4-prop-additive) and vanishes for the simplex. For type II use in addition that a polytope is elementary if and only if its polar is (@p4-thm-polar).
]

#lemma(name: "moves of pyramids")[
  Let $B$ be an $n$-polytope, $n >= 3$, that is not a simplex, and $E$ a finite set. If $B'$ is the result of a removal move of $B$ at a simple vertex $v$, or at a simplex facet $T$, then $E * B'$ is the result of the removal move of $E * B$ of the same type at $v$, or at $E * T$, with the same $q$.
] <p5-lem-moves-pyramids>

#proof[
  The facets of $E * B$ at $v$ are the $n$ facets $E * F$, for the facets $F in.rev v$ of $B$, and the $abs(E)$ facets $(E without {x}) * B$. So $v$ is simple in $E * B$. The facets of the second kind are not simplices, and $E * F$ is a simplex if and only if $F$ is. The convex hull of the vertices other than $v$ is $E * B'$. The statement on $T$ is the polar one, because $(E * B)^*$ is an iterated pyramid over $B^*$, and the facet $E * T$ corresponds to the vertex $T$ of $B^*$.
]

#lemma(name: "moves of the hypersimplices")[
  Let $m >= 5$. Starting from $hyp(m)$, removal moves of type II at the facets $T_1, T_2, ..., T_(m - 1)$ and then at $O_m$ are possible, one after the other, with $q = 0, 1, ..., m - 2$ and $q = m - 1$. The result is the simplex. All the time $T_m$ is a facet, and none of the facets that are used shares a ridge with $T_m$.
] <p5-lem-moves-hyp>

#proof[
  We work in the hyperplane $sum_i x_i = 2$ of $bb(R)^m$; so $d = m - 1$. We claim that after the moves at $T_1, ..., T_k$, $0 <= k <= m - 1$, the polytope has the type of
  $ D_k = {x : sum_i x_i = 2, x_i >= 0 "for all" i, x_i <= 1 "for" i > k} , $
  whose vertices are $2 vb(e)_1, ..., 2 vb(e)_k$ and the $vb(e)_i + vb(e)_l$ with $i != l$ and $l > k$. For $k = 0$ this holds. Let $k <= m - 2$ and suppose that it holds for $k$. The facet $T_(k + 1)$ of $D_k$, given by $x_(k + 1) = 1$, has the vertices $vb(e)_(k + 1) + vb(e)_l$, $l != k + 1$. So it is a simplex. Its ridges lie in the facets $O_l$, $l != k + 1$, and these are the
  facets adjacent to it. The vertex $vb(e)_(k + 1) + vb(e)_l$ lies in $T_(k + 1)$ and in the $m - 2$ facets $O_i$, $i != l, k + 1$; for $l > k + 1$ it also lies in $T_l$. So it is simple if and only if $l <= k$, and $q = k$. By @p5-eq-type-two the move deletes $T_(k + 1)$ and the vertices $vb(e)_(k + 1) + vb(e)_l$, $l <= k$, and adds a vertex that lies in exactly the facets $O_l$, $l != k + 1$. These are the
  incidences of $D_(k + 1)$ with the new vertex $2 vb(e)_(k + 1)$. This proves the claim.

  The polytope $D_(m - 1)$ has the facets $O_1, ..., O_m$, $T_m$ and the vertices $2 vb(e)_i$, $vb(e)_i + vb(e)_m$ for $i < m$. The facet $O_m$ is the simplex on the $2 vb(e)_i$. The facets adjacent to it are $O_1, ..., O_(m - 1)$. The vertex $2 vb(e)_i$ lies in $O_m$ and in the $O_l$, $l != i, m$; so all $m - 1$ vertices of $O_m$ are simple. The move at $O_m$ leaves the $m - 1$ vertices $vb(e)_i + vb(e)_m$ and adds $w$. An $(m - 1)$-polytope with $m$ vertices is a simplex.

  In $D_k$ the facets $T_(k + 1)$ and $T_m$ have only the vertex $vb(e)_(k + 1) + vb(e)_m$ in common, and $O_m inter T_m = emptyset$. A ridge has at least $m - 2 >= 3$ vertices.
]

The last move is a move of combinatorial types: in the coordinates of the proof the common point $2 vb(e)_m$ of the hyperplanes of $O_1, ..., O_(m - 1)$ is not beyond $O_m$, and one needs a projective transformation.

== Steps on a 3-polytope with a marked triangle <p5-sec-steps>

Let $K$ be a $3$-polytope other than the tetrahedron. In Part II the removal moves of $K$ are called _steps_. Let $tau$ be a triangular face of $K$. Recall that a step is _$tau$-far_ if it removes a vertex $v in.not tau$, or a triangle $tau' != tau$ that shares no edge with $tau$; then $tau$ is again a face afterwards. By the rooted Steinitz lemma (@p2-lem-rooted) one reaches from $K$, by $tau$-far flips, a $3$-polytope that has a $tau$-far step with $q >= 1$, and finitely many $tau$-far steps lead from $K$ to a tetrahedron with the face $tau$.

By Euler's formula
$ sum_v (4 - deg v) + sum_R (4 - f_0(R)) = 8 , $ <p5-eq-euler>
where the sums are over the vertices and the faces of $K$. So $K$ has a vertex of degree $3$ or a triangular face. If it has no triangular face, then $K^*$ has one, and the lemma can be applied to $K^*$. So _every $3$-polytope is reduced to the tetrahedron by removal moves, and every $3$-polytope other than the
tetrahedron is transformed by flips into one that has a move with $q >= 1$._ This is the classical method of Steinitz [SR34], [Grü03, §13.1], [Zie95, Lecture 4].

#lemma[
  Let $K$ be a $3$-polytope other than the tetrahedron, $tau$ a triangular face of $K$ and $E$ a set of $d - 3$ new points, $d >= 4$. A $tau$-far step on $K$ is a removal move of $E * K$ with the same $q$, at a vertex $v in.not E * tau$ or at a facet $E * tau'$ that shares no ridge with $E * tau$. The result is $E * K'$ with the result $K'$ of the step.
] <p5-lem-far-steps>

#proof[
  This is @p5-lem-moves-pyramids. The facets $E * tau$ and $E * tau'$ share a ridge if and only if $tau$ and $tau'$ share an edge.
]
