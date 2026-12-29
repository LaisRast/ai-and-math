#import "notation.typ": *

= The full symmetry group <p5-sec-full-symmetry>

Throughout this section $d >= 4$, unless something else is said.

#theorem[
  Let $P$ be an elementary $d$-polytope, $d >= 4$. Then $P$ has a realization in which every automorphism of its face lattice is induced by an isometry.
] <p5-thm-full-symmetry>

For $d = 3$ this is a theorem of Mani, which we use.

#known("Theorem", [Mani [Man71]])[
  Every $3$-polytope $K$ has a realization in which every automorphism of its face lattice is induced by an isometry.
] <p5-thm-mani>

We did not consult the original article. The theorem follows from the version of the theorem of Koebe, Andreev and Thurston in [Zie07, Thm 1.3]: $K$ has a realization whose edges are all tangent to the unit sphere and for which the barycentre of the points of tangency is the centre of the sphere, and this realization is unique up to orthogonal maps. If one permutes the labels of its vertices by an automorphism of the face lattice, one obtains again a realization of $K$ with these properties. So there is an orthogonal map that induces the automorphism.

The proof for $d >= 4$ is by induction. By @p5-cor-tree it is enough to find an $Aut(P)$-invariant set of pairwise non-crossing sections for which all pieces are smaller than $P$. Such a set does not always exist, for example if $P$ has no section, and the main work is to show what happens then (@p5-thm-symmetry-reduction). We begin with the polytopes that are not cut.

#lemma[
  Let $P$ be a simplex, a hypersimplex $hyp(d + 1)$ or the polar of one. Then $P$ has a realization in which all automorphisms are induced by isometries. The same holds for $P = E * B$ with $E != emptyset$ if $B$ is a polygon, a $3$-polytope, or a polytope of dimension at least $4$ that has such a realization and is not a pyramid.
] <p5-lem-symmetric-blocks>

#proof[
  For the simplex this is clear. The simplex facets of $hyp(d + 1)$ are $T_1, ..., T_(d + 1)$. An automorphism permutes them, and it is determined by this permutation, because the vertex $i l$ is $T_i inter T_l$. So the permutations of the coordinates realize all automorphisms. If a realization of $P$ is symmetric, then the barycentre of the vertices is fixed by the group, and the polar with respect to this point is a symmetric realization of $P^*$.

  Let $P = E * B$. We may assume that $P$ is not a simplex, and that $E$ is the set of all apexes of $P$: otherwise we add the apexes of $B$ to $E$, and then $B$ is a polygon or a $3$-polytope that is not a pyramid. So $Aut(P) = Sym(E) times Aut(B)$. The polytope $B$ has a realization with all its automorphisms: for a polygon a regular one, for a $3$-polytope by @p5-thm-mani. The group $Sym(E) times Aut(B)$ acts linearly on $bb(R)^E plus.o bb(R)^(dim B + 1)$ and maps the cone over $E * B$ to itself. So the class of $E * B$ is fixed, and @p5-lem-fixed applies.
]

#remark[
  Suppose that all $2$-faces of $P$ are triangles, for example that $P$ is stacked. Then no two sections cross (@p4-lem-crossing (1)), the set of all sections is invariant, and the pieces have no section, so they are in $BB_d$. So in this case @p5-thm-full-symmetry follows directly from @p5-cor-tree and @p5-lem-symmetric-blocks.
] <p5-rem-triangular>

Recall that $lambda(P) = lambda(Q_1) + lambda(Q_2) + d - m(Sigma)$ for the pieces at a section @p5-eq-lambda-additive, and that $lambda >= 0$ with equality only for the simplex. We say that a section $Sigma$ is _of flip kind_ if $m(Sigma) = d$ and one of the two pieces is a simplex. Then the vertex $w$ of this piece outside $Sigma$ is simple, and $Sigma = N(w)$.

#lemma[
  Let $P$ be a $d$-polytope, $d >= 3$, and $FF != emptyset$ a set of pairwise non-crossing sections of $P$, none of which is of flip kind. Then $lambda(B) < lambda(P)$ for every piece $B$ of $P$ at $FF$.
] <p5-lem-lambda-pieces>

#proof[
  The tree of the pieces has a leaf $L != B$. Let $Sigma in FF$ be its seam. Then $L$ is one of the two pieces of $P$ at $Sigma$. Let $Q$ be the other one, so $B$ is a piece of $Q$ or $B = Q$. Since $Sigma$ is not of flip kind, $m(Sigma) < d$ or $lambda(L) > 0$. So $lambda(B) <= lambda(Q) < lambda(P)$ by @p5-eq-lambda-additive.
]

Recall also that for a simple vertex $v$ of a polytope that is not a simplex $m(N(v)) = d - q$, where $q$ is the number of the facets at $v$ that are simplices @p5-eq-m-q.
We shall often show that a vertex is simple in the following way.

#lemma[
  Let $J$ be a $d$-polytope whose vertices are vertices of the $d$-polytope $P$, and let $u$ be a vertex of $J$. If every facet of $J$ that contains $u$ lies in a facet of $P$, then $P$ and $J$ coincide near $u$. So the facets of $P$ at $u$ correspond to those of $J$ at $u$ and span the same hyperplanes.
] <p5-lem-local>

#proof[
  The hyperplanes of the facets of $J$ at $u$ support $P$. So near $u$ the polytope $P$ is contained in $J$.
]

== Two crossing sections <p5-sec-two-crossing>

We use the description of crossing sections in @p4-lem-crossing. Let $Sigma$ separate the elements $x$, $y$ of $Sigma'$, that is, let $x$ and $y$ lie strictly on different sides of $aff Sigma$. Then $R = cl(x, y)$ is a $2$-face, $Sigma' inter R = {x, y}$, $Sigma inter R = {u, v}$, and $Sigma'$ separates $u$ and $v$. The quotient $P \/ R$ is a simplex. Let $Theta_1, ..., Theta_(d - 2)$ be the $3$-faces that contain $R$, and $G_i$ the facet that contains $R$ and not $Theta_i$; these are all facets that contain $R$. Then
$ Sigma' = {x, y, a_1, ..., a_(d - 2)} , quad Sigma = {u, v, c_1, ..., c_(d - 2)} , quad a_i, c_i in Theta_i without R , quad a_i, c_i in.not G_i . $ <p5-eq-crossing-pair>
Moreover $Sigma' without {a_i} in M(Sigma')$ and $Sigma without {c_i} in M(Sigma)$. So two crossing sections have $m >= d - 2$. Recall that an element of $M(Sigma)$ lies in exactly one facet of $P$ (@p4-prop-cut (3)).

#lemma[
  Let $P$ be a $d$-polytope, $d >= 3$, and let $Sigma$, $Sigma'$ be crossing sections. Let $E$, $E'$ be the parts of $Sigma'$ strictly on the two sides of $Sigma$, $F$, $F'$ the parts of $Sigma$ strictly on the two sides of $Sigma'$, and $D = Sigma inter Sigma'$.
  + $Sigma' = E union E' union D$ and $Sigma = F union F' union D$. After exchanging $F$ and $F'$ if necessary, there is a bijection $alpha : Sigma' without D -> Sigma without D$ with $alpha(E) = F'$ and $alpha(E') = F$ such that $cl(p, q) inter Sigma = {alpha(p), alpha(q)}$ for all $p in E$, $q in E'$.
  + If $abs(E), abs(E') >= 2$, then $P^*$ has a section with $m <= abs(D) <= d - 4$.
  + If $E = {u}$ and $abs(E') >= 2$, then $u$ is a simple vertex and $Sigma = N(u)$, or $P^*$ has a section with $m <= d - 1$.
] <p5-lem-two-crossing>

#proof[
  (1) The elements of $Sigma'$ in $aff Sigma$ are in $Sigma$ (@p4-lem-section (1)). For $p in E$, $q in E'$ let $phi(p, q) = cl(p, q) inter Sigma$. By the facts above this is a pair with one element in $F$ and one in $F'$, and $cl(p, q)$ is the $2$-face spanned by this pair, too. The situation is symmetric in $Sigma$ and $Sigma'$. So $phi$ is a bijection from the pairs in $E times E'$ to those in $F times F'$, and $abs(E) abs(E') = abs(F) abs(F')$, $abs(E) + abs(E') = d - abs(D) = abs(F) + abs(F')$.

  _$phi$ maps pairs with a common element to pairs with a common element._ Let $(u, v) in E times E'$ and $phi(u, v) = {x, y}$. We use @p5-eq-crossing-pair for $R = cl(u, v)$ with the roles of $Sigma$ and $Sigma'$ exchanged, so $Sigma' = {u, v} union {c_i}$ and $Sigma = {x, y} union {a_i}$. As $Theta_i inter Theta_j = R$ for $i != j$, we have $Sigma inter Theta_i = {x, y, a_i}$. So if $c_i in D$, then $c_i = a_i$. Let $c_i in E$. Then $cl(c_i, v) subset Theta_i$, so $phi(c_i, v) subset {x, y, a_i}$. It is not ${x, y}$, because $c_i in.not cl(x, y) = R$. So $phi(c_i, v)$ contains $a_i$ and one of $x$, $y$. The case $c_i in E'$ is the same.

  Regard $E times E'$ and $F times F'$ as graphs in which two pairs with a common element are joined. Both are regular of degree $d - abs(D) - 2$ and have the same number of vertices. So $phi$ is an isomorphism. The maximal cliques with at least two elements are the sets ${p} times E'$ and $E times {q}$, as far as they have at least two elements. Two of them are of the same kind if and only if they are equal or disjoint. Let first $abs(E), abs(E') >= 2$. So after exchanging $F$ and $F'$ if necessary, $phi$ maps the sets ${p} times E'$ to the sets with a fixed element in $F'$, and the sets $E times {q}$ to those with a fixed element in $F$. This gives $alpha$. If $abs(E) = 1$, say $E = {p}$, and $abs(E') >= 2$, then $E times E'$ is a clique, so one of $F$, $F'$ has only one element. We call it $F' = {alpha(p)}$, and for $q in E'$ let $alpha(q)$ be the other element of $phi(p, q)$. The case $abs(E') = 1$ is the same, and for $abs(E) = abs(E') = 1$ there is nothing to show. In the notation above we have moreover
  $ alpha(c_i) = a_i quad "for all" c_i in.not D , $ <p5-eq-alpha>
  since for $c_i in E$ the pair $phi(c_i, v) = {alpha(c_i), alpha(v)}$ contains $a_i$, and $alpha(v) in {x, y}$; similarly for $c_i in E'$.

  _The facets $G_c$._ Put $alpha(c) = c$ for $c in D$. Let $c in Sigma'$ be such that there is a pair $(u, v) in E times E'$ with $u, v != c$. So $c = c_i$ for some $i$ in the notation above. By @p5-eq-crossing-pair and @p5-eq-alpha the facet $G_i$ contains all elements of $Sigma union Sigma'$ except $c$ and $alpha(c)$. As $Sigma without {alpha(c)} in M(Sigma)$, it is the only facet that contains $Sigma without {alpha(c)}$. So it does not depend on $u$, $v$, and we call it $G_c$. For $(p, q) in E times E'$ the facets that contain $cl(p, q)$ are the $G_c$ with $c != p, q$, and $cl(p, q)$ is their intersection.

  (2) Now $G_c$ exists for all $c in Sigma'$. We show that these $d$ facets are a section of $P^*$. Let $u != u_1$ in $E$ and $v != v_1$ in $E'$. A common vertex of all $G_c$ lies in the two different $2$-faces $cl(u, v)$ and $cl(u, v_1)$. Both contain $u$ and $alpha(u)$, so they meet in the edge $u alpha(u)$. In the same way the vertex lies in the edge $u_1 alpha(u_1)$. These two edges are disjoint, a contradiction. But all $G_c$ with $c != c_0$ contain $c_0$ and $alpha(c_0)$. So the $G_c$ are a section of $P^*$. If $c_0 in.not D$, then the $G_c$ with $c != c_0$ have at least two common vertices. So the smallest face of $P^*$ that contains these $d - 1$ vertices of $P^*$ has dimension at most $d - 2$, and by @p4-lem-section (3) it is
  the simplex spanned by them. So $m <= abs(D)$, and $abs(D) = d - abs(E) - abs(E') <= d - 4$.

  (3) $G_c$ exists for all $c != u$. Let $x = alpha(u)$. As in (2) the intersection of the $G_c$ with $c != u$ is contained in an edge $u x$; since all of them contain $u$ and $x$, it is this edge. Let $H$ be a facet that contains $Sigma without {x}$. It does not contain $x$.

  Suppose that $u in.not H$. Then the $d$ facets $G_c$, $c != u$, and $H$ have no common vertex. The facets without $G_(c_0)$ have the common vertex $alpha(c_0) in Sigma without {x}$. The facets without $H$ have the edge $u x$ in common. So these facets are a section of $P^*$, and as in (2) the $G_c$ form a face of $P^*$. So $m <= d - 1$.

  Suppose that $u in H$. The set $J = conv(Sigma union {u})$ is a $d$-simplex, since $u in.not aff Sigma$. Its facets at $u$ are spanned by $(Sigma without {x}) union {u} subset H$ and by $(Sigma without {alpha(c)}) union {u} subset G_c$ for $c in Sigma'$, $c != u$. By @p5-lem-local $u$ is a simple vertex of $P$ with the neighbours $Sigma$.
]

If $abs(E) = abs(E') = 1$, then $abs(D) = d - 2$. This case is described by the next lemma.

#lemma[
  Let $P$ be a $d$-polytope, $d >= 3$, and let $Sigma' = A union {x, y}$ and $Sigma = A union {u, v}$ be crossing sections with $abs(A) = d - 2$. For $p in {x, y}$ and $q in {u, v}$ let $W_(p q) = A union {p, q}$, and let $J = conv(A union {x, y, u, v})$.
  + $J$ is the $(d - 2)$-fold pyramid with the set $A$ of apexes over the quadrilateral with the vertices $x, u, y, v$ in this cyclic order. Its facets are the $W_(p q)$ and the sets $(A without {a}) union {x, y, u, v}$, and each of the latter lies in a facet $G_a$ of $P$ with $a in.not G_a$.
  + Each $W_(p q)$ is a section of $P$ or lies in a facet of $P$. If it is a section, then it crosses neither $Sigma$ nor $Sigma'$. Let $U$ be the side of $W_(p q)$ that contains none of the four points $x, y, u, v$. Then $U$ is contained in the side of $Sigma'$ that contains $q$, without $q$, and in the side of $Sigma$ that contains $p$, without $p$.
] <p5-lem-quadrilateral>

#proof[
  (1) follows from @p5-eq-crossing-pair with $a_i = c_i$. (2) The subsets of $W_(p q)$ with $d - 1$ elements are contained in $Sigma$, in $Sigma'$ or in one of the $G_a$, so they lie in facets. Let $W_(p q)$ be a section. Since $W_(p q)$ is a facet of $J$, all vertices of $J$ outside $W_(p q)$ are strictly on one side of it. So it does not cross $Sigma$ and $Sigma'$. Let $U'$ be the side of $Sigma'$ that does not contain $q$. It is connected in the graph of $P$ (@p4-prop-cut (2)) and does not meet $W_(p q) subset Sigma' union {q}$. It contains one of the points $u$, $v$. So it lies on the side of $W_(p q)$ other than $U$, and the element of $Sigma'$ outside $W_(p q)$ does, too. This proves the first inclusion. The second one is
  symmetric.
]

== Sections with $m <= d - 2$ <p5-sec-small-m>

Crossing sections with $m <= d - 2$ are described completely by @p4-prop-small-m. This gives invariant sets of sections.

#proposition[
  Let $P$ be a $d$-polytope, $d >= 3$, and let $FF_0$ be the set of the sections of $P$ with $m <= d - 2$ that are crossed by no section with $m <= d - 2$. Then $FF_0$ is invariant under $Aut(P)$, and its members do not cross each other. If a piece $Z$ of $P$ at $FF_0$ has a section $Sigma$ with $m(Sigma) <= d - 2$, where $m$ is computed in $P$, then $Z = A * conv X$ is a $(d - 2)$-fold pyramid over a polygon $conv X$ with at least four vertices, and all sections of $Z$ are crossed by other sections of $Z$.
] <p5-prop-uncrossed>

#proof[
  The first statement is clear, because $m$ and crossing depend only on the face lattice. Let $Z$ and $Sigma$ be as in the second one. By @p4-lem-sections-of-pieces (1), applied repeatedly, $Sigma$ is a section of $P$. It is not in $FF_0$, because the members of $FF_0$ in $Z$ are seams of $Z$. So some section $Sigma'$ with $m(Sigma') <= d - 2$ crosses it. By @p4-prop-small-m (1) there are a $2$-face $R$ with crossing diagonals $x y$, $u v$ and a set $A$ with $d - 2$ elements such that $Sigma' = {x, y} union A$, $Sigma = {u, v} union A$, and ${z} union A$ is a face of $P$ for $z = x, y, u, v$. Let $X$ be the set of all vertices $z$ of $R$ for which ${z} union A$ is a face. By
  @p4-lem-crossing (2) the hypotheses of @p4-prop-small-m (2) hold. So $J = conv(X union A) = A * conv X$ is the piece of $P$ at a set $cal(W) subset FF_0$ of sections whose convex hulls are facets of $J$, and all other facets of $J$ lie in $partial P$.

  The sections of $J$ are the sets $A union {r, s}$ for the diagonals $r s$ of the polygon $conv X$. Indeed, a section separates the graph of $J$ (@p4-prop-cut (2)), so it contains all apexes and two vertices that separate the polygon. Each of them has $m <= d - 2$, because the $d - 2$ ridges $(A without {a}) union {r, s}$ are the only ones that can be in $M$, and each is crossed by a set of the same form. So none of them is in $FF_0$. A member of $FF_0 without cal(W)$ crosses no member of $cal(W)$, so it is a section of exactly one piece at $cal(W)$, and this piece is not $J$. So $J$ is also a piece at $FF_0$. We have $Sigma subset vert Z$ and $Sigma subset vert J$. Suppose that $Z != J$. Then a member $Sigma_0$ of $FF_0$ has $Z$ and $J$ on different sides, so $Sigma subset Z inter J subset aff Sigma_0$. Hence $Sigma = Sigma_0 in FF_0$, a contradiction. So $Z = J$.
]

== Polytopes with only sections of flip kind <p5-sec-flip-kind>

#theorem(name: [for $d = 4$ @p2-thm-flip-only])[
  Let $P$ be an elementary $d$-polytope, $d >= 4$, all of whose sections are of flip kind. Then $P$ is a simplex, a pyramid, $hyp(d + 1)$ or $hyp(d + 1)^*$.
] <p5-thm-flip-kind>

The hypothesis is satisfied if $P$ has no section. The proof is that of @p2-thm-flip-only, written for all $d$.

#proof[
  If $P$ has no section, it is in $BB_d$, and the statement holds. Otherwise let $FF$ be a maximal set of pairwise non-crossing sections. Its members are sections $N(w)$, $w in I$, for a set $I$ of simple vertices. For each of them one piece is the simplex $conv N[w]$. The other one is not a simplex, by the vertex condition and since $m = d$. So the tree of the pieces is a star with a centre $B_0$ and the leaves $conv N[w]$. By @p4-lem-tree (2) $B_0$ has no section, so $B_0 in BB_d$. As $m = d$, every ridge $tau$ of a seam is contained in exactly one facet of $P$, and this facet has vertices on both sides of the seam.

  _$B_0 = E * B$ with $E != emptyset$, where $B$ is not a simplex._ Then $B$ is a $3$-polytope or a hypersimplex, and it is not a pyramid. The seams are of the form $E * tau$ with simplex facets $tau$ of $B$. Let $e in E$. The facet $(E without {e}) * B$ of $B_0$ is not a simplex, so it is no seam and lies in a facet $F$ of $P$. It contains the ridge $(E without {e}) * tau$ of each seam. So $F$ contains all $w in I$. It does not contain $e$. So $P$ is a pyramid with the apex $e$.

  _$B_0$ is a simplex_ with the vertices $0, ..., d$. Let $T_i$ be the facet opposite to $i$, let $J$ be the set of the $i$ for which $T_i$ is a seam, and $w_i$ the vertex of the leaf at $T_i$. If $j in.not J$, then the facet of $P$ that contains $T_j$ contains the ridges $T_i inter T_j$, $i in J$, so all $w_i$. So it contains all vertices except $j$, and $P$ is a pyramid.
  Let all $T_i$ be seams, and let $F$ be a facet of $P$. It has a $(d - 1)$-dimensional part in some leaf, say $(T_i inter T_j) union {w_i}$, and it contains $w_j$ since $T_i inter T_j$ is also a ridge of $T_j$. If $F$ contained $i$ or $j$, it would contain a section. So $F inter B_0 = T_i inter T_j$. If $w_l in F$ for some $l != i, j$, then $F$ contains a ridge $T_l inter T_k$ of $B_0$, which is different from $T_i inter T_j$, a contradiction. So the facets of $P$ are the sets $(T_i inter T_j) union {w_i, w_j}$, $i != j$. In $hyp(d + 1)$, with the indices $0, ..., d$, the vertex $i j$ lies in exactly the facets $T_i$, $T_j$ and $O_k$, $k != i, j$. So $w_i |-> T_i$, $k |-> O_k$ is an isomorphism of $P$ with $hyp(d + 1)^*$.

  _$B_0 = hyp(d + 1)$._ Let $T_i$ be a seam and $j != i$. The vertex $i j$ lies in the facets $T_i$, $T_j$ and $O_k$, $k != i, j$, of $B_0$. The facets of the leaf at $T_i$ that contain $i j$, other than the seam, meet $T_i$ in the ridges $T_i inter O_k$, $k != i, j$. So they are united with the $O_k$. If $T_j$ is a seam as well, then $i j$ lies in only $d - 1$ facets of $P$, which is impossible. If $T_j$ is not a seam, then it is a facet of $P$, because no ridge of $T_j$ is a ridge of another $T_l$. So $i j$ is a simple vertex of $P$ in a facet that is a simplex. By @p5-eq-m-q $m(N(i j)) <= d - 1$. So this section is not of flip kind, a contradiction.
]

== The reduction <p5-sec-symmetry-reduction>

#theorem[
  Let $P$ be an elementary $d$-polytope, $d >= 4$. Then at least one of the following holds.
  + $P$ is a simplex, a pyramid, $hyp(d + 1)$ or $hyp(d + 1)^*$.
  + $P$ or $P^*$ has a non-empty set of pairwise non-crossing sections that is invariant under $Aut(P) = Aut(P^*)$ and contains no section of flip kind.
  + $P$ has an $Aut(P)$-orbit $cal(E)$ of edges that satisfies the hypotheses of @p5-prop-splitting for $G = Aut(P)$.
] <p5-thm-symmetry-reduction>

We do not know an example in which only (3) holds (see @p5-comp-reduction).

#proof[
  Suppose that (1) and (2) do not hold. Then they do not hold for $P^*$ either, which is elementary. So what we prove for $P$ in Steps 1 and 2 holds for $P^*$, too.

  *Step 1.* _$P$ and $P^*$ have no section with $m <= d - 2$._ Suppose that $P$ has one. The set $FF_0$ of @p5-prop-uncrossed is empty, because (2) does not hold. So $P$ is its only piece, and $P$ is a pyramid, a contradiction.

  By @p5-eq-m-q _every simple vertex lies in at most one facet that is a simplex_, and by polarity _every facet that is a simplex contains at most one simple vertex._ Let $cal(N)(P)$ be the set of the simple vertices that lie in exactly one simplex facet. These are the simple vertices $v$ with $m(N(v)) = d - 1$.

  *Step 2.* _If $P$ has a section with $m = d - 1$, then $cal(N)(P) != emptyset$._ The sections with $m = d - 1$ that are crossed by no section with $m = d - 1$ form an invariant set of pairwise non-crossing sections. As (2) does not hold, it is empty. Among all sections with $m = d - 1$ and their sides choose $Sigma'$ and a side $U$ of it such that $U$ has as few vertices as possible. Let $Sigma$ be a section with $m = d - 1$ that crosses $Sigma'$. We use @p5-eq-crossing-pair with $A = {a_1, ..., a_(d - 2)}$ and $C = {c_1, ..., c_(d - 2)}$. As the $Sigma' without {a_i}$ are in $M(Sigma')$ and $m(Sigma') = d - 1$, exactly one of $A union {x}$ and $A union {y}$ is a face of $P$; the same holds for $C union {u}$ and $C union {v}$. We choose the names such that $A union {x}$ and $C union {u}$ are
  faces. One of $u$, $v$ is in $U$.

  _Case 1: $A = C$._ We use @p5-lem-quadrilateral. The ridges $A union {x}$ and $A union {u}$ of $conv W_(x u)$ are faces of $P$. So $W_(x u)$ is not a section, by Step 1, and it lies in a facet $T$ of $P$. All ridges of the simplex $conv W_(x u)$ lie in facets of $P$ other than $T$, or are faces of $P$. So their hyperplanes in $aff T$ support $T$, and $T = conv W_(x u)$ is a simplex.

  Let $v in U$. Suppose that $W_(x v)$ is a section. Because of the face $A union {x}$ and Step 1 we have $m(W_(x v)) = d - 1$. By @p5-lem-quadrilateral (2) one side of $W_(x v)$ is contained in $U without {v}$. This contradicts the choice of $U$. So $W_(x v)$ lies in a facet of $P$. The facets of $J$ at $x$ are the $d - 2$ sets in the $G_a$, $W_(x u)$ and $W_(x v)$. By @p5-lem-local $x$ is a simple vertex of $P$. It lies in the simplex $T$, so $x in cal(N)(P)$.

  Let $u in U$. In the same way $W_(y u)$, which contains the face $A union {u}$, lies in a facet of $P$, and $u$ is a simple vertex in $T$. So $u in cal(N)(P)$.

  _Case 2: $A != C$._ Let $W_v = {v, x} union A$ and $W_y = {y, u} union C$. The sections $Sigma$ and $Sigma'$ cross, $A != C$, and $A union {x}$ and $C union {u}$ are faces of $P$. So by @p4-lem-third-facet there is a facet $G''$ of $P$ that contains ${y, v} union A union C$; each of $W_v$, $W_y$ is a section with $m <= d - 1$ or the vertex set of a facet of $P$; and if they are sections, then they do not cross $Sigma$ and $Sigma'$. Let $U'$ be the side of $Sigma'$ other than $U$. It is connected, and every element of $Sigma'$ has a neighbour in $U'$, because $conv Sigma'$ is a facet of the piece with the vertices $Sigma' union U'$.

  Let $v in U$. Suppose that $W_v$ is a section. By Step 1 $m(W_v) = d - 1$. The set $U'$ does not meet $W_v subset Sigma' union {v}$. So $U'$ and the element $y$ of $Sigma' without W_v$ are on one side of $W_v$, and the other side is contained in $U without {v}$. This contradicts the choice of $U$. So $conv W_v$ is a facet of $P$. The facets at $v$ of the simplex $conv(Sigma' union {v})$ are $conv W_v$, the sets $(Sigma' without {a_i}) union {v} subset G_i$ and ${y, v} union A subset G''$. By @p5-lem-local $v$ is a simple vertex, and it lies in the simplex $conv W_v$. So $v in cal(N)(P)$.

  Let $u in U$. Suppose that $W_y$ is a section. Again $m(W_y) = d - 1$. As $W_y$ does not cross $Sigma'$ and contains $u$, it does not meet $U'$. So $U'$ and the elements of $Sigma' without W_y$ are on one side of $W_y$, and the other side is contained in $U without {u}$, a contradiction. So $conv W_y$ is a facet of $P$. The facets at $y$ of the simplex $conv(Sigma union {y})$ are $conv W_y$, the sets $(Sigma without {c_i}) union {y} subset G_i$ and ${y, v} union C subset G''$. So $y in cal(N)(P)$ by @p5-lem-local.

  *Step 3.* _If $P$ or $P^*$ has a section with $m = d - 1$, then (3) holds._ For $v in cal(N)(P)$ let $Phi_v$ be the simplex facet that contains $v$. By Step 1 the map $v |-> Phi_v$ is a bijection from $cal(N)(P)$ to the set of the simplex facets of $P$ that contain exactly one simple vertex, and this set is $cal(N)(P^*)$. So by Step 2 for $P$ or for $P^*$ we have $cal(N)(P) != emptyset$.

  A vertex $v in cal(N)(P)$ has exactly one neighbour $hat(v)$ outside $Phi_v$. If $v, v' in cal(N)(P)$ are adjacent, then $v' in.not Phi_v$, since $Phi_v$ contains only one simple vertex. So $v' = hat(v)$ and $v = hat(v')$. Hence no two edges between elements of $cal(N)(P)$ have a common end. Let $cal(E)_0$ be the set of these edges; it is invariant. Suppose that it is empty. The sections $N(v)$, $v in cal(N)(P)$, have $m = d - 1$. If $N(v')$ crosses $N(v)$, then $v in N(v')$, because ${v}$ is a side of $N(v)$. So these sections do not cross, and (2) holds, a contradiction. So $cal(E)_0 != emptyset$. Let $cal(E)$ be an orbit in it, and $y v in cal(E)$. Then $y$ and $v$ are simple, each lies in exactly one simplex facet, $v in.not Phi_y$ and $y in.not Phi_v$. Ends of
  different members of $cal(E)$ are different and not adjacent, because $cal(E)_0$ contains all edges between elements of $cal(N)(P)$. So (3) holds.

  *Step 4.* _It is impossible that all sections of $P$ and of $P^*$ have $m = d$._ Suppose that they do. As (1) does not hold, $P$ has a section that is not of flip kind, by @p5-thm-flip-kind. The set of those that are crossed by no other section of this kind is invariant, so it is empty. Among all sections that are not of flip kind, and their sides, choose $Sigma$ and a side $U$ of it with as few vertices as possible, and let $Sigma'$ be a section that is not of flip kind and crosses $Sigma$. We use @p5-lem-two-crossing. All sections of $P^*$ have $m = d$, so (2) of the lemma is impossible. In (3), which can be used with $E$ and $E'$ exchanged, $Sigma = N(u)$ would be of flip kind. So $abs(E) = abs(E') = 1$ and $abs(D) = d - 2$. With new names
  $ Sigma = A union {x, y} , quad Sigma' = A union {u, v} , quad u in U . $
  We use @p5-lem-quadrilateral with the roles of $Sigma$ and $Sigma'$ exchanged. Let $H$ be the only facet of $P$ that contains $A union {u} in M(Sigma')$. For $p in {x, y}$ the set $W_(p u)$ lies in a facet of $P$ or is a section with one side contained in $U without {u}$. In the second case it is of flip kind by the choice of $U$. So one of its sides has only one vertex. This is the side in $U without {u}$, since the other one contains $v$ and one of $x$, $y$. We call this vertex $w_p$. So the part of $P$ on the side $U$ of $Sigma$ consists of the simplex $conv(Sigma union {u})$ and of at most two simplices $conv(W_(p u) union {w_p})$. Indeed, by @p5-lem-quadrilateral every facet of the simplex $conv(Sigma union {u})$ is $conv Sigma$, or lies in $partial P$, or is $conv W_(p u)$ for a section $W_(p u)$. The sets $W_(x u)$ and $W_(y u)$ have $d - 1$ common elements, so they do not cross.

  Let $F$ be a facet of $P$ that contains $u$. It has a $(d - 1)$-dimensional part that contains $u$ and is a facet of one of these simplices, but not a seam.
  - In $conv(Sigma union {u})$ these are the sets $(Sigma without {a}) union {u} subset G_a$, $a in A$, and those $W_(p u)$ that are not sections. The latter contain $A union {u}$, so then $F = H$.
  - In $conv(W_(p u) union {w_p})$ the set without $a in A$ contains $W_(p u) without {a}$. This is an element of $M(W_(p u))$, because $m = d$, and it lies in $G_a$. So $F = G_a$. The set without $p$ contains $A union {u}$. So $F = H$.
  So $u$ lies in at most $(d - 2) + 1 = d - 1$ facets of $P$. This is impossible for a vertex of a $d$-polytope.
]

== Proof of the theorem, and the groups that occur <p5-sec-symmetry-proof>

#proof(title: [Proof of @p5-thm-full-symmetry])[
  We use induction on $d$ and, for fixed $d$, on $lambda(P)$. We use the three cases of @p5-thm-symmetry-reduction.

  (1) If $P$ is not a pyramid, use @p5-lem-symmetric-blocks. Let $P = E * B$, where $E$ is the set of all apexes, and $P$ not a simplex. Then $dim B >= 2$, and $B$ is not a pyramid. If $dim B >= 4$, then $B$ is elementary (@p4-lem-pyramid (1)), and it has a realization with all its automorphisms by the induction hypothesis. So @p5-lem-symmetric-blocks applies.

  (2) A symmetric realization of $P^*$ gives one of $P$, and $lambda(P^*) = lambda(P)$. So we may assume that $P$ has such a set $FF$. The pieces of $P$ at $FF$ are elementary and have a smaller $lambda$ by @p5-lem-lambda-pieces. So they have realizations with all their automorphisms, and $P$ has one by @p5-cor-tree.

  (3) The polytope $Z$ of @p5-prop-splitting is elementary with $lambda(Z) < lambda(P)$. So it has a realization with all its automorphisms, in particular with those in the image of $Aut(P)$. By @p5-prop-splitting $P$ has a realization with the group $Aut(P)$.
]

The proof also shows which groups can occur. We write $D_n$ for the group of a regular $n$-gon, of order $2 n$.

#theorem[
  Let $P$ be an elementary $d$-polytope, $d >= 4$. Then $Aut(P)$ is isomorphic to a subgroup of one of the groups
  $ S_(d + 1) , quad S_d times bb(Z)_2 , quad S_(d - 2) times D_n quad (n >= 3) , quad S_(d - 3) times Gamma quad "with a finite subgroup" Gamma "of" O(3) . $
  For $d = 4$ it is isomorphic to a subgroup of $S_5$ or to a finite subgroup of $O(3)$.
] <p5-thm-symmetry-groups>

#proof[
  We use the same induction. In case (1) for a simplex, $hyp(d + 1)$ and its polar the group is $S_(d + 1)$. For a pyramid $E * B$ with $n = dim B$ it is $S_(d - n) times Aut(B)$. For $n = 2$ and $n = 3$ this is one of the groups above, by @p5-thm-mani. For $n >= 4$ we use the induction hypothesis for $B$, and that $S_(d - n)$ times a group in the list for dimension $n$ is contained in the group of the same kind for dimension $d$.

  In case (2) we may assume again that $P$ has the set $FF$. The group $Aut(P)$ acts on the tree of the pieces. If it maps a section $Sigma in FF$ to itself, then it acts on the elements of $Sigma$ and on the two sides of $Sigma$, faithfully by @p5-lem-rigid-section. So it is a subgroup of $S_d times bb(Z)_2$. Otherwise it fixes a piece $B_0$. An element that acts trivially on $B_0$ fixes every element of a seam of $B_0$ and does not exchange the sides of this seam, so it is the identity by @p5-lem-rigid-section. So $Aut(P)$ is a subgroup of $Aut(B_0)$, and we use the induction hypothesis. In case (3) $Aut(P)$ acts faithfully on $Z$.

  For $d = 4$ the group $S_4 times bb(Z)_2$ is the group of the cube, and $bb(Z)_2 times D_n$ is contained in the group of an $n$-gonal prism.
]

For example, the group of the product of two triangles has order $72$ and contains $bb(Z)_3 times bb(Z)_3$, which is in no finite subgroup of $O(3)$, and $72$ does not divide $120$. Hence it is not in the list for $d = 4$, and no elementary $4$-polytope has this group.
