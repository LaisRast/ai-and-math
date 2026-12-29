#import "notation.typ": *

= The decomposition theorem <p2-sec-decomposition-thm>

We prove that $hyp$ is the only elementary $4$-polytope without section that is not a pyramid
(@p2-thm-only-hyp), and draw the consequences: the classification of the polytopes without section
(@p2-cor-classification) and the decomposition theorem (@p2-cor-decomposition).

*Idea of the proof.* We bend a polytope without section until no facet has a triangular section. By @p2-prop-three-facets every edge then lies in three facets. So
in the polar $Q$ all $2$-faces are triangles, and $Q$ has at most as many vertices as the polytope. Moreover $Q$ has a section, and no facet of $Q$ is a tetrahedron. We cut a piece from $Q$ that is not a simplex and as small as possible under this condition, and cut
off its simple vertices. What remains is a polytope $B$ without section and with fewer vertices. By induction $B$ is a building block. A building block has tetrahedral facets, and none of them may be a facet of $Q$. The only way to hide them all is that $B$ is a
simplex and every one of its five facets is covered by a further simplex. Then $Q$ is the polar of $hyp$.

== The polar of a completely bent polytope <p2-sec-polar-bent>

#lemma[
  Let $P$ be an elementary $4$-polytope without section that is not a pyramid, and suppose that no facet of $P$ has a triangular section. Let $Q = P^*$. Then $Q$ is elementary and not a pyramid, and:
  + $f_0(Q) = f_3(P) <= f_0(P)$.
  + All $2$-faces of $Q$ are triangles. So related vertices of $Q$ are adjacent, and the vertices of a section of $Q$ are pairwise adjacent.
  + No facet of $Q$ is a tetrahedron.
  + No two simple vertices of $Q$ are adjacent.
  + If any three of four facets of $Q$ have a common vertex, then the four have a common vertex.
  + Let $w$ be a simple vertex of $Q$ and $N(w)$ the set of its neighbours. A triangle $t subset N(w)$ is not a $2$-face of $Q$, and it lies in exactly one facet of $Q$.
] <p2-lem-polar-bent>

#proof[
  $Q$ is elementary since $g_2(P^*) = g_2(P)$, and the polar of a pyramid is a pyramid. (1) and the first part of (2) are @p2-prop-three-facets; the rest of (2) is @p2-lem-related.

  (3) A simple vertex of $P$ would give a section (@p2-cor-vertex-figure (3)), as $P$ is not a simplex. (4) is @p2-lem-two-tetrahedra. (5) Otherwise the four facets would be a section of $P$.

  (6) As $Q$ is not a simplex, $N(w)$ is a section of $Q$ with $w$ alone on its side (@p2-lem-inverse (2)). Suppose that $t$ is a $2$-face of $Q$. By @p2-prop-cut (3) it is the intersection of two facets, one on each side. The one on the side of $w$ has all its vertices in $N(w) union {w}$ and does not contain $N(w)$; so it is the tetrahedron $t union {w}$, against (3). So $t$ is not a $2$-face, and by
  @p2-prop-cut (3) it lies in exactly one facet.
]

== The classification <p2-sec-classification>

#theorem[
  Let $P$ be an elementary $4$-polytope that has no section and is not a pyramid. Then $P$ is
  combinatorially equivalent to the hypersimplex $hyp$.
] <p2-thm-only-hyp>

#proof[
  We use induction on $f_0(P)$, and assume the theorem for all polytopes with fewer vertices. Then the elementary $4$-polytopes without section and with fewer than $f_0(P)$ vertices are the simplex, pyramids $pyr(K)$ over $3$-polytopes $K$, other than the tetrahedron, without triangular section
  (@p2-thm-pyr-sections (1)), or $hyp$. We call these polytopes _blocks_ in this proof.

  _Reduction to a completely bent polytope._ By @p2-cor-bendings repeated bending leads from $P$ to an elementary polytope $Ph$ without section, with $f_0(Ph) = f_0(P)$, none of whose facets has a triangular section. By @p2-lem-bend-back (1) $Ph$ is not a pyramid. We show that $Ph$ is $hyp$. Then $Ph = P$, since otherwise $Ph$ is a bending of an elementary polytope
  without section, against @p2-lem-bend-back (2). Let $Q$ be the polar of $Ph$. We use @p2-lem-polar-bent for $Ph$ and $Q$; so $f_0(Q) = f_3(Ph) <= f_0(P)$.

  _Step 1: $Q$ has a section._ Suppose that it has none. If $f_0(Q) < f_0(P)$, then $Q$ is a block. It is not a pyramid and not a simplex, so it is $hyp$; but $hyp$ has tetrahedral facets, against @p2-lem-polar-bent (3). If $f_0(Q) = f_0(P)$, then $f_3(Ph) = f_0(Ph)$, and
  $f_(0 3) = 3 f_0 + 3 f_3 - 10$ gives $sum_F (6 - f_0(F)) = 10$ for the facets $F$ of $Ph$. So $Ph$ has a facet with at most five vertices. A $3$-polytope with five vertices has a vertex of degree $3$, whose neighbours are a triangular section (@p2-thm-pyr-sections (4)). So the facet is a tetrahedron, and $Q$ has a simple vertex. Its neighbours are a section, a contradiction.

  _Step 2: $f_0(Q) >= 7$, and different simple vertices of $Q$ have different sets of neighbours._ Let $w != w'$ be simple vertices with $N(w) = N(w')$. Then ${w}$ and ${w'}$ are the two sides of the section $N(w)$, by @p2-prop-cut (2), and $f_0(Q) = 6$. So it suffices to show that $f_0(Q) != 6$ (and $Q$ is not a simplex). If $f_0(Q) = 6$, a section of $Q$ has one vertex on each side, $w$ and $w'$, and it is $N(w) = N(w')$, since every vertex has at least
  four neighbours. Every facet of $Q$ contains $w$ or $w'$, since the section lies in no facet and a facet has at least four vertices. A facet through $w$ contains a triangle $t$ of $N(w)$, and by @p2-lem-polar-bent (6) it is the only facet that contains $t$. Also a facet through $w'$ contains $t$, since any three neighbours of a simple vertex lie in a facet through it. So it is the same facet. Hence all facets contain $w$, which is impossible.

  _Step 3: the choice of a section._ As $f_0(Q) >= 7$, every section of $Q$ has a side with at least two vertices. We choose a section $Sigma$ and a side $cal(A)$ of it with $abs(cal(A)) >= 2$ such that $abs(cal(A))$ is as small as possible under this condition. Let $cal(W)$ be the set of the simple vertices of $Q$ in $cal(A)$, and $cal(X) = (cal(A) union Sigma) without cal(W)$. For $w in cal(W)$ we have $N(w) subset cal(A) union Sigma$, and
  $N(w) inter cal(W) = emptyset$ by @p2-lem-polar-bent (4); so $N(w) subset cal(X)$. Further $N(w) != Sigma$, because otherwise $cal(A) = {w}$.

  _Step 4: the polytope $B$._ Let $Q_1$ be the piece of $Q$ at $Sigma$ with the vertex set $cal(A) union Sigma$. We cut off from it the vertices $w in cal(W)$ one after the other, along the sections $N(w)$. This is possible: the vertices of all sections are pairwise adjacent by @p2-lem-polar-bent (2), so by @p2-prop-cut (2) two vertices of one of the pieces are adjacent in the piece if and only if they are adjacent in $Q$. So every $w in cal(W)$ that is still there is simple with the neighbours $N(w)$.
  If the polytope at hand were a simplex, its vertices would be $w$ and $N(w)$; it contains $Sigma$ and $w in.not Sigma$, so $N(w) = Sigma$, a contradiction. So $N(w)$ is a section of it. The result is an elementary polytope $B$ with the vertex set $cal(X)$. The sets $Sigma$ and $N(w)$, $w in cal(W)$, are pairwise different (Step 2), and they are tetrahedral facets of $B$: when such a facet has arisen,
  it is not cut later, since each later cut separates only one vertex $w' in cal(W)$ from the others, and $w'$ is in none of these sets.

  _$B$ has no section, so $B$ is a block._ Suppose that $Sigma''$ is a section of $B$. First, _$Sigma''$ is a section of $Q$._ We show that a section $S$ of a piece $Q'$ of a polytope is a section of the polytope. The facets of $Q'$ are the tetrahedron on the set $Sigma'$ at which was cut, and parts of facets of the polytope. A triple of $S$ lies in one of these; and if it lies in $Sigma'$, it lies in a facet of the polytope, because $Sigma'$ is a section. If $S$ were contained in a facet $G$ of the polytope, it would be
  contained in $G inter Q'$, and this set is a facet of $Q'$ or contained in $Sigma'$, against the fact that $S$ is a section of $Q'$. (This is part of @p2-lem-sections-of-pieces below.) We use this for each of the cuts that lead from $Q$ to $B$.

  Let $A_1$ and $A_2$ be the sides of $Sigma''$ in $B$. The vertices of $Sigma$ are pairwise adjacent in $B$, so $Sigma$ does not meet both $A_1$ and $A_2$; let $Sigma inter A_1 = emptyset$. In the same way no $N(w)$ meets both sides. Let $A_1^+$ be the union of $A_1$ and the set of the $w in cal(W)$ with $N(w) inter A_1 != emptyset$. Then $A_1^+ subset cal(A)$. _All neighbours in $Q$ of the elements of $A_1^+$ are in $A_1^+ union Sigma''$._ For $x in A_1$ they are in $cal(A) union Sigma$, because $x in cal(A)$; those in $cal(X)$ are in
  $A_1 union Sigma''$, and those in $cal(W)$ are in $A_1^+$ by definition. For $w in A_1^+ inter cal(W)$ they are the elements of $N(w)$, which is disjoint from $A_2$. So $A_1^+$ is a side of the section $Sigma''$ of $Q$, because $A_2 != emptyset$ and there are only two sides. If $A_1^+ = cal(A)$, then $A_1 = cal(A) inter cal(X)$, and $Sigma'' union A_2 = cal(X) without A_1 = Sigma$; but $Sigma'' union A_2$ has at least five elements. So $abs(A_1^+) < abs(cal(A))$, and by the choice of $Sigma$ the set $A_1^+$
  has only one element. It is an element $x$ of $A_1 subset cal(X)$, and all its neighbours in $Q$ are in $Sigma''$. So $x$ is simple in $Q$, and $x in cal(W)$, a contradiction. So $B$ has no section. As $f_0(B) < f_0(Q) <= f_0(P)$, $B$ is a block.

  _Step 5: edges in three facets of $B$._ _Let $x y$ be an edge of $B$ with ${x, y} subset.not Sigma$ that lies in exactly three facets of $B$, and let $c$ be the number of the $w in cal(W)$ with $x, y in N(w)$. Then $c = 0$ or $c = 3$._ One of $x$, $y$ is in $cal(A)$. So for every $2$-face $x y z$ of $Q$ we have $z in cal(A) union Sigma$. If $z in cal(W)$, then $x, y in N(z)$; there are at most $c$ such $z$. If $z in cal(X)$, then $x y z$ is a $2$-face of $B$, because $B$ is a subset of $Q$, and by
  @p2-lem-polar-bent (6) it is not contained in any $N(w)$, $w in cal(W)$. Now $B$ has exactly three $2$-faces and three facets at $x y$, and each of these facets contains two of the $2$-faces. The $c$ sets $N(w)$ that contain $x$ and $y$ are different, and each is one of the three facets. If $c = 1$, there is at most one $2$-face $x y z$ of $Q$ with $z in cal(X)$; if $c = 2$, there is none. So in both cases $Q$ has at most two $2$-faces at the edge $x y$, a contradiction.

  _Step 6: tetrahedral facets of $B$ that are far from the cuts._ _Let $cal(W) = emptyset$, so $B = Q_1$. Then every tetrahedral facet $T != conv Sigma$ of $B$ has three vertices in $Sigma$._ Indeed, $T = G inter Q_1$ for a facet $G$ of $Q$ (@p2-prop-cut (2)). If $G$ is not cut, $T = G$ is a tetrahedral facet of $Q$, against @p2-lem-polar-bent (3). If $G$ is cut, $T$ contains a triangle of $Sigma$ (@p2-prop-cut (3)).

  _Step 7: $B$ is a simplex._ _Suppose that $B$ is $hyp$._ We use the notation of @p2-sec-delta. Let $Sigma = T_5$. If $cal(W) = emptyset$, then $T_1$ contradicts Step 6, as it has only one vertex in $Sigma$. Otherwise let $N(w) = T_1$ for some $w in cal(W)$. The vertices $12$ and $13$ are adjacent and not in $Sigma$, and the facets that contain both are $T_1$, $O_4$ and $O_5$. Only one of these is a tetrahedron, so $c = 1$ for this edge, against Step 5.

  _Suppose that $B = pyr(K)$ with apex $a$, where $K$ is not a tetrahedron and has no triangular section._ All $2$-faces of $B$ are triangles: the vertices of a $2$-face of $Q$ are pairwise adjacent, so no $2$-face is cut, and a $2$-face of $B$ is a $2$-face of $Q$ or a triangle in one of the sections. So $K$ is simplicial. By @p2-thm-pyr-sections (4) $K$ has no vertex of degree $3$. So it has at least six vertices and at least eight triangles, and the tetrahedral facets of $B$ are the pyramids $pyr(tau)$ over the
  triangles $tau$ of $K$. Let $Sigma = pyr(tau_0)$. If $cal(W) = emptyset$, choose a triangle $tau_1 != tau_0$ of $K$ that shares no edge with $tau_0$; then $pyr(tau_1)$ contradicts Step 6. Otherwise let $N(w) = pyr(tau)$ for some $w in cal(W)$, and let $x y$ be an edge of $tau$ that is not an edge of $tau_0$. Then ${x, y} subset.not Sigma$. The edge $x y$ lies in the three facets $K$, $pyr(tau)$ and $pyr(tau')$ of $B$, where $tau'$ is the other triangle at $x y$. Since $K$ is not a tetrahedron, $c in {1, 2}$, against Step 5.

  So $B$ is a simplex. Let $Sigma = {1, 2, 3, 4}$ and $cal(X) = {1, 2, 3, 4, 5}$. Then $cal(A) = {5} union cal(W)$, and $cal(W) != emptyset$. The sets $N(w)$ are of the form $cal(X) without {i}$ with $i <= 4$; let $J$ be the set of these $i$. For $j <= 4$ the edge ${5, j}$ lies in the three facets $cal(X) without {i}$ with $i <= 4$, $i != j$. So $abs(J without {j}) in {0, 3}$ by Step 5. Let $i in J$. For $j != i$ the set $J without {j}$ is not empty, so it is
  ${1, 2, 3, 4} without {j}$. Hence $J = {1, 2, 3, 4}$, and $cal(W) = {w_1, ..., w_4}$ with $N(w_i) = cal(X) without {i}$.

  _Step 8: the other side of $Sigma$._ For $i <= 4$ let $G_i$ be the facet of $Q$ through $w_i$ that does not contain the neighbour $5$ of $w_i$; it contains the three other neighbours, so $Sigma without {i} subset G_i$. No $G_i$ contains $Sigma$, so $i in.not G_i$, and the four facets are different. Any three of them have a common vertex, for example $4 in G_1 inter G_2 inter G_3$. By @p2-lem-polar-bent (5) there is a vertex $z$ in all $G_i$. We have $z != 5$ and
  $z in.not Sigma$. Also $z != w_i$: for $j != i$ the facet $G_j$ does not contain $5$, and $G_i$ is the only facet through $w_i$ with this property. So $z$ is on the other side of $Sigma$. Let $Q_2$ be the piece of $Q$ on this side. The facet $G_i$ has vertices on both sides, so $G_i inter Q_2$ is a facet of $Q_2$, and it contains $z$ and $Sigma without {i}$. So all facets of the simplex $conv(Sigma union {z})$ lie in the boundary of $Q_2$, and $Q_2$ is this simplex. So $w_5 = z$ is a simple vertex of $Q$ with
  $N(w_5) = Sigma = cal(X) without {5}$, and $Q$ has exactly the ten vertices $1, ..., 5, w_1, ..., w_5$.

  _Step 9: the facets of $Q$._ Let $G$ be a facet through $w_i$, let $j$ be the neighbour of $w_i$ that is not in $G$, and $t = cal(X) without {i, j}$. Then $t subset G$ and $t subset N(w_i) inter N(w_j)$. By @p2-lem-polar-bent (6) $G$ is the only facet that contains $t$. The facet through $w_j$ that does not contain its neighbour $i$ also contains $t$, so it is $G$. Hence $G$ contains $w_i$, $w_j$ and $t$, and $i, j in.not G$. If $w_k in G$ for some $k != i, j$, then $G$ contains three of the elements of $N(w_k) = cal(X) without {k}$, but
  $G inter N(w_k) = t without {k}$ has only two. So $G = {w_i, w_j} union (cal(X) without {i, j})$, and we call this facet $G_(i j)$. For every $i$ and $j != i$ there is such a facet. A facet that contains no $w_i$ would contain four elements of $cal(X)$, so one of the sections $N(w_i)$, which is impossible. So the facets of $Q$ are the ten sets $G_(i j)$, $1 <= i < j <= 5$.

  So the vertices of $Ph = Q^*$ correspond to the pairs $i j$, and its facets are the sets of the pairs that contain $i$, for the vertex $w_i$ of $Q$, and the sets of the pairs that do not contain $k$, for the vertex $k$ of $Q$. These are the facets $T_i$ and $O_k$ of $hyp$ (@p2-sec-delta).
]

#remark[
  _Where $hyp$ comes from._ By the proof the polar of $hyp$ is obtained from a simplex by gluing a simplex to each of its five facets, such that none of the ten triangles of the first simplex remains a $2$-face. Compare the five sections of $hyp^*$ in @p2-thm-hypersimplex.
] <p2-rem-hyp-polar>

#remark(name: [hypotheses])[
  The hypothesis $g_2 = 0$ enters in three ways: as independence of the bars, in @p2-lem-vertex-facet, @p2-prop-star-count and @p2-thm-char; as independence of the incidence equations, which is @p1-prop-elem-cone and is needed for the
  bending; and as $f_(0 3) = 3 f_0 + 3 f_3 - 10$, which is symmetric under polarity. That the pieces of an elementary polytope are elementary uses in addition the inequality $g_2 >= 0$ of Whiteley and Kalai.
] <p2-rem-hypotheses>

#corollary(name: [classification of the elementary $4$-polytopes without section])[
  The elementary $4$-polytopes without section are exactly:
  + the simplex;
  + the pyramids $pyr(K)$ over the $3$-polytopes $K$ other than the tetrahedron that have no triangular
    section;
  + the hypersimplex $hyp$.
] <p2-cor-classification>

#proof[
  A pyramid $pyr(K)$ has no section if and only if $K$ has no triangular section
  (@p2-thm-pyr-sections (1)). The simplex and $hyp$ have no section (@p2-thm-hypersimplex). The rest is
  @p2-thm-only-hyp.
]

We call these polytopes the _building blocks_. A triangular section of $K$ is a set of three vertices of which every two lie in a common face and
the three in none (@p2-def-tri-section). For a simplicial $K$ it is a separating triangle of the graph; so
the simplicial $3$-polytopes without triangular section are the tetrahedron and those with a $4$-connected graph.

#corollary(name: [existence of a section])[
  Let $P$ be an elementary $4$-polytope other than the simplex. Then $P$ or $P^*$ has a section. In
  other words: $P$ or $P^*$ has four pairwise related vertices in no common facet, and $P$ or $P^*$ is a formal
  gluing, with the vertex condition, of two elementary $4$-polytopes.
] <p2-cor-S>

#proof[
  Suppose that $P$ has no section, and use @p2-cor-classification. If $P = pyr(K)$, then $K$ is not a
  tetrahedron. It has a vertex of degree $3$ or a triangular face. In the first case $P$ has a section by
  @p2-thm-pyr-sections (4). In the second case $K^*$ has a vertex of degree $3$, and $P^* = pyr(K^*)$ has a section. If
  $P$ is $hyp$, then $P^*$ has five sections (@p2-thm-hypersimplex). The other formulations are @p2-thm-char and @p2-thm-gluing.
]

#proof(title: [Second proof, without @p2-thm-only-hyp])[
  Suppose that neither $P$ nor $P^*$ has a section. As before, $P$ is not a pyramid, and then $P^*$ is
  not a pyramid either. Let $Ph$ be the last polytope of a sequence of bendings as in @p2-cor-bendings. It is not a pyramid (@p2-lem-bend-back (1)), so $f_3(P) <= f_3(Ph) <= f_0(Ph) = f_0(P)$ by @p2-prop-three-facets. The same argument for $P^*$ gives $f_0(P) <= f_3(P)$. So $f_0(P) = f_3(P)$. As in Step 1 of the proof of @p2-thm-only-hyp, $sum_F (6 - f_0(F)) = 10$
  for the facets of $P$; and since $f_3(P) = f_3(Ph)$, there was no bending, and no facet of $P$ has a triangular section. So some facet of $P$ is a tetrahedron. It is a simple vertex of $P^*$, whose
  neighbours are a section of $P^*$ (@p2-lem-inverse (2)), a contradiction.
]

== Decomposition <p2-sec-decomposition-cor>

#corollary(name: [decomposition theorem])[
  A $4$-polytope is elementary if and only if it is obtained from
  - simplices,
  - pyramids over $3$-polytopes without triangular section, and
  - copies of the hypersimplex $hyp$
  by repeated formal gluing along tetrahedral facets with the vertex condition. In every gluing the result has more
  vertices than each of the two polytopes that are glued. If $P$ is
  obtained from the building blocks $B_1, ..., B_n$, then
  $ f_0(P) - 4 = sum_(i = 1)^n (f_0(B_i) - 4) . $
] <p2-cor-decomposition>

#proof[
  "If": the building blocks are elementary, and the class of elementary $4$-polytopes is closed under formal gluings with the
  vertex condition (@p2-thm-gluing (2)). "Only if": induction on $f_0$. If $P$ has no
  section, it is a building block by @p2-cor-classification. Otherwise cut $P$ along a section $Sigma$. The pieces $Q_1$, $Q_2$ are
  elementary (@p2-prop-cut, @p1-thm-rigid), and $P$ is their formal gluing with the vertex condition (@p2-thm-gluing (1)). Each
  side of $Sigma$ contains a vertex, since $Q_k$ is $4$-dimensional and its vertices are vertices of $P$. So
  $f_0(Q_1), f_0(Q_2) < f_0(P)$, and $f_0(P) = f_0(Q_1) + f_0(Q_2) - 4$.
]

#remark[
  + The theorem holds without polarity: only sections of $P$, and not of $P^*$, are used. This is different in
    @p2-cor-generation, where the simplex is the only building block and polarity is allowed; its proof uses the decomposition theorem.
  + The induction is on $f_0$ and not on the level. A cut along a section of flip kind does not
    lower the level (@p2-lem-levels), but it lowers $f_0$. For example, $hyp^*$ is decomposed by first cutting off a
    simplex along a section of flip kind.
  + For a simplicial polytope every section has $m = 0$, all pieces are simplicial, and a simplicial building
    block is a simplex, because $hyp$ has octahedral facets and the base of a pyramid that is not a simplex is not a tetrahedron. So the
    theorem contains Kalai's theorem, in dimension $4$, that a simplicial polytope with
    $g_2 = 0$ is stacked [Kal87, Thm 1.1]. This is not a new proof of the inequality
    $g_2 >= 0$, which is used through @p1-thm-rigid.
  + The decomposition is in general not unique. For example, the pyramid over the cube is obtained from five simplices, and also from two simplices and the pyramid over the octahedron
    (cut off four pairwise non-adjacent vertices of the cube, or two opposite ones; @p2-thm-pyr-sections (4)). It is unique for connected sums (@p2-cor-tet-oct). How far uniqueness holds is studied in Part III: the pieces are unique if one cuts only along sections with $m <= 3$ (@p3-thm-unique-three).
  + By the formula for $f_0$ the number $n$ of building blocks is at most $f_0(P) - 4$, with equality only if all
    building blocks are simplices.
] <p2-rem-decomposition>

*Two-simplicial polytopes.* A $4$-polytope is $2$-simplicial if all its $2$-faces are triangles. A formal
gluing of $2$-simplicial polytopes need not be $2$-simplicial, because two triangles can be united to a
quadrilateral. The following condition excludes this.

#definition[
  The data $Q_1$, $T_1$, $Q_2$, $T_2$, $beta$, $M$ of a formal gluing satisfy the _edge condition_ if
  there is no edge $e$ of $T_1$ such that both triangles of $T_1$ at $e$ are in $M$, $e$ lies in
  exactly three facets of $Q_1$, and $beta(e)$ lies in exactly three facets of $Q_2$.
] <p2-def-edge-condition>

#corollary(name: [$2$-simplicial $4$-polytopes with $g_2 = 0$])[
  + The edge condition implies the vertex condition.
  + A formal gluing with the vertex condition of two $2$-simplicial $4$-polytopes is $2$-simplicial if and only
    if the edge condition holds. If a $2$-simplicial $4$-polytope is cut along a section, the pieces
    are $2$-simplicial.
  + A $4$-polytope $P$ is $2$-simplicial with $g_2(P) = 0$ if and only if it is obtained from
    simplices, pyramids over simplicial $3$-polytopes with $4$-connected graph, and copies of $hyp$ by repeated formal
    gluing with the edge condition.
] <p2-cor-two-simplicial>

#proof[
  (1) If the vertex condition fails at $p$, then all three triangles of $T_1$ at $p$ are in $M$, and
  $p$ and $beta(p)$ are simple. An edge at a simple vertex lies in exactly three facets. So the edge
  condition fails for the three edges of $T_1$ at $p$.

  (2) Let $P$ have the section $Sigma$ with the pieces $Q_1$, $Q_2$. A $2$-face $R$ of $P$ whose
  vertices are not on both sides is a $2$-face of a piece or a triangle of $Sigma$. Let $R$ have vertices on both sides. The set
  $R inter aff Sigma = R inter conv Sigma$ is a face of the tetrahedron $conv Sigma$, because $R$ is a face of
  $P$. It is $1$-dimensional, so it is an edge $x y$ of $conv Sigma$. Its ends are vertices of $P$, so it is a diagonal of $R$, and $R$ is not a
  triangle. Conversely, if a pair $x, y in Sigma$ is not an edge of $P$, it is a diagonal of a $2$-face, by
  @p2-lem-related. So, if $Q_1$ and $Q_2$ are $2$-simplicial, $P$ is $2$-simplicial if
  and only if all six pairs in $Sigma$ are edges of $P$.

  Let $e$ be one of these pairs, let $a_k >= 2$ be the number of the facets of $Q_k$ other than $conv Sigma$ that
  contain $e$, and let $m_e <= 2$ be the number of the triangles in $M$ that contain $e$. By the
  definition of the formal gluing, $e$ lies in $a_1 + a_2 - m_e$ facets of $P$. An edge lies in at least three facets, and a
  diagonal of a $2$-face in exactly two. So $e$ is not an edge of $P$ if and only if
  $a_1 = a_2 = 2$ and $m_e = 2$. This is the case excluded by the edge condition.

  If $P$ is $2$-simplicial, no $2$-face has vertices on both sides. So the $2$-faces of the pieces are $2$-faces of
  $P$ or triangles of $Sigma$.

  (3) The three kinds of building blocks in (3) are $2$-simplicial with $g_2 = 0$, so "if" follows
  from (1), (2) and @p2-thm-gluing (2). For "only if" use induction on $f_0$. If $P$ has no section, use
  @p2-cor-classification: $pyr(K)$ is $2$-simplicial if and only if $K$ is simplicial. If $P$ has a section, its pieces are
  $2$-simplicial by (2), they have $g_2 = 0$ and fewer vertices, and the edge condition holds by (2).
]

*Relation to a problem of Adiprasito, Burens and Nevo.* Their general problem is: "Given
$1 <= k <= d \/ 2$, for which $d$-polytopes $P$ does toric $g_k (P) = 0$?" [ABN18, Problem 1.1]. They continue:
"The simplest open case then is to characterize $2$-simplicial $4$-polytopes $P$ with $g_2 (P) = 0$. One
reduces to the prime case, namely when $P$ has no missing tetrahedra $T$, as otherwise
$P = P_1 union_T P_2$ and each $g_2 (P_i) = 0$, $i = 1, 2$" [ABN18, p. 2]. @p2-cor-two-simplicial (3)
characterizes the whole class, recursively, by explicit building blocks and an explicit
condition for the gluing. It does not describe the prime polytopes to which they reduce the question. In their
sense a missing tetrahedron has all four triangles in the boundary complex; so it is a section
with $m = 0$, and "prime" is weaker than "without section". If $P$ is prime and not a building block, then
every section of $P$ has $m >= 1$, but the pieces need not be prime. The smallest $2$-simplicial example is the type 7-14 with $f_0 = 7$, $f_3 = 9$ and the facets
$ 01246, quad 01356, quad 0125, quad 0234, quad 0235, quad 0346, quad 1234, quad 1235, quad 1346 . $
It is $2$-simplicial with $g_2 = 0$ and has no section with $m = 0$. The pieces at the section
${0, 1, 3, 4}$ are a simplex and a polytope with six vertices and eight facets that is a connected
sum of two simplices (`code/part-2/examples.py`). So @p2-cor-two-simplicial does not say which iterated gluings are prime, and we know no criterion.


#corollary(name: [facets that are tetrahedra or octahedra])[
  Let $cal(O)$ be the class of the elementary $4$-polytopes all of whose facets are tetrahedra or
  octahedra.
  + Every section of a polytope $P in cal(O)$ has $m = 0$, and both pieces are in $cal(O)$.
  + $cal(O)$ consists of the iterated connected sums, along tetrahedral facets, of simplices, pyramids
    over the octahedron and copies of $hyp$.
  + Let $P in cal(O)$ be a connected sum of $i$ simplices, $j$ pyramids over the octahedron and $k$ copies of $hyp$. Then
    $f_0 = i + 3 j + 6 k + 4$, $f_3 = 3 i + 7 j + 8 k + 2$, $P$ has $j + 5 k$ octahedral facets and exactly $i + j + k - 1$ sections. In
    particular $P$ has a tetrahedral facet.
  + The summands in (2) are unique, up to order. In particular $i$, $j$, $k$ are determined by $P$.
] <p2-cor-tet-oct>

#proof[
  (1) All $2$-faces of $P$ are triangles, so related vertices are adjacent. Let $tau$ be a triangle of a section
  $Sigma$. Its vertices are pairwise adjacent (@p2-lem-related) and lie in a facet. Three pairwise adjacent vertices of
  a tetrahedron or of an octahedron span a $2$-face of it. So $tau$ is a $2$-face of $P$, and $m = 0$. So no facet is cut, and the
  facets of the pieces are $conv Sigma$ and facets of $P$.

  (2) The building blocks in $cal(O)$ are the simplex, $hyp$ and the pyramids whose facets are tetrahedra or octahedra; the base of such a
  pyramid is an octahedron or a tetrahedron. So "$subset$" follows by induction on $f_0$ from (1) and
  @p2-cor-classification. Conversely, the connected sum of two polytopes in $cal(O)$ along tetrahedral facets exists and is elementary
  by @p2-thm-gluing (2), as the vertex condition is empty for $M = emptyset$, and its facets are facets of the summands.

  (4) Let $Sigma$ be a section of $P in cal(O)$ with the pieces $Q_1$, $Q_2$. We claim that the
  sections of $P$ other than $Sigma$ are the sections of $Q_1$ and those of $Q_2$. Let $Sigma' != Sigma$ be a section of
  $P$. Its vertices are pairwise adjacent, and no edge joins the two sides of $Sigma$; so
  $Sigma' subset vert Q_k$ for some $k$. The triangles of $Sigma'$ are $2$-faces of $P$ by (1), so they lie in facets of
  $Q_k$. The set $Sigma'$ lies in no facet of $Q_k$, because these are $conv Sigma$ and facets of $P$. So $Sigma'$ is a section of
  $Q_k$. Conversely let $Sigma'$ be a section of $Q_k$. Three of its vertices lie in a facet of $P$ or in $conv Sigma$, and
  a triangle of $Sigma$ is a $2$-face of $P$. A facet of $P$ that contains $Sigma'$ is not a facet of $Q_k$; so it is a facet of the other piece,
  $Sigma' = Sigma$, and this set lies in a facet of $Q_k$, a contradiction. So $Sigma'$ is a section of $P$. No set is a section of both $Q_1$ and $Q_2$, since
  it would be contained in $Sigma$. This proves the claim.

  By induction on $f_0$ the following holds: in every decomposition of $P$ into polytopes without section by successive cuts, $P$ is
  cut along all its sections, each once. The summands are the closures of the components
  of $P$ minus the union of the tetrahedra $conv Sigma$ over all sections $Sigma$ of $P$. They do not depend on the order.

  (3) By (4) there is one section less than summands. A connected sum of $n$ polytopes identifies $4 (n - 1)$ pairs of
  vertices and removes $2 (n - 1)$ facets. The three building blocks have $5$, $7$, $10$ vertices, $5$, $9$, $10$ facets and $0$, $1$, $5$
  octahedral facets. This gives the numbers, and $f_3 - j - 5 k = 3 i + 6 j + 3 k + 2 > 0$.
]

The numbers $i$, $j$, $k$ are not determined by $f_0$, $f_3$ and the number of octahedral facets. For example, a connected sum of nine simplices and one $hyp$ and a connected sum of
five pyramids over the octahedron both have $(f_0, f_3) = (19, 37)$ and five octahedral facets.
They are determined by $f_0$, the number of octahedral facets and the number of sections. The case $j + 5 k <= 1$ is contained in
[NPUY20, Thm 3.5].

*Completely bent polytopes.* The polytopes to which bending leads (@p2-cor-bendings) are connected sums.

#corollary[
  Let $P$ be an elementary $4$-polytope. No facet of $P$ has a triangular section if and only if $P$ is obtained by successive connected sums along tetrahedral facets from simplices, pyramids over simplicial $3$-polytopes with
  $4$-connected graph, and copies of $hyp$. Then all $2$-faces of $P$ are triangles.
] <p2-cor-bent>

#proof[
  "Only if": induction on $f_0$. Let $Sigma$ be a section of $P$. We show that $m = 0$. Otherwise there is a cut facet $G$, and $G inter conv Sigma$ is a triangle $tau$ whose relative interior lies in the relative interior of $G$ (@p2-prop-cut (3)). So no $2$-face of $G$ contains the three vertices of $tau$. Every two of them are related (@p2-lem-related), and the smallest face that
  contains them lies in $G$. So they are a triangular section of $G$, a contradiction. So the facets of the pieces are $conv Sigma$ and facets of $P$, and the induction applies to the pieces. If $P$ has no section, use @p2-cor-classification. Let $P = pyr(K)$ with apex $a$, and let $R$ be a $2$-face of $K$. If $R$ is not a triangle, the facet $pyr(R)$ of $P$ is a $3$-polytope in which the vertices of $R$ have degree $3$; so it has a triangular section
  (@p2-thm-pyr-sections (4)), a contradiction. So $K$ is simplicial, and as it has no triangular section and is not a tetrahedron, its graph is $4$-connected.

  "If": the facets of a connected sum are facets of the summands. The facets of the three kinds of summands are tetrahedra, octahedra and simplicial $3$-polytopes with $4$-connected graph, and these have no triangular section. The last statement is @p2-cor-two-simplicial (2), since the edge condition is empty for $M = emptyset$.
]

So every elementary $4$-polytope can be bent, step by step, into such a connected sum with the same number of vertices. The class $cal(O)$ of @p2-cor-tet-oct is contained in the class of @p2-cor-bent.

#computation(name: [`code/part-2/check_census.py`, `code/part-2/check_gluings.py` and `code/part-2/examples.py`])[
  + _Decomposition._ Polytopes were cut along sections chosen at
    random until no piece had a section. For the census types other than the simplex and their polars ($65641$ cuts) the final pieces were $77491$ simplices, $572$
    pyramids and two copies of $hyp$; for $1000$ random gluings and polars of such ($11722$ cuts) $11660$ simplices, $799$ pyramids and $263$ copies of $hyp$. No other piece occurred. The numbers of the pieces depend on the random choices, as a polytope can have different decompositions; those given here are from a run in one piece.
  + _The edge condition._ Of $3797$ random gluings of $2$-simplicial polytopes $242$ violate the vertex condition,
    and all of these violate the edge condition; of the others, $2065$ satisfy the edge condition and are $2$-simplicial, and $1490$
    do not and are not (@p2-cor-two-simplicial).
  + _Tetrahedral and octahedral facets._ The two connected sums with $(f_0, f_3) = (19, 37)$ after @p2-cor-tet-oct were constructed.
] <p2-comp-decomposition>

#remark[
  _What needs a further argument._ The following statements do not follow from the decomposition theorem alone, but they are proved with its help in @p2-sec-consequences. The weak Steinitz statement (@p2-thm-light-far): a
  polytope with a section may a priori have no simple vertex and no tetrahedral facet, as both can be destroyed by a
  gluing (@p2-sec-light). The generation of every elementary type from the simplex by gluings and polarity
  (@p2-cor-generation), because this needs reducing sections. And the list of the types for which all sections of $P$ and of $P^*$ are of flip kind (@p2-cor-section-irreducible); $hyp^*$ is such a type.
] <p2-rem-not-given>
