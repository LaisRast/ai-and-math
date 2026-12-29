#import "notation.typ": *
#import "fig-crossing-sections.typ": fig-crossing-sections
#import "fig-lens.typ": fig-lens
#import "fig-corner.typ": fig-corner
#import "fig-peel.typ": fig-peel

= Consequences: moves, peeling, rational realizations <p2-sec-consequences>

We draw consequences of the decomposition theorem for elementary $4$-polytopes. There are always two light elements far
from each other (@p2-sec-light-exist), and in fact at least four light elements (@p2-thm-four-light, proved in @p2-sec-light-count); removal moves alone reduce every elementary $4$-polytope to
the simplex (@p2-sec-reduction); every elementary $4$-polytope is flag-peelable (@p2-sec-peelable); the
polytopes all of whose sections are of flip kind are known (@p2-sec-flip-only); and the rational realizations are
dense (@p2-sec-rational). In most proofs we cut $P$ along a maximal family of sections of
which no two cross. The first subsection contains what we need about such families, and it holds for all
$4$-polytopes.

== Crossing sections and the tree of pieces <p2-sec-crossing-sections>

Let $P$ be a $4$-polytope. For a section $Sigma$ let $M(Sigma)$ be the set of the triangles of $Sigma$ that are not $2$-faces and
$m(Sigma) = abs(M(Sigma))$. A vertex on side $k$ is not in $Sigma$; to stress this we also say that it is _strictly_ on side $k$. It is _weakly_ on
side $k$ if it is strictly on this side or in $Sigma$. Recall that no edge is cut, that $G inter aff Sigma = G inter conv Sigma$ is a
proper face of $conv Sigma$ for every facet $G$, and that a triangle of $Sigma$ is in $M(Sigma)$ if and only if
it lies in only one facet of $P$ (@p2-prop-cut). Two vertices of a section that are not adjacent are the ends of a diagonal of a $2$-face, and this $2$-face
is the smallest face that contains them (@p2-lem-related and its proof). A $2$-face with vertices strictly
on both sides of $Sigma$ is cut along a diagonal with both ends in $Sigma$ (proof of @p2-prop-triang (2)).

We say that two sections $Sigma$, $Sigma'$ _cross_ if $Sigma$ separates two vertices of $Sigma'$ strictly.

#lemma(name: [crossing sections])[
  Let $Sigma$, $Sigma'$ be sections of a $4$-polytope $P$, and let $x, y in Sigma'$ be strictly on different sides of $Sigma$.
  + The vertices $x$, $y$ are not adjacent. For the $2$-face $R$ with the diagonal $x y$ we have $Sigma' inter R = {x, y}$ and
    $Sigma inter R = {u, v}$, and $x y$ and $u v$ are crossing diagonals of $R$. In particular $Sigma'$ separates $u$ and $v$
    strictly; so crossing is a symmetric relation.
  + Let $G$, $G'$ be the two facets through $R$. Then $Sigma' = {x, y, a, b}$ with $a in G without G'$, $b in G' without G$, and
    $Sigma = {u, v, c, d}$ with $c in G without G'$, $d in G' without G$.
  + $x y a, x y b in M(Sigma')$ and $u v c, u v d in M(Sigma)$. So $m(Sigma) >= 2$ and $m(Sigma') >= 2$.
] <p2-lem-crossing-sections>

#proof[
  (1) No edge is cut, so $x$, $y$ are the ends of a diagonal of a $2$-face $R$. It has vertices strictly on both
  sides of $Sigma$, so $R inter aff Sigma$ is a diagonal $u v$ of $R$ with $u, v in Sigma$, and it separates $x$ and $y$ in $R$; so $x y$ and $u v$
  cross. If a third vertex of $Sigma$ were in $R$, three vertices of $Sigma$ would lie in two facets, so they would form a $2$-face, and this $2$-face would be
  $R$, which is not a triangle. So $Sigma inter R = {u, v}$, and in the same way $Sigma' inter R = {x, y}$. The set
  $R inter aff Sigma' = R inter conv Sigma'$ is the face of $conv Sigma'$ on $Sigma' inter R$, that is, the segment $x y$, and it separates $u$ and $v$ in $R$.

  (2) Let $z in Sigma' without {x, y}$. The triple ${x, y, z}$ lies in a facet. This facet contains $R$, the smallest face
  that contains $x$ and $y$, so it is $G$ or $G'$; and not both contain $z$, since $z in.not R$. The two remaining vertices of $Sigma'$ are not both in $G$,
  since $Sigma'$ lies in no facet, and not both in $G'$. The same holds for $Sigma$.

  (3) The triple $x y a$ contains two vertices that are not adjacent, so it is not a $2$-face; likewise for the others.
]

#fig-crossing-sections() <p2-fig-crossing-sections>

@p2-fig-crossing-sections shows the crossing in a neighbourhood of $R$ in $partial P$. The pair $x$, $y$ need not be the only one that $Sigma$ separates; $a$ and $y$, for example, can be separated as well. If all $2$-faces of $P$ are triangles, no two sections cross.

#lemma(name: [sections of the pieces])[
  Let $Q$ be a piece of $P$ at a section $Sigma$.
  + The sections of $Q$ are the sections $Sigma' != Sigma$ of $P$ with $Sigma' subset vert Q$.
  + For such a $Sigma'$ the set of its triangles that are not $2$-faces of $Q$ is $M_Q (Sigma') = M(Sigma') without M(Sigma)$. So
    $m_Q (Sigma') = m(Sigma') - abs(M(Sigma) inter M(Sigma'))$, and the number that is subtracted is $0$ or $1$.
  So the sections of $P$ other than $Sigma$ that do not cross $Sigma$ are distributed, without loss and
  without gain, over the two pieces.
] <p2-lem-sections-of-pieces>

#proof[
  The facets of $Q$ are $conv Sigma$ and the sets $G inter Q$ for the facets $G$ of $P$ with a vertex strictly on the side of $Q$.

  (1) Let $Sigma' != Sigma$ be a section of $P$ in $vert Q$. A triple of $Sigma'$ lies in a facet $G$ of $P$. If $G$ has a vertex
  strictly on the side of $Q$, the triple lies in the facet $G inter Q$ of $Q$; otherwise it lies in $Sigma$. The set $Sigma'$ is
  not contained in $Sigma$ or in a facet $G$. So $Sigma'$ is a section of $Q$. Conversely let $Sigma'$ be a section of $Q$. It is
  not $Sigma$. Its triples lie in facets of $P$; for a triple in $Sigma$ this holds because $Sigma$ is a section. If $Sigma' subset G$ for a facet $G$ of $P$, then
  $Sigma' subset G inter Q$, and this set is a facet of $Q$ or lies in $conv Sigma$; both are impossible.

  (2) Let $tau$ be a triangle of $Sigma'$. If $tau$ is a $2$-face of $P$, it is a face of the subset $Q$ of $P$. If
  $tau in M(Sigma') inter M(Sigma)$, it is a $2$-face of the facet $conv Sigma$ of $Q$. Let $tau in M(Sigma') without M(Sigma)$. Then
  $tau$ is not contained in $Sigma$, because a triangle of $Sigma$ outside $M(Sigma)$ is a $2$-face of $P$. So $tau$ has a vertex strictly on the side of $Q$, and all
  points of $relint tau$ are strictly on this side. They are relative interior points of a facet $G$ of $P$, so they are relative interior points of the facet $G inter Q$, and $tau$ is not a face of $Q$.
  Two different sets of four vertices have at most one common triple.
]

#lemma(name: [the tree of pieces])[
  Let $FF$ be a finite set of pairwise non-crossing sections of $P$.
  + One can cut $P$ successively along the members of $FF$, in any order. The result is always the same: the $abs(FF) + 1$ polytopes that
    are the closures of the components of $P without union.big_(Sigma in FF) conv Sigma$. We call them the _pieces_ of $P$ at $FF$.
  + The graph with the pieces as nodes and the members of $FF$ as edges, where $Sigma$ joins the two pieces with the facet $conv Sigma$, is a tree.
  + The vertices of a piece $B$ are the vertices of $P$ in $B$. The facets of $B$ are the tetrahedra $conv Sigma$, $Sigma in FF$, that lie in its boundary, which we call the _seams_ of $B$, and the
    $3$-dimensional sets $G inter B$ for facets $G$ of $P$, with the vertex set $vert G inter vert B$.
  + The set $FF$ is maximal among the sets of pairwise non-crossing sections if and only if no piece has a section.
] <p2-lem-tree>

#proof[
  (1)–(3) Induction on $abs(FF)$, with @p2-lem-sections-of-pieces (1) and @p2-prop-cut (2). By @p2-lem-sections-of-pieces the members of $FF$ other than the first one are sections of the
  two pieces. They do not cross there, because two vertices of a piece that are separated in the piece by a section are separated in $P$ by the same hyperplane. If $Sigma' subset vert Q$, then $conv Sigma' subset Q$; so the components
  are those of the pieces. Each cut splits one node of the tree into two, and every other $conv Sigma'$ in the boundary of the old piece lies in the boundary of exactly one of the two parts.

  (4) By @p2-lem-sections-of-pieces, applied repeatedly, the sections of a piece $B$ are the sections of $P$ in $vert B$ that are not in $FF$. Such a section is contained in the piece, so it
  crosses no member of $FF$. Conversely a section that is not in $FF$ and crosses no member of $FF$ lies in $vert B$ for one piece $B$.
]

By @p2-prop-cut (3), for $Sigma in FF$ and a facet $G$ of $P$:
$ #stmt[$Sigma$ cuts $G$ if and only if $G inter conv Sigma$ is a triangle in $M(Sigma)$; then $G$ has a $3$-dimensional part on each side of $Sigma$.] $ <p2-eq-cut-facet>
A _leaf_ is a piece with exactly one seam. If $FF != emptyset$, there are at least two leaves. A leaf $B$ with the seam $conv Sigma$ is one of the two pieces of $P$ at $Sigma$.

If $P$ is elementary, all pieces are elementary (@p2-prop-cut, @p1-thm-rigid). If moreover $FF$ is maximal, no piece has a section, so by the classification
(@p2-cor-classification) every piece is a building block: a simplex, a pyramid over a $3$-polytope without triangular section, or $hyp$.
For $hyp$ we use the notation of @p2-sec-delta: the vertex $i j$ lies in the tetrahedra $T_i$, $T_j$ and in the three octahedra $O_k$ with $k != i, j$; two tetrahedra $T_i$, $T_j$ have only the
vertex $i j$ in common; so $T_i$ is adjacent exactly to the four octahedra $O_k$ with $k != i$.

== Light elements exist <p2-sec-light-exist>

Recall that a light element is a simple vertex or a tetrahedral facet, and when it is far from another one or from a tetrahedral facet (@p2-def-defect).

#lemma(name: [building blocks have positive defect])[
  Let $B$ be a building block and $T$ a tetrahedral facet of $B$. Then $B$ has a light element far from $T$, and at least four of them if $B$ is not a simplex.
] <p2-lem-blocks-defect>

#proof[
  In the simplex the vertex opposite to $T$ is far from $T$. In $hyp$ the four other tetrahedra share no triangle with $T$. Let $B = pyr(K)$, where $K$ is
  not a tetrahedron and has no triangular section. Then $K$ has no vertex of degree $3$, since the neighbours of such a vertex are a triangular section
  (@p2-thm-pyr-sections (4)). By Euler's formula
  $ sum_v (4 - deg v) + sum_R (4 - f_0(R)) = 8 , $ <p2-eq-euler-eight>
  where the sums are over the vertices and the faces of $K$; so $K$ has at least $8$ triangles $tau'$, and the pyramids $pyr(tau')$ are tetrahedral facets of $B$. As $K$ is not a tetrahedron, $T = pyr(tau)$ for a triangle $tau$ of $K$. The
  facets $pyr(tau')$ and $pyr(tau)$ share a triangle if and only if $tau'$ and $tau$ share an edge, and this holds for at most three $tau'$. At least $8 - 1 - 3 = 4$ facets remain.
]

#theorem(name: [light elements])[
  Let $P$ be an elementary $4$-polytope that is not a simplex.
  + $P$ has two light elements that are far from each other. In particular $P$ has a simple vertex or a tetrahedral facet.
  + For every light element $X$ of $P$ there is a light element of $P$ far from $X$. So $dfc(Q, T) >= 1$ for every elementary $4$-polytope $Q$ and every tetrahedral facet $T$ of $Q$.
] <p2-thm-light-far>

#proof[
  Let $FF$ be a maximal set of pairwise non-crossing sections of $P$. By @p2-lem-tree (4) and @p2-cor-classification all pieces are building blocks. If $FF = emptyset$, then $P$ is a pyramid $pyr(K)$ as in @p2-lem-blocks-defect or $hyp$. It has tetrahedral facets. It has no simple vertex: the vertices of $K$ have degree at least $4$, so they lie in at least five facets of $pyr(K)$; the apex lies in $f_2(K) >= 5$ facets; and the vertices of $hyp$ lie in five. So
  @p2-lem-blocks-defect gives both statements.

  Let $FF != emptyset$, let $B$ be a leaf with the seam $conv Sigma$, and $X$ a light element of $B$ far from $conv Sigma$, which exists by @p2-lem-blocks-defect. Since $B$ is the piece of $P$ at $Sigma$ on its side,
  @p2-thm-defect (1) says that $X$ is a light element of $P$, on the side of $B$, and that it is far from every light element of $P$ on the other side of $Sigma$.

  (1) Take two leaves $B_1$, $B_2$ with the seams $conv Sigma_1$, $conv Sigma_2$ and light elements $X_i$ of $B_i$ far from $conv Sigma_i$. Both are light elements of $P$. We claim that $X_2$ is on the other side of $Sigma_1$ than $B_1$. It is contained in $B_2$, so in the piece of $P$ at $Sigma_1$ on the other side;
  this suffices if $X_2$ is a facet. If $X_2$ is a vertex, we also need $X_2 in.not Sigma_1$. Otherwise $X_2 in B_1 inter B_2 subset conv Sigma_2$, so $X_2 in Sigma_2$, but $X_2$ is far from $conv Sigma_2$. So $X_1$ and $X_2$ are far from each other.

  (2) The statement is invariant under polarity, and $P^*$ is elementary and not a simplex. So we may assume that $X = T$ is a tetrahedral facet; for a simple vertex $X$ we apply the
  following argument to $P^*$, with a maximal family of sections of $P^*$. A tetrahedral facet is not cut by any section, so $T$ is a facet of one piece $B_0$. There is a leaf $B != B_0$, with the seam $conv Sigma$, and a light element $X'$ of $B$ far
  from $conv Sigma$. As $T$ is on the other side of $Sigma$, $X'$ is far from $T$. This gives the last statement for all $Q$ that are not simplices, and the simplex has defect $1$.
]

Statement (1) of @p2-thm-light-far contains the weak Steinitz statement, that every elementary $4$-polytope other than the simplex has a simple vertex or a tetrahedral facet; see @p2-sec-counting for what can be proved without the decomposition theorem. A gluing destroys only light elements near the common tetrahedron. So a polytope without light elements would need pieces of defect $0$ (@p2-thm-defect (2)), and there are none.

#remark[
  The proof gives more if there is a leaf that is not a simplex, since such a leaf contributes at least four light elements. A leaf that is a simplex contributes only one light element that is far from its seam for certain. So for a better bound one has to look also at the pieces next to these leaves. For example, let $P$ have two leaves, one of them a simplex and the other one $pyr(K)$ for the octahedron $K$,
  with the seam $pyr(tau')$, and let $X = pyr(tau)$, where $tau$ is the triangle opposite to $tau'$. The four tetrahedral facets of $pyr(K)$ that are far from the seam are $X$ and the three facets that share a triangle with $X$; so none of
  them is far from both.
] <p2-rem-light-open>

#theorem(name: [the number of light elements])[
  Let $P$ be an elementary $4$-polytope that is not a simplex.
  + $v_4 + t_4 >= 4$, and equality holds only for $v_4 = t_4 = 2$.
  + For every light element $X$ of $P$ there are at least two light elements of $P$ far from $X$.
] <p2-thm-four-light>

This is the analogue of "a tree has two leaves" and of "a stacked polytope with at least six
vertices has two non-adjacent simple vertices". The proof is in @p2-sec-light-count. Both bounds are attained: the self-polar type 9-547 with $(f_0, f_3) = (9, 9)$ has two simple vertices and two tetrahedral facets (@p2-comp-defect).

== Steps on a $3$-polytope with a marked triangle <p2-sec-rooted>

Recall the steps on a $3$-polytope $K$ other than the tetrahedron from @p2-sec-pyr-moves: a step removes a vertex $v$ of degree $3$, so that $K$ becomes $conv(vert K without {v})$, or in the polar a triangular face; $q$ is the number of triangles at $v$, respectively of vertices of degree $3$ of the
triangle; and $f_1$ drops by $q$. Let $tau$ be a triangular face of $K$. We call a step _$tau$-far_ if it removes a vertex $v in.not tau$ of degree $3$, or a triangle $tau' != tau$ that shares no edge with $tau$. _After a $tau$-far step $tau$ is
again a face._ This is clear for the removal of a vertex $v in.not tau$. If a triangle $tau'$ is removed, a vertex $p in tau$ is lost only if $p in tau'$ has degree $3$; but any two faces at a vertex of degree $3$ share an edge.

*The medial graph.* The nodes of the medial graph $Med(K)$ are the edges of $K$, and two of them are joined for every pair of a vertex and a face at which they are consecutive. It is a connected
$4$-regular plane graph. Its faces are the vertices and the faces of $K$; a vertex of degree $k$ and a face with $k$ edges are $k$-gons, $k >= 3$. So $Med(K^*) = Med(K)$. A _strand_ is a closed curve that runs in $Med(K)$ and passes at every node to the opposite edge; so the nodes are the crossings of the strands.
A vertex of degree $3$ and a triangle of $K$ are triangular faces of $Med(K)$.

_A step with $q = 0$ is a triangle move of the strands_ (@p2-fig-lens (a)). Let $v$ have the neighbours $x$, $y$, $z$, and let $R_1 in.rev x, y$; $R_2 in.rev x, z$; $R_3 in.rev y, z$ be the faces at $v$, none of them a triangle. Three pieces of strands pass near $v$; they may belong to the same strand. The
one that enters through the corner $(R_1, x)$ passes the nodes $v x$, $v z$ and leaves through $(R_3, z)$. Before the step it meets first the strand from $(R_2, x)$ to $(R_3, y)$, which passes $v x$ and $v y$, and then the strand from $(R_2, z)$ to $(R_1, y)$, which passes
$v z$ and $v y$. After the step the nodes $v x$, $v y$, $v z$ are replaced by $x y$, $y z$, $z x$. The strand from $(R_1, x)$ to $(R_3, z)$ passes $x y$, then $y z$; the strand from $(R_2, x)$ to $(R_3, y)$ passes $z x$ and $y z$; and the strand from $(R_2, z)$ to $(R_1, y)$ passes $z x$ and $x y$. So
the first strand meets the other two in the opposite order, every two of the three still cross once, and nothing changes outside: the triangle $v x$, $v y$, $v z$ is replaced by the triangle on the other side of the crossing. For triangular faces use polarity.

#fig-lens() <p2-fig-lens>

#lemma(name: [rooted Steinitz lemma])[
  Let $K$ be a $3$-polytope other than the tetrahedron and $tau$ a triangular face of $K$. From $K$ one reaches, by $tau$-far steps with $q = 0$, a $3$-polytope that has a $tau$-far step with $q >= 1$. Hence there is a finite sequence of $tau$-far steps that leads
  from $K$ to a tetrahedron with the face $tau$.
] <p2-lem-rooted>

#proof[
  The second statement follows from the first by induction on $f_1$. Assume that the first statement is false for $(K, tau)$. Let $cal(K)$ be the set of the pairs $(K', tau)$ that are reached from $(K, tau)$ by $tau$-far steps. Then all these steps have $q = 0$, and no member is a
  tetrahedron, since $f_1$ is constant on $cal(K)$.

  _The disc $cal(D)$._ For $K' in cal(K)$ let $t$ be the closed triangular face of $Med(K')$ that belongs to $tau$, let $t^circle.small$ be a small open disc that contains $t$, and $cal(D)$ the closed disc that is the complement of $t^circle.small$ in the sphere. The strands meet $cal(D)$ in arcs with ends on $partial cal(D)$ and in closed curves. There are six ends on $partial cal(D)$, two at each node of $t$, so there are exactly
  three arcs. The number of crossings in $cal(D)$ is $f_1(K') - 3$. A face of $Med(K')$ that lies in the interior of $cal(D)$ has no node in common with $t$. If it is triangular, it is a vertex $v in.not tau$ of degree $3$, or a triangular face of $K'$ other than $tau$ without a common edge with $tau$. So it admits a $tau$-far step.
  Every component of $Med(K') inter cal(D)$ meets $partial cal(D)$, because $Med(K')$ is connected.

  _Lenses._ A _segment_ is a piece of a strand between two of its points, which runs straight through every crossing in between. A _lens_ is a closed disc $frak(L)$ in the interior of $cal(D)$ whose boundary is a simple closed curve of one of the following kinds: a closed strand; one segment with both ends at a
  crossing $x$; or two segments with the same two ends $x != y$, both crossings. In the second case $x$, and in the third case $x$ and $y$, are the _corners_ of the lens. If two segments continue each other straight at a common end, this point is not counted as a corner, and the two segments are regarded as one.

  (a) _There is a lens._ If a strand in $cal(D)$ crosses itself, it contains a simple loop, which bounds a lens. A simple closed strand also bounds one. Otherwise the strands in $cal(D)$ are three simple arcs. If two of them cross at least twice, let $x$, $y$ be two of their crossings that are consecutive on the first arc; the segments
  between $x$ and $y$ on both arcs form a simple closed curve and bound a lens. If any two of the arcs cross at most once, $cal(D)$ contains at most three crossings and $f_1(K') <= 6$. So $K'$ is a tetrahedron, a contradiction.

  Choose $K' in cal(K)$ and a lens $frak(L)$ for $K'$ such that _the number of faces of $Med(K')$ in $frak(L)$ is minimal_. In particular no lens for $K'$ is properly contained in $frak(L)$.

  (b) _The corners of $frak(L)$ are convex:_ at a corner $frak(L)$ contains one of the four sectors of the crossing, and not three. (It does not contain two, as the segments do not continue each other straight there.) Suppose that $frak(L)$ contains three sectors at $x$ (@p2-fig-corner). Let $alpha$ be a boundary segment that ends at $x$, and $alpha'$ its straight continuation, which enters the interior of $frak(L)$. Follow $alpha'$ until it first
  meets itself or $partial frak(L)$. If it meets itself or returns to $x$, it contains a loop with at most one corner. If it meets $alpha$ at a point $z$ that is not a corner, the part of $alpha$ from $z$ to $x$ and $alpha'$ form a closed curve with at most one corner. If it meets the other boundary segment $beta$ at a point $z$ that is not a corner, then the part of $beta$ from
  $x$ to $z$ and $alpha'$ are two segments with the ends $x$, $z$. If it arrives at the second corner $y$, it arrives as the straight continuation of $alpha$ or of $beta$ at $y$; then $alpha union alpha'$ is a closed strand, or $beta union alpha'$ is a segment with the one corner $x$. (If $frak(L)$ has only one corner, only the first two cases occur.)
  Each time there is a lens that is properly contained in $frak(L)$, a contradiction.

  #fig-corner() <p2-fig-corner>

  (c) _$frak(L)$ has two corners._ Suppose that it has at most one. If no strand crosses $partial frak(L)$ outside the corner, then by (b) no strand enters $frak(L)$, and the interior of $frak(L)$ contains no part of $Med(K')$, since every component of $Med(K') inter cal(D)$ meets $partial cal(D)$. If $partial frak(L)$ is a closed strand, it is then a component of $Med(K') inter cal(D)$ that does not meet
  $partial cal(D)$; if $frak(L)$ has one corner, $frak(L)$ is a face of $Med(K')$ with one side. Both are impossible. So a strand enters the interior of $frak(L)$ at a point $z$ of $partial frak(L)$ that is not a corner. Follow it until it first meets itself or $partial frak(L)$. In the first case there is a smaller lens. In the second case it is a simple chord from $z$ to a
  point $z' != z$, which is not a corner by (b). One of the two parts of $partial frak(L)$ between $z$ and $z'$ contains no corner, and with the chord it bounds a smaller lens, a contradiction.

  (d) _The chords of $frak(L)$._ Let $alpha$, $beta$ be the sides and $x$, $y$ the corners of $frak(L)$. As in (c), every strand that enters the interior of $frak(L)$ is there a simple chord. It goes from $alpha$ to $beta$, since a chord with both ends on $alpha$ and the segment of $alpha$ between them bound a smaller lens. Two chords cross at most once, for the same reason. All of $Med(K')$ in the
  interior of $frak(L)$ consists of chords: any other piece of a strand would be a closed strand, which contains a simple closed curve with at most one corner, again a smaller lens. If there is no chord, $frak(L)$ is a face of $Med(K')$ with two sides, which is impossible. With $n >= 1$ chords and $k$ crossings of chords, $frak(L)$ contains $1 + n + k$ faces.

  (e) _The case $k = 0$._ The chord nearest to $x$ on $alpha$ is also the nearest one on $beta$, and $x$ and the ends of this chord are the nodes of a triangular face in $frak(L)$. The corresponding step is $tau$-far, so by assumption it has $q = 0$ and is a triangle move. It moves the chord across $x$. The strands of $alpha$ and $beta$ still bound a lens with two corners in the interior of $cal(D)$. It has $n - 1$ chords and one face less, which
  contradicts the minimality.

  (f) _The case $k > 0$._ For a chord $h$ that crosses other chords let $h'$ be the first one that it crosses, starting from $alpha$, and let $nabla(h, h')$ be the triangle bounded by $alpha$, $h$ and $h'$ (@p2-fig-lens (b)). _If $h$ is also the first chord that $h'$ crosses, then $nabla(h, h')$ is a face._ Indeed, no chord crosses its sides on $h$ and $h'$; so a chord that enters it through $alpha$ cannot leave it, and
  a chord has only one end on $alpha$. If $h$ is not the first one, let $h''$ be the first chord that $h'$ crosses. It enters $nabla(h, h')$ through the side on $h'$. It cannot cross the side on $h$, which contains no crossing before $h'$, and it cannot cross $h'$ twice; so it ends on $alpha$ inside $nabla(h, h')$. Then $nabla(h', h'')$ is properly contained in $nabla(h, h')$. Continue with the pair $(h', h'')$. This ends. So there
  is a triangular face in $frak(L)$ with one side on $alpha$ and with the crossing of two chords as opposite corner. The corresponding step is $tau$-far with $q = 0$, and the triangle move takes this crossing to the other side of $alpha$, out of $frak(L)$. The new lens has $k - 1$ crossings of chords and one face less: a contradiction.
]

This is the classical argument with lenses for Steinitz' theorem (see [Grü03, §13.1], [Zie95, Lecture 4]), kept away from one marked face. Every $3$-polytope other than the tetrahedron has a triangle, or its polar has one, by @p2-eq-euler-eight. So the lemma contains the
unmarked statement: every $3$-polytope other than the tetrahedron is transformed into the tetrahedron by finitely many steps, through $3$-polytopes.
Reductions of planar graphs with terminals by $Delta$–$Y$ transformations are studied in [GS11] and in other papers. We did not check whether @p2-lem-rooted, with all intermediate graphs $3$-connected and the marked triangle kept as a face, is contained there.

== Reduction to the simplex by removal moves <p2-sec-reduction>

We first show that moves of a piece away from the seam are moves of the polytope.

#lemma(name: [transfer of moves])[
  Let $P$ be a $4$-polytope with a section $Sigma$ and the pieces $Q_1$, $Q_2$, and let $Q_1$ be not a simplex.
  + Let $v in.not Sigma$ be a simple vertex of $Q_1$. Then $v$ is a simple vertex of $P$, and $Sigma$ is a section of $conv(vert P without {v})$ with the pieces $conv(vert Q_1 without {v})$ and $Q_2$.
  + Let $T != conv Sigma$ be a tetrahedral facet of $Q_1$ that shares no triangle with $conv Sigma$. Then $T$ is a facet of $P$. If no vertex in $T inter Sigma$ is simple in $P$, then the removal move of type II at $T$ transforms $P$ into a polytope with the section $Sigma$ and the pieces $Q'_1$ and
    $Q_2$, where $Q'_1$ is the result of the removal move of type II at $T$ in $Q_1$.
  The hypothesis in (2) holds if the move at $T$ in $P$ has $q = 0$.
] <p2-lem-transfer>

The lemma says that $Sigma$ remains a section and what its pieces are. The set $M(Sigma)$ can become smaller: if a tetrahedral facet $conv(sigma union {v})$ of $Q_1$ was united with a facet of $Q_2$ along the triangle $sigma$, then $sigma$ is a $2$-face after the removal of $v$.

#proof[
  (1) Near $v$ the polytopes $P$ and $Q_1$ coincide, so $v$ is simple in $P$ with the same set $N(v)$ of neighbours. Let $H = aff N(v)$, let $H^+$ be the closed half-space of $H$ that contains $v$ and $H^-$ the other one. By @p2-thm-move, $P' = conv(vert P without {v}) = P inter H^-$ and $Q'_1 = conv(vert Q_1 without {v}) = Q_1 inter H^-$, and $P inter H^+ = Q_1 inter H^+$ is the simplex
  $S = conv(N(v) union {v})$. The set $Q_2 inter S$ lies in $aff Sigma$, which supports $Q_1$ and hence $S$, and $aff Sigma$ does not contain $v$. So $Q_2 inter S$ is contained in the face $S inter aff Sigma$ of $S$, which does not contain $v$ and so lies in $H$. Hence $Q_2 subset H^-$ and $P' = Q'_1 union Q_2$. Since $Q_1$ is not a simplex, $Q'_1$ is $4$-dimensional; it
  contains $conv Sigma$, since $v in.not Sigma$. So $aff Sigma inter P' = conv Sigma$, the relative interior of $conv Sigma$ is interior to $P'$, and no facet of $P'$ contains $Sigma$. A triangle of $conv Sigma$ lies in $partial P$ and in $P'$, so in $partial P'$, and a convex subset of $partial P'$ lies in a facet. The points of $Sigma$ are vertices of $P'$. So $Sigma$ is a section of $P'$ with the pieces $Q'_1$ and $Q_2$.

  (2) We have $T = G inter Q_1$ for a facet $G$ of $P$. It is not cut, since otherwise $T$ would contain a triangle of $conv Sigma$ by @p2-eq-cut-facet. So $T = G$.

  By @p2-thm-move for the polar, the move of type II at a tetrahedral facet $T$ of a $4$-polytope does the following to the incidences: it deletes $T$, deletes the simple vertices of $T$, and adds one vertex $w$, which lies exactly in the four facets adjacent to $T$.

  _In $Q_1$._ No vertex $p in T inter Sigma$ is simple in $Q_1$, because two facets at a simple vertex share a $2$-face, but $T$ and $conv Sigma$ do not. So $Q'_1$ has the vertices of $Sigma$; $conv Sigma$ is still a facet with exactly these vertices, as it is not adjacent to $T$; and the facet adjacent to $conv Sigma$ at a triangle of $Sigma$ is still the same one, up to $w$ and lost vertices outside $Sigma$.

  _In $P$._ By @p2-thm-gluing (1), $P = Gamma(Q_1, conv Sigma, Q_2, conv Sigma, "id", M)$ with the vertex condition. Consider the formal gluing $Gamma' = Gamma(Q'_1, conv Sigma, Q_2, conv Sigma, "id", M)$. _The vertex condition holds for $Gamma'$._ Let $p in Sigma$ have all three triangles in $M$, and let $p$ be simple in $Q_2$ and in $Q'_1$. By the vertex condition for $P$ it is not simple in $Q_1$. So the move has changed the number of
  facets at $p$; hence $p in T$ and $phi_1(p) = 5$. By @p2-lem-light-gluing (1), $phi_P (p) = 5 + 4 - 2 - 3 = 4$, which is excluded by the hypothesis. So by @p2-thm-gluing (2) $Gamma'$ is a polytope with the section $Sigma$ and the pieces $Q'_1$, $Q_2$. _It has the incidences of the result of the move at $T$ in $P$._ The facets adjacent to $T$ in $Q_1$ are not $conv Sigma$, so they are
  the parts in $Q_1$ of the facets adjacent to $T$ in $P$, and $w$ lies in exactly these. A vertex of $T$ outside $Sigma$ is simple in $P$ if and only if it is simple in $Q_1$. A vertex in $T inter Sigma$ is simple neither in $Q_1$ nor, by the hypothesis, in $P$. So the same vertices are deleted.
]

The hypothesis in (2) cannot be omitted. Let $K$ be the $3$-polytope with the vertices $y = (0, 0, 1)$, $v = (1, 0, 1)$, $u = (0, 1, 0)$, $x = (1, 1, 0)$, $d = (0, -1, 0)$, $b = (1, -1, 0)$, $z = (1\/2, 0, -1)$, a triangular prism with a pyramid with the top $z$ on the quadrilateral $u x b d$, and let $P = pyr(K)$ with the apex $a$; this is the type 8-50. The set $Sigma = {x, y, a, b}$ is a section. Its
pieces are the pyramid $Q_1$ over the octahedron with the vertices of $K$ other than $v$, and the simplex $Q_2$ on $Sigma union {v}$. The tetrahedron $T$ on ${y, u, d, a}$ is a facet of $Q_1$ and of $P$ that shares only the edge $y a$ with $conv Sigma$. In $Q_1$ the vertex $y$ lies in five facets, but in $P$ it is simple, with the neighbours $a$, $v$, $u$, $d$. So the move at $T$ in $P$ has $q = 1$ and deletes $y$, and $Sigma$ is not a section of the result. The move at $T$ in $Q_1$ keeps $y$; in the
result $Q'_1$ the vertex $y$ is simple, and the formal gluing $Gamma'$ in the proof violates the vertex condition at $y$. (The program `code/part-2/examples.py` checks this example with exact coordinates.)

#lemma(name: [moves of building blocks])[
  + Let $K$ be a $3$-polytope other than the tetrahedron and $T = pyr(tau)$ a tetrahedral facet of $pyr(K)$. The $tau$-far steps on $K$ are removal moves of $pyr(K)$, at simple vertices outside $T$ or at tetrahedral facets other than $T$ that share no triangle with $T$. The result is the pyramid over the result of the step, and $T$ is again the pyramid over $tau$.
  + After the removal move of type II at the facet $T_1$ of $hyp$ the vertex $12$ is simple, and $T_2$ is a tetrahedral facet that contains it. $T_2$ still has no triangle in common with $T_5$.
] <p2-lem-block-moves>

#proof[
  (1) is @p2-prop-pyr-moves. (2) The vertex $12$ lies in $T_1$, $T_2$, $O_3$, $O_4$, $O_5$, and $T_1$ is deleted. No vertex of $hyp$ is simple, so no vertex is deleted. $T_2$ is not adjacent to $T_1$, so it stays as it is.
]

#theorem(name: [reduction to the simplex])[
  Every elementary $4$-polytope is transformed into the $4$-simplex by finitely many removal moves. More precisely, from every elementary $4$-polytope other than the simplex one reaches by flips a polytope that has a removal move with $q >= 1$. So a $4$-polytope is elementary if and only if it is reduced to the simplex by removal moves.
] <p2-thm-reduction>

#proof[
  "If" holds because removal moves preserve $g_2$ (@p2-thm-move). The first statement follows from the second by induction on $lev$, since a move with $q >= 1$ lowers $lev$, and $lev = 0$ only for the simplex. Suppose that the second statement fails for $P_0$. Then every polytope that is reached from $P_0$ by removal moves is in the flip class $cal(C)$ of $P_0$, and
  $ #stmt[all removal moves of all members of $cal(C)$ have $q = 0$.] $ <p2-eq-only-flips>
  The same holds for the class $cal(C)^*$ of the polars. All members have $lev > 0$.

  Call a set $FF$ of pairwise non-crossing sections of $P in cal(C) union cal(C)^*$ _admissible_ if every piece is a simplex, a pyramid over a $3$-polytope, or $hyp$. Admissible sets exist: take $FF$ maximal (@p2-lem-tree (4), @p2-cor-classification). Choose $P in cal(C) union cal(C)^*$ and an admissible set $FF$ for $P$ such that $abs(FF)$ is minimal.

  _The case $FF = emptyset$._ $P$ is not a simplex. If $P = hyp$, then after the move at $T_1$ the move at $T_2$ has $q >= 1$ (@p2-lem-block-moves (2)), a contradiction. If $P = pyr(K)$, then $K$ or $K^*$ has a triangle, by @p2-eq-euler-eight. Pass to $P^* = pyr(K^*)$ if necessary, and let $tau$ be the triangle. By @p2-lem-rooted some sequence of steps leads to a step with $q >= 1$. It is a sequence of removal moves of $P$ with
  the same $q$ (@p2-prop-pyr-moves), a contradiction.

  _The case $FF != emptyset$._ Let $B$ be a leaf with the seam $conv Sigma$, and $Q$ the piece of $P$ at $Sigma$ on the other side.

  (a) _$B$ is a simplex, with the vertex $v in.not Sigma$._ Then $v$ is simple in $P$, and the move at $v$ leads to $Q$ (@p2-lem-levels (2)). It has $q = 0$, so $Q in cal(C) union cal(C)^*$. The sections in $FF without {Sigma}$ are sections of $Q$ (@p2-lem-sections-of-pieces) and give the other pieces. So $FF without {Sigma}$ is admissible for $Q$, which contradicts the minimality.

  (b) _$B = hyp$._ We may assume that $conv Sigma = T_5$. The facet $T_1$ of $B$ shares no triangle with $T_5$, so it is a facet of $P$. The move at $T_1$ in $P$ has $q = 0$, and by @p2-lem-transfer (2) its result $P_1$ has the section $Sigma$, with the pieces $B'$ and $Q$, where $B'$ is the result of the move at $T_1$ in $B$. By @p2-lem-block-moves (2) and @p2-lem-transfer, applied to $P_1$, $T_2$ is a facet of $P_1$, and the vertex
  $12 in.not Sigma$ is simple in $P_1$. So the move of $P_1$ at $T_2$ has $q >= 1$, a contradiction.

  (c) _$B = pyr(K)$, and $K$ is not a tetrahedron._ Then $conv Sigma = pyr(tau)$ for a triangle $tau$ of $K$. Take the sequence of $tau$-far steps from $K$ to a tetrahedron of @p2-lem-rooted, with the intermediate $3$-polytopes $K_i$. By @p2-lem-block-moves (1) and @p2-lem-transfer these steps are, one after the other, removal moves of the current polytope, which lies in $cal(C) union cal(C)^*$ and has the section $Sigma$ with the pieces $pyr(K_i)$ and $Q$. Here @p2-lem-transfer (2) applies because
  all moves of the current polytope have $q = 0$. (The number $q$ of the step on $K_i$ may be positive, since facets of $B$ can be united with facets of $Q$; this does not matter.) At the end the piece on the side of $B$ is a simplex. The members of $FF without {Sigma}$ are sections of $Q$. So they are sections of the new polytope, and they cross neither $Sigma$ nor each other (@p2-lem-sections-of-pieces; crossing is decided by the
  same hyperplanes). So the new polytope has an admissible set with $abs(FF)$ members and a leaf that is a simplex, and (a) gives a contradiction.
]

Here the only operations are removal moves; neither splittings nor a passage to the polar are used as steps. Polarity enters the proof only in this way: if a member of $cal(C)^*$ has a move with $q >= 1$, then so has a member of $cal(C)$. In particular we have the weaker statement in which splittings are allowed, that
is, every elementary $4$-polytope can be reduced to simplices by removal moves and the replacement of a connected sum along a simplex, or of a polytope whose polar is one, by the summands, respectively by the polars of the summands of the polar. In a reduction of a connected sum by the moves of its summands the difficulty is a simple vertex of a summand that lies in the common tetrahedron $T$, since it is not simple in the sum. @p2-lem-rooted avoids it: moves near the
common tetrahedron are never used.

#corollary(name: [generation by gluings and polarity])[
  Every flip class of elementary types other than the simplex contains a type $P$ such that $P$ or $P^*$ has a reducing section. Equivalently, every elementary type of a $4$-polytope is obtained from simplices by formal gluings with the vertex condition and polarity.
] <p2-cor-generation>

#proof[
  By @p2-thm-reduction every flip class other than that of the simplex has a member with a removal move with $q >= 1$. By @p2-lem-levels (2) this member or its polar has a section with $m = 4 - q <= 3$, which is reducing. This is the first statement. The two statements are equivalent by @p2-thm-generation (3).
]

Read backwards, @p2-thm-reduction says more: every elementary $4$-polytope arises from the simplex by gluing one simplex at a time with the vertex condition, and polarity.

== Flag-peelability <p2-sec-peelable>

We use the notions of @p1-sec-peel for $d = 4$: flag-independent sets, the incidence graph $I(cal(P))$ and flag-peelable types. Recall that a set of at most three vertices of a facet, or of at most three facets through a vertex, is always flag-independent, and that $cal(P)$ is flag-peelable if the vertices and facets can be deleted one at a time, each with a flag-independent set of remaining neighbours in $I(cal(P))$. Independence refers to the faces of $P$ and not to the remaining nodes. Two criteria follow directly from the definition.
$ #stmt[Four facets $G_1, ..., G_4$ through a vertex are flag-independent if some vertex of $P$ lies in $G_1$, $G_2$, $G_3$ and not in $G_4$.] $ <p2-eq-peel-facets>
$ #stmt[Four vertices $x_1, ..., x_4$ of a facet are flag-independent if some facet of $P$ contains $x_1$, $x_2$, $x_3$ and not $x_4$.] $ <p2-eq-peel-vertices>

#lemma(name: [a count in $3$-polytopes])[
  Let $K$ be a $3$-polytope other than the tetrahedron, $tau$ a triangular face of $K$, and $J_0$ the set of the three vertices of $tau$ and the three faces that share an edge with $tau$. Let $J != emptyset$ be a set of nodes of the vertex–face incidence graph $I(K)$ that does not contain $tau$ or a node of $J_0$. Then some node of $J$ has at most three neighbours in $J union J_0$. The same holds
  with $J_0 = emptyset$ and any non-empty set $J$ of nodes.
] <p2-lem-peel-count>

#proof[
  A planar bipartite graph with $n >= 3$ nodes has at most $2 n - 4$ edges. Let $e(J)$ be the number of edges of $I(K)$ in $J$, and $e(J, J_0)$ the number of edges between $J$ and $J_0$. The subgraph on $J union J_0 union {tau}$ has $abs(J) + 7$ nodes, and at least $9$ of its edges are not at $J$: $tau$ has three neighbours in $J_0$, and each of the three vertices of $tau$ lies in two of the
  three faces in $J_0$. So $e(J) + e(J, J_0) <= 2 (abs(J) + 7) - 4 - 9 = 2 abs(J) + 1$. No node of $J$ is a neighbour of $tau$. If every node of $J$ has at least four neighbours in $J union J_0$, then
  $ 4 abs(J) <= 2 e(J) + e(J, J_0) <= 2 abs(J) + 1 + e(J) . $
  For $abs(J) >= 3$ we have $e(J) <= 2 abs(J) - 4$, which gives $4 abs(J) <= 4 abs(J) - 3$. For $abs(J) <= 2$ we have $e(J) <= abs(J) - 1$, which gives $4 abs(J) <= 3 abs(J)$. Both are false. For $J_0 = emptyset$ we would have $4 abs(J) <= 2 e(J) <= 4 abs(J) - 8$ if $abs(J) >= 3$, and the case $abs(J) <= 2$ is clear.
]

#theorem(name: [flag-peelability])[
  Every elementary $4$-polytope is flag-peelable.
] <p2-thm-peelable>

The proof deletes the vertices and facets piece by piece, from the leaves of the tree of pieces to a root. A facet is deleted in the stage of the piece nearest to the root among those that it meets in its relative interior (@p2-fig-peel (a)). Such a piece may contain only a triangle of the facet; @p2-ex-degenerate, after the proof, is a small example, shown in @p2-fig-peel (b).

#fig-peel() <p2-fig-peel>
#v(0.6em)

#proof[
  We delete the nodes of $I(P)$ one at a time, each with a flag-independent set of remaining neighbours. Let $FF$ be a maximal set of pairwise non-crossing sections, so that all pieces are building blocks (@p2-lem-tree (4), @p2-cor-classification), and choose one piece as the root of the tree of pieces. For a piece $B$ other than the root let $Sigma_B$ be the member of $FF$ that separates $B$ from the root and gives a seam of $B$. A piece is _below_ $B$ if the path from it to the root passes $B$, and _above_ $B$ if it lies on the path
  from $B$ to the root.

  _The top of a facet._ For a facet $G$ of $P$ let $supp(G)$ be the set of the pieces that contain a relative interior point of $G$. It is connected in the tree. Indeed, if $p, p' in relint G$ lie in two pieces, the segment $p p'$ lies in $relint G$ and has a point in $conv Sigma$ for every $Sigma in FF$ on the path between them; so it has a point in every piece of the path. The _top_ of $G$ is the piece of $supp(G)$ nearest to the root. It is
  unique.

  _Degenerate facets._ Let $B in supp(G)$ and $dim(G inter B) < 3$. We claim that $G inter B$ is one triangle $sigma$, and that $aff Sigma inter G = sigma$ for every seam $conv Sigma$ of $B$ that contains a point of $relint G inter B$. Near a point $p in relint G inter B$ the set $G inter B$ is cut out of $G$ by the planes $aff Sigma inter aff G$ for the seams $conv Sigma in.rev p$ of $B$. For
  such a $Sigma$ the set $sigma_Sigma = conv Sigma inter G$ is a triangle in $M(Sigma)$ with $p$ in its relative interior (@p2-prop-cut (3)). If $sigma_Sigma$ and $sigma_(Sigma')$ were in different planes, $sigma_(Sigma')$ would have vertices strictly on both sides of $aff sigma_Sigma$, and $Sigma$, $Sigma'$ would cross. So all these planes are equal. As $G inter B$ has dimension less than $3$ near $p$, it is contained in this plane, and it is
  $sigma$. In this case we call $G$ _degenerate at_ $B$.

  _The order._ We treat the pieces from the leaves to the root, a piece after all pieces below it. In the stage of $B$ we delete the facets with top $B$ and the vertices of $B$ that are not in $Sigma_B$; for the root, all vertices of $B$. We begin with the facets with top $B$ that are degenerate at $B$. By (i) below, their remaining vertices lie in the triangle $G inter B$, so there are at most three.

  _What is left in the stage of $B$._ At its beginning the vertices strictly below the seams of $B$ other than $conv Sigma_B$, and all facets with a top below $B$, are deleted. So the following holds.

  (i) _If $G$ has top $B$, its remaining vertices are in $B$_, hence in $G inter B$. A vertex of $G$ strictly on the side of $Sigma_B$ that contains the root would put a piece above $B$ into $supp(G)$, and the vertices strictly behind the other seams are deleted.

  (ii) _After the deletion of the facets with top $B$ that are degenerate at $B$: if $v in vert B without Sigma_B$, every remaining facet $G in.rev v$ meets $B$ in a facet $G inter B$ of $B$ that is not a seam._ The pieces that contain $v$ are $B$ or below $B$, so $supp(G)$ contains one of them. The top of $G$ is not below $B$, since $G$ is not deleted; so $B in supp(G)$. Suppose that $G$ is degenerate at $B$. Then its
  top is above $B$, so $relint G$ has a point in $conv Sigma_B$, and $G inter B = aff Sigma_B inter G subset conv Sigma_B$. But $v in G inter B$ and $v in.not Sigma_B$, a contradiction. So $G inter B$ is $3$-dimensional.

  (iii) _The remaining facets with a $3$-dimensional part in $B$ and top above $B$ are cut by $Sigma_B$._ Such a facet $G$ has a vertex strictly on the side of $B$, since $G inter B$ is $3$-dimensional. It also has one strictly on the other side: otherwise $aff Sigma_B$ would support $G$, and no relative interior point of $G$ would lie in a piece above $B$. So their parts in $B$ share a triangle with $conv Sigma_B$ by @p2-eq-cut-facet.

  From here on only the facets that are not degenerate at $B$ matter: by (ii) the others are not neighbours of a vertex that is deleted in this stage. Different facets of $P$ with $3$-dimensional parts in $B$ give different facets of $B$, and $u in G$ if and only if $u in G inter B$, for $u in vert B$. So @p2-eq-peel-facets and @p2-eq-peel-vertices can be verified with the vertices of $B$ and the facets of $B$ that are not seams. We first delete the vertices in $vert B without Sigma_B$ and the facets
  with top $B$ whose part in $B$ shares no triangle with $conv Sigma_B$. After this, a facet with top $B$ whose part shares the triangle $sigma$ with $conv Sigma_B$ has only vertices of $sigma$ left, at most three, and can be deleted. For the root there is no $Sigma_B$.

  _$B$ is a simplex._ If $B$ is not the root, there is one vertex $v in.not Sigma_B = {p_1, ..., p_4}$. At most four facets are left at $v$, with the parts $B without {p_i}$. If there are four, $p_4$ lies in three of them and not in the fourth, so @p2-eq-peel-facets applies. All facets of $B$ other than the seam share a triangle with $conv Sigma_B$. If $B$ is the root, every vertex lies in at most four remaining facets, which are independent
  in the same way; delete the vertices and then the facets.

  _$B = pyr(K)$ with the apex $a$, and $K$ is not a tetrahedron._ Then $K$ is not a seam, so $K = G_K inter B$ for a facet $G_K$ of $P$. Let $B$ be not the root. Then $conv Sigma_B = pyr(tau)$ for a triangle $tau$ of $K$, $a in Sigma_B$, and $K$ shares the triangle $tau$ with it. The facets of $B$ that share a triangle with $pyr(tau)$ are $K$ and the pyramids over the three faces that share an edge with $tau$. So the nodes that are to be deleted first form a set $J$ of nodes of
  $I(K)$ as in @p2-lem-peel-count, where a face $R$ stands for the facet $pyr(R)$. While $J != emptyset$, delete a node with at most three neighbours in $J union J_0$. For a _vertex_ $v$ of $K$ the remaining facets are $G_K$ and at most three with parts $pyr(R_1)$, $pyr(R_2)$, $pyr(R_3)$; the vertex $a$ lies in the last three and not in $G_K$, so @p2-eq-peel-facets applies. For a _facet_ with the part $pyr(R)$ the remaining vertices are $a$ and at most
  three vertices of $K$; these three lie in $G_K$ and $a$ does not, so @p2-eq-peel-vertices applies. If $B$ is the root, do the same with $J_0 = emptyset$ and all nodes of $I(K)$; afterwards delete $G_K$, which has no vertices left, and $a$.

  _$B = hyp$._ Let $B$ be not the root, and $conv Sigma_B = T_5$. The octahedra are not seams; $O_1, ..., O_4$ share a triangle with $T_5$, and $O_5$ does not. First delete the facets with part $T_i$, $i <= 4$, as far as they exist, since $T_i$ may be a seam. For $T_1$ the remaining vertices are among $12$, $13$, $14$, $15$; the first three lie in $O_5$, and $15$ does not, so
  @p2-eq-peel-vertices applies; the same holds for $T_2$, $T_3$, $T_4$. Then every vertex $i j$ with $i < j <= 4$ lies in at most three remaining facets, those with the parts $O_k$, $k != i, j$. Delete these six vertices. Then the facet with the part $O_5$ has no vertices left. If $B$ is the root, treat $T_5$ in the same way ($15$, $25$, $35$ lie in $O_4$ and $45$ does not), then delete all ten vertices and then the octahedra.

  After the stage of the root everything is deleted.
]

#example(name: [a degenerate facet])[
  Degenerate facets occur, and the set of the pieces that a facet meets in dimension $3$ need not be connected. Let $P$ be the pyramid with apex $2$ over the triangular prism with the triangles $016$ and $345$; its facets are $01234$, $0126$, $013456$, $02456$, $12356$, $2345$. The vertices $0$ and $5$ are simple, with the neighbours $1, 2, 4, 6$ and $2, 3, 4, 6$. These are two sections that do not cross. The tree is a path: the simplex $01246$, the simplex $12346$ in the middle, and the simplex
  $23456$. The facet $02456$ meets the two leaves in the tetrahedra $0246$ and $2456$, but the piece in the middle only in the triangle $246$ (@p2-fig-peel (b)). If the piece in the middle is the root, it is the top of this facet.
] <p2-ex-degenerate>

For a flag-peelable type every realization has linearly independent incidence equations, by @p1-prop-peel, a special case of [RSZ20, Thm 3.17]. So @p2-thm-peelable gives a second proof of $c = 0$ for elementary $4$-polytopes (@p2-thm-rs (1)). It uses the decomposition theorem, so it is not shorter than the first one. The theorem gives an order for $P$, but it does not say that peelability passes from two polytopes to an arbitrary gluing of
them: a facet of $Q_2$ adjacent to the common tetrahedron can be flag-independent in $Q_2$ only because this tetrahedron is a facet of $Q_2$, and it is not a facet of the gluing.

== Polytopes with only sections of flip kind <p2-sec-flip-only>

#theorem(name: [only sections of flip kind])[
  Let $P$ be an elementary $4$-polytope all of whose sections are of flip kind; $P$ may have no section. Then $P$ is a simplex, a pyramid, $hyp$ or $hyp^*$.
] <p2-thm-flip-only>

#proof[
  If $P$ has no section, use @p2-cor-classification. Otherwise let $FF != emptyset$ be a maximal set of pairwise non-crossing sections. For $Sigma in FF$ one of the two pieces of $P$ at $Sigma$ is a simplex. It has no section, so it is a piece of $P$ at $FF$, and it is a leaf. So every edge of the tree has a simplex that is a leaf at one end, and the tree is a star, with a centre $B$ and the leaves $S_i = conv(Sigma_i union {w_i})$, $i = 1, ..., k$, $k >= 1$. (For $k = 1$ let $B$ be the piece other than $S_1$.) The $conv Sigma_i$ are the
  seams of $B$. By hypothesis $m(Sigma_i) = 4$: every triangle of $conv Sigma_i$ lies in exactly one facet of $P$, and this facet has vertices strictly on both sides of $Sigma_i$. So
  $ #stmt[if a triangle $sigma$ of $conv Sigma_i$ lies in a facet $G$ of $P$, then $w_i in G$.] $ <p2-eq-flip-star>

  _$B$ is a pyramid or a simplex, and some facet $B_0$ of $B$ that contains all vertices of $B$ but one, $a$, is not a seam._ Let $B_0 = G inter B$. Every other facet of $B$ contains $a$. A seam $conv Sigma_i$ shares a triangle with $B_0$. This is clear if $B$ is a simplex, and if $B$ is a pyramid that is not a simplex, then $conv Sigma_i = pyr(tau)$ with $tau subset B_0$. So $w_i in G$ for all $i$, by @p2-eq-flip-star. Hence $G$ contains all vertices of $P$ except $a$, and $P$ is a pyramid.
  This covers $B = pyr(K)$ with $K$ not a tetrahedron, and $B$ a simplex with $k <= 4$.

  _$B$ is a simplex with the vertices $p_1, ..., p_5$, and $k = 5$._ Let $Sigma_i = vert B without {p_i}$. The four facets of $P$ at $w_i$ contain the four triangles of $Sigma_i$. Every facet of $P$ meets some piece in dimension $3$, and all facets of $B$ are seams, so every facet of $P$ contains some $w_i$. For $i != j$ the triangle $sigma_(i j) = vert B without {p_i, p_j}$ lies in one facet $G_(i j)$, which contains $w_i$ and $w_j$ by @p2-eq-flip-star. The four facets
  at $w_i$ are the $G_(i j)$, $j != i$; so $P$ has exactly the ten facets $G_(i j)$. The set $G_(i j) inter B$ is a proper face of $B$ that contains $sigma_(i j)$ and is not a facet of $B$, so it is $sigma_(i j)$. The four facets at $w_l$ contain different triangles of $Sigma_l$; so $w_l in G_(i j)$ only if $l in {i, j}$. So $G_(i j)$ has the vertices $w_i$, $w_j$ and $p_l$, $l != i, j$. So $w_i$ lies in the four facets $G_(i j)$, $j != i$, and
  $p_l$ in the six facets $G_(i j)$ with $l != i, j$. This is the incidence structure of $hyp^*$, where the facet $G_(i j)$ corresponds to the vertex $i j$ of $hyp$, $w_i$ to $T_i$ and $p_l$ to $O_l$.

  _$B = hyp$._ The $conv Sigma_i$ are among $T_1, ..., T_5$. Suppose that $k >= 2$, with the seams $T_1$ and $T_2$ and the leaves $S_1$ and $S_2$ there. The facets of $B$ at the vertex $12$ are $T_1$, $T_2$, $O_3$, $O_4$, $O_5$. A facet of $P$ that contains $12$ meets one of the pieces $B$, $S_1$, $S_2$ at $12$ in dimension $3$, as the other leaves do not contain $12$. If it meets $S_1$ in dimension $3$, it contains a triangle of $T_1$ at $12$. The three triangles of $T_1$ at $12$ lie in
  $O_3$, $O_4$, $O_5$, and each triangle of $T_1$ lies in one facet of $P$ only; so the facet is one of the facets $G$ with $G inter B in {O_3, O_4, O_5}$. The same holds for $S_2$. So $12$ lies in only three facets of $P$, a contradiction. Hence $k = 1$, with the seam $T_1$, say. Then the vertex $12$ lies in $T_2$ and in the three facets that contain $O_3$, $O_4$, $O_5$ and in no others, so it is simple in $P$. The facet $T_2$ shares no triangle with $T_1$, so it is a facet of $P$. So the removal move at $12$ has $q >= 1$, and
  the neighbours of $12$ are a section with $m = 4 - q <= 3$ (@p2-lem-levels (2)). It is not of flip kind, a contradiction.
]

#corollary(name: [the section-irreducible types])[
  The section-irreducible elementary $4$-polytopes, that is, those for which all sections of $P$ and of $P^*$ are of flip kind, are exactly the simplex, the pyramids over the section-irreducible $3$-polytopes other than the tetrahedron (@p2-prop-irreducible), $hyp$ and $hyp^*$.
] <p2-cor-section-irreducible>

#proof[
  Use @p2-thm-flip-only. A pyramid $pyr(K)$ is section-irreducible if and only if $K$ is (@p2-thm-pyr-sections (5), (6)), and $hyp$ and $hyp^*$ are section-irreducible by @p2-thm-hypersimplex.
]

== Rational realizations <p2-sec-rational>

Kalai conjectures that every elementary polytope, that is, every $d$-polytope with $g_2 = 0$ for any $d$, "can be realized with rational coordinates" [Kal94, Conj. 11, last sentence]. For $d = 3$ this is Steinitz' theorem. For $d = 4$ we prove it in a stronger form.

#theorem(name: [rational realizations are dense])[
  Let $cal(P)$ be the type of an elementary $4$-polytope. The realizations of $cal(P)$ with rational vertices are dense in $RR(cal(P))$. In particular $cal(P)$ has a rational realization.
] <p2-thm-rational>

#proof[
  (a) _$cal(P)$ has this property if and only if $cal(P)^*$ has it._ Let $vb(x) in RR(cal(P)^*)$, and let $cal(P)$ have the property. Choose a rational point $vb(s)$ such that $vb(x) - vb(s)$, the translate by $-vb(s)$, has the origin in its interior. The polar of $vb(x) - vb(s)$ is a realization of $cal(P)$. Polarity is continuous on the realizations with the origin in the interior: each vertex of the polar is the solution of the linear equations for four affinely independent vertices of a facet. Approximate this realization by a rational realization of $cal(P)$ with the origin in the interior. The polar of
  the latter is rational and near $vb(x) - vb(s)$, and adding $vb(s)$ gives a rational realization near $vb(x)$.

  (b) By @p2-thm-reduction and induction on the number of moves it is enough to show: _if $P' = conv(vert P without {v})$ for a simple vertex $v$ of $P$ and the type of $P'$ has the property, then so has the type of $P$._ For the simplex the property is clear, and moves of type II are treated with (a). Let $vb(x)$ be a realization of $cal(P)$, $vb(v)$ its point for the simple vertex, and $vb(x)'$ the realization of $cal(P)'$ on the other vertices. Let $F_1, ..., F_4$ be the facets of $P$ at $v$, the last $q$ of them
  tetrahedra and the others not. For $i <= 4 - q$ the set $F_i without {v}$ is a facet of $P'$ (@p2-thm-move). Let $vb(y)'$ be a rational realization of $cal(P)'$ near $vb(x)'$, and let $A(vb(y)')$ be the intersection of the hyperplanes of its facets $F_i without {v}$, $i <= 4 - q$, where $A = bb(R)^4$ if $q = 4$. At $vb(x)'$ these hyperplanes are linearly independent, since $F_1, ..., F_4$ are the facets at a simple vertex. So near $vb(x)'$ the affine space
  $A(vb(y)')$ depends continuously on $vb(y)'$, has dimension $q$, and is rational. As $vb(v) in A(vb(x)')$, there is a rational point $vb(v)' in A(vb(y)')$ near $vb(v)$.

  We check with @p2-thm-rs (3) that $(vb(y)', vb(v)')$ is a realization of $cal(P)$ if it is near enough to $vb(x)$. For a facet of $cal(P)$ that does not contain $v$, the hyperplane of the same facet of $vb(y)'$ contains exactly the right points of $vb(y)'$, and $vb(v)'$ is strictly on the correct side, by continuity. For $F_i$ with $i <= 4 - q$ the hyperplane of the facet $F_i without {v}$ of $vb(y)'$ contains $vb(v)'$, and all other points are strictly on one side. For $i > 4 - q$ the facet $F_i$ has four vertices. They
  span a hyperplane near that of $F_i$ in $vb(x)$, and all other points are strictly on one side, by continuity.
]

The existence of one rational realization also follows from the decomposition theorem: the building blocks have rational realizations, the pyramids by Steinitz' theorem, and the construction in the proof of @p2-thm-gluing can be made with rational choices. That $RR(cal(P))$ is smooth and cut out by independent equations with rational coefficients (@p2-thm-rs) does not give a rational point. That every elementary $d$-polytope, $d >= 5$, has a rational realization is proved in Part IV (@p4-thm-rational). We say nothing about the other
two sentences of [Kal94, Conj. 11], which concern the inequality $g_2 >= 0$ and its equality case for abstract polytopes.

== The number of light elements <p2-sec-light-count>

In this subsection we prove @p2-thm-four-light. It depends on the classification, but not on the way in which the classification was proved. The proof looks at the pieces that are not leaves of the tree of pieces.

Let $P$ be elementary and not a simplex, and $FF$ a maximal set of pairwise non-crossing sections. The pieces are building blocks, and their facets are seams and parts $G inter B$ of facets $G$ of $P$ (@p2-lem-tree). By @p2-eq-cut-facet two parts on the two sides of a seam $conv Sigma$ that share a triangle $t$ of $Sigma$ belong to the same
facet of $P$ if and only if $t in M(Sigma)$. A leaf that is a simplex is the simplex $conv(Sigma union {w})$ with the seam $conv Sigma$ and a vertex $w$. Then $w$ is a simple vertex of $P$, and $t union {w}$ is a tetrahedral facet of $P$ for each of the $4 - m(Sigma)$ triangles $t in.not M(Sigma)$ of $Sigma$. Let $conv Sigma$ be a seam of a piece $B$. We call it _closed at_ a
vertex $v in Sigma$, as seen from $B$, if the piece on the other side is a leaf and a simplex and all three triangles of $Sigma$ that contain $v$ are in $M(Sigma)$. It is _closed_ if it is closed at all its vertices, that is, if in addition $m(Sigma) = 4$.

#lemma(name: [vertices that lie only in closed seams])[
  Let $v$ be a vertex of a piece $B$ such that all seams of $B$ that contain $v$ are closed at $v$, and let $s$ be their number.
  + If $B$ is a simplex, then $s in.not {1, 2}$; and if $s = 3$, then $v$ is simple in $P$.
  + Let $B = pyr(K)$, where $K$ is not a tetrahedron, and let $v$ be a vertex of $K$ of degree $4$ in $K$. If $s = 1$, or $s = 3$, or $s = 2$ and the triangles of $K$ in the two seams share an edge, then $v$ is simple in $P$. The case that $s = 2$ and the two triangles share only the vertex $v$ is impossible.
] <p2-lem-closed-seams>

#proof[
  Only $B$ and the leaves at the seams through $v$ contain $v$, because all seams between $B$ and a piece that contains $v$ contain $v$, and closed seams lead to leaves. If a facet $G$ of $P$ with $v in G$ has parts in two of these pieces, then the seam between them contains $v$ and cuts $G$ in a triangle that contains $v$. So the facets of $P$ through $v$ correspond to classes of the following $3$-dimensional sets: the facets of $B$ through $v$ that are not seams, and for each seam $conv Sigma$ through $v$, with the leaf $conv(Sigma union {w})$, the three tetrahedra $t union {w}$ with
  $v in t subset Sigma$. The classes are generated by the relation that two sets on different sides of a seam share a triangle of this seam. We count them; the number is at least $4$, and $v$ is simple if it is $4$.

  (1) Any two of the four facets of $B$ through $v$ share a triangle that contains $v$. If this triangle $t$ lies in one seam and one facet that is not a seam, the tetrahedron $t union {w}$ belongs to the class of the latter. If it lies in two seams, the two tetrahedra on $t$ form a class. So there are $(4 - s) + s (s - 1) \/ 2$ classes, that is, $4, 3, 3, 4, 6$ for $s = 0, 1, 2, 3, 4$.

  (2) The seams through $v$ are pyramids $pyr(R)$ over triangles $R$ of $K$. One class consists of $K$ and the tetrahedra $R union {w}$ for these triangles. All other sets contain the edge $a v$, where $a$ is the apex, and they are arranged cyclically around it: the seam $pyr(R)$ with $R = v e e'$ is replaced by the two tetrahedra $w v a e$ and $w v a e'$, which are separated by the triangle $a v w$; this triangle lies in no seam. Let $e$ be a neighbour of $v$ in $K$. The triangle $a v e$ separates two different classes if and only if none of the two
  facets $pyr(R)$ of $B$ at this triangle is a seam. So the number of the classes around $a v$ is $s$ plus the number of the edges $v e$ of $K$ that lie in no triangle of a seam, if this number is positive. For degree $4$ it is $1 + 2$ for $s = 1$; $2 + 1$ for $s = 2$ if the two triangles share an edge, and $2 + 0$ otherwise; and $3 + 0$ for $s = 3$. With the class of $K$ there are $4$, $4$, $3$ and $4$ classes.
]

#lemma(name: [marked triangles])[
  Let $K$ be a $3$-polytope other than the tetrahedron without triangular section, and $cal(H)$ a set of $j$ triangular $2$-faces of $K$, $1 <= j <= 4$. Let
  - $n_"far"$ be the number of the triangles of $K$ that are not in $cal(H)$ and share no edge with a member of $cal(H)$;
  - $n_4$ the number of the vertices of degree $4$ that lie in exactly one member of $cal(H)$, or in exactly two members and these share an edge;
  - $kappa$ the number of the triangles not in $cal(H)$ all of whose edges are edges of members of $cal(H)$.
  Then $n_"far" + n_4 >= 8 - j - kappa$. Moreover $kappa = 0$ for $j <= 2$, and $kappa <= j$. If $kappa = j = 4$, then $K$ is the octahedron, and every vertex lies in exactly two members of $cal(H)$, which share only this vertex.
] <p2-lem-marked-triangles>

#proof[
  All degrees are at least $4$ (@p2-thm-pyr-sections (4)), so by @p2-eq-euler-eight $K$ has at least $8 + sum_v (deg v - 4)$ triangles. Let $n$ be the number of the triangles that are in $cal(H)$ or share an edge with a member of $cal(H)$. For a vertex $v$ in $s_v >= 1$ members of $cal(H)$ consider the cyclic order of the $2$-faces at $v$. Between consecutive members of $cal(H)$ there are
  $s_v$ _gaps_, and their lengths, the numbers of $2$-faces in them, have the sum $deg v - s_v$. Let $o_v$ be the number of the gaps of length $0$ or $1$.

  _We have $n <= 4 j - sum_v o_v + kappa$._ The members of $cal(H)$ have $3 j$ sides. If the $2$-faces beyond these sides were $3 j$ different triangles not in $cal(H)$, then $n$ would be $4 j$. A common edge of two members makes two sides useless, and it is a gap of length $0$ at each of its two ends. A $2$-face $X in.not cal(H)$ with $i >= 2$ edges on members of $cal(H)$ is counted at most once instead of $i$ times, and it is a gap of length $1$ at each vertex at which both of its edges are
  on members. There are at most $i - 1$ such vertices if $X$ has more than $i$ edges, and $i$ if it has $i$ edges. If it has $i$ edges and is not a triangle, it is not counted at all. So a correction by $1$ is needed only for the $kappa$ triangles. (If $s_v = 1$, the only gap has length $deg v - 1 >= 3$.)

  _We have $deg v - 4 + o_v >= s_v$, except that the left side may be $s_v - 1$ if $v$ is counted by $n_4$._ Here $s_v <= 4$. If $deg v = 4$, then $o_v = 0$ for $s_v = 1$, and for $s_v = 2$ with gaps of lengths $2$, $0$ we have $o_v = 1$; these vertices are counted by $n_4$. For $s_v = 2$ with the gaps $1$, $1$, and for $s_v = 3, 4$, we have $o_v = s_v$. Let $deg v >= 5$. The case $s_v = 1$ is clear. There are $s_v - o_v$ gaps of length at least $2$, so
  $deg v >= s_v + 2 (s_v - o_v)$. For $s_v = 2$ only $o_v = 0$ has to be considered, and then $deg v >= 6$. For $s_v = 3$ we need $deg v + o_v >= 7$; this holds for $o_v >= 2$, and for $o_v = 0, 1$ we have $deg v >= 9, 7$. For $s_v = 4$ we need $deg v + o_v >= 8$; for $o_v <= 1$ we have $deg v >= 10$, for $o_v = 2$ $deg v >= 8$, for $o_v = 3$ $deg v >= 6$, and for $o_v = 4$ we use $deg v >= 5$.

  Since $sum_v s_v = 3 j$, we get
  $ n_"far" >= 8 + sum_v (deg v - 4) - 4 j + sum_v o_v - kappa >= 8 - 4 j + 3 j - n_4 - kappa , $
  where the vertices with $s_v = 0$ contribute non-negative terms.

  A triangle counted by $kappa$ has its three edges on three different members of $cal(H)$, because two different $2$-faces share at most one edge, and it uses three of the $3 j$ sides; each side is used at most once. So $kappa = 0$ for $j <= 2$, and $kappa <= j$. If $kappa = j = 4$, the four members and the four triangles form a closed surface. So they are all $2$-faces of $K$. The degrees are at least $4$ and have the sum $24$, and $K$ has $6$ vertices; so all degrees are $4$, and $K$ is the octahedron. Every edge lies in one member of $cal(H)$ and in one other triangle, so they alternate around
  every vertex.
]

Now let $B$ be a piece that is not a leaf, $cal(A)$ a non-empty set of closed seams of $B$, and $cal(B)$ the set of the other seams of $B$. (We allow that closed seams are in $cal(B)$.) An _extra_ of $(B, cal(A))$ (not to be confused with the extra bars of @p2-sec-three-facets) is a tetrahedral facet of $B$ that is not a seam and shares no triangle with a seam, or a vertex of $B$ that is simple in $P$ and lies in no seam in $cal(B)$. Extras are light elements of $P$: a facet $G$ of $P$ for which $G inter B$ is a tetrahedron that shares no triangle with
a seam is not cut, so $G subset B$; for a vertex of $G$ outside $B$ is strictly on the other side of a seam of $B$, and this seam would cut $G$ in a triangle of $G inter B$. They are different from the light elements $w$ and $t union {w}$ of the leaves that are simplices. Extras of different pieces are different: a tetrahedral facet of $P$ lies in one piece only, and a vertex of two pieces lies in all seams between them; the seam of $B$ among these does not lead to a leaf that is a simplex: such a leaf would have only this seam, and it would be the other piece, which is not a leaf. So it is not closed, and it is in $cal(B)$.

#lemma(name: [extra light elements])[
  Let $B$, $cal(A)$, $cal(B)$ be as above. The number of extras of $(B, cal(A))$ is
  + at least $3$ if $abs(cal(A)) = 1$ and $abs(cal(B)) = 1$;
  + at least $1$ if $abs(cal(A)) = 2$ and $abs(cal(B)) = 1$;
  + at least $2$ if $abs(cal(A)) = 3$ and $cal(B) = emptyset$;
  + at least $1$ if $abs(cal(A)) = 4$ and $cal(B) = emptyset$.
] <p2-lem-extras>

#proof[
  _If $B$ is $hyp$_, two of its five tetrahedral facets share no triangle, so the tetrahedra that are not seams are extras. There are $3$, $2$, $2$, $1$ of them.

  _If $B$ is a simplex_, we use @p2-lem-closed-seams (1). In (1) and (2) the vertex opposite to the seam in $cal(B)$ lies in the seams in $cal(A)$ and in no other seam, so $s = 1$ or $s = 2$, which is impossible. In (3) the vertex opposite to a seam lies in the two others, so $s = 2$, which is impossible. In (4) each of the four vertices opposite to a seam lies in the three others, so $s = 3$, and it is simple in $P$.

  _Let $B = pyr(K)$_, where $K$ is not a tetrahedron. The seams are the pyramids over a set $cal(H)$ of triangles of $K$. We use @p2-lem-marked-triangles. The pyramids over the triangles counted by $n_"far"$ are extras. By @p2-lem-closed-seams (2) the vertices counted by $n_4$ that lie in no seam in $cal(B)$ are extras.

  (1) Here $n_"far" + n_4 >= 6$, and at most three vertices lie in the seam in $cal(B)$ and are counted by $n_4$.

  (2) Here $n_"far" + n_4 >= 5 - kappa$ and $kappa <= 3$. Let $tau$ be the triangle of the seam in $cal(B)$. If $kappa = 0$, at least $5 - 3$ extras remain. If $kappa >= 1$, there is a triangle $X in.not cal(H)$ with an edge on each of the three members of $cal(H)$. The two vertices of $tau$ in $X$ lie in at least two members, and $X$ is a gap of length $1$ at each of them. If such a vertex has degree $4$ and lies in exactly two members, both gaps have length $1$, and the two members share no edge. So it is not counted
  by $n_4$. Hence at most one vertex of $tau$ is counted, and at least $5 - kappa - 1 >= 1$ extras remain.

  (3) $n_"far" + n_4 >= 5 - kappa >= 2$. (4) $n_"far" + n_4 >= 4 - kappa$, and this is at least $1$ unless $kappa = 4$. In this case $K$ is the octahedron, and each vertex of $K$ lies in exactly two seams, whose triangles share only this vertex. This is impossible by @p2-lem-closed-seams (2).
]

#proof(title: [Proof of @p2-thm-four-light (1)])[
  If $P$ has no section, it has at least five tetrahedral facets: five if $P$ is $hyp$, and at least eight if $P$ is a pyramid (proof of @p2-lem-blocks-defect). Let $FF != emptyset$. By @p2-lem-blocks-defect and @p2-thm-defect (1) every leaf contributes a light element, and at least four if it is not a simplex; these are different for different leaves. As there are at least two leaves, we may assume that all leaves are simplices. Let their seams be $conv Sigma_i$, $i = 1, ..., l$, and $m_i = m(Sigma_i)$. They
  contribute $sum_i (5 - m_i)$ different light elements, since the vertex of a leaf outside its seam lies in no other piece.

  _$l >= 5$._ There are at least $5$.

  _$l = 2$._ The tree is a path. If there are only two pieces, $P$ is a gluing of two simplices, $m_1 = m_2 <= 2$ by the vertex condition, and there are at least $6$. Otherwise the piece next to a leaf has exactly two seams. If $m_1 = 4$, there are at least $1 + 1 + 3 = 5$ by @p2-lem-extras (1); the same holds if $m_2 = 4$. If $m_1, m_2 <= 3$, there are at least $4$; and if there are exactly $4$, then $m_1 = m_2 = 3$, and they are two simple vertices and two tetrahedral facets.

  _$l = 3$._ There is one piece $B$ with three seams, and all others have at most two. If a leaf with $m_i = 4$ is adjacent to a piece with two seams, there are at least $3 + 3$ by @p2-lem-extras (1). Otherwise all leaves with $m_i = 4$ are adjacent to $B$. If all $m_i$ are $4$, there are at least $3 + 2$ by @p2-lem-extras (3). If exactly two are $4$, there are at least $1 + 1 + 2 + 1 = 5$ by @p2-lem-extras (2). If at most one is $4$, there are at least $1 + 2 + 2 = 5$.

  _$l = 4$._ If some $m_i <= 3$, there are at least $5$. Let all $m_i$ be $4$. If a leaf is adjacent to a piece with two seams, use @p2-lem-extras (1). Otherwise there is one piece with four seams, all of them closed, and @p2-lem-extras (4) gives at least $5$; or there are two pieces with three seams, each of them is adjacent to exactly two leaves, and @p2-lem-extras (2) gives at least $4 + 1 + 1$.
]

#proof(title: [Proof of @p2-thm-four-light (2)])[
  The statement is invariant under polarity. So we may assume that $X = T$ is a tetrahedral facet. If $P$ has no section, use @p2-lem-blocks-defect. Let $FF != emptyset$. The facet $T$ is not cut, so it is a facet of one piece $B_0$. Every leaf other than $B_0$ contributes a light element that is far from $T$, and at least four if it is not a simplex (@p2-lem-blocks-defect, @p2-thm-defect (1)), and these are different for different leaves. So it remains the case that the tree is a path with the leaves $B_0$ and $conv(Sigma' union {w})$. Let $m' = m(Sigma')$. The
  vertex $w$ is far from $T$. The $4 - m'$ tetrahedra $t union {w}$, $t in.not M(Sigma')$, are far from $T$ unless $t subset T$, and this holds for at most one $t$, since $Sigma' subset.not T$. So we are done if $m' <= 2$, and also if $m' = 3$, unless $T$ contains the only triangle $t_0$ of $Sigma'$ that is not in $M(Sigma')$. Let $C$ be the piece adjacent to the leaf $conv(Sigma' union {w})$.

  _$m' = 4$ and $C != B_0$._ Then $C$ has two seams, $conv Sigma'$ and $conv Sigma_1$. By @p2-lem-extras (1) $(C, {conv Sigma'})$ has at least three extras. They are far from $T$, which is on the other side of $Sigma_1$: a vertex of $C$ outside $Sigma_1$ is not in $T$, and if a tetrahedral facet of $C$ shares a triangle with $T$, it shares this triangle with $conv Sigma_1$.

  _$m' = 4$ and $C = B_0$._ Then $P$ is a gluing of $B_0$ and a simplex. If $B_0$ were a simplex, the vertex condition would fail. If $B_0$ is $hyp$, the three tetrahedra $T_i$ other than $T$ and $conv Sigma'$ share no triangle with these two; so they are facets of $P$ and far from $T$. If $B_0 = pyr(K)$, let $Sigma' = pyr(tau_1)$ and $T = pyr(tau)$. By @p2-lem-marked-triangles for $cal(H) = {tau_1, tau}$ we have $n_"far" + n_4 >= 6$. The triangles counted by $n_"far"$ give tetrahedral facets of $P$ far from $T$. The vertices counted by $n_4$ that
  are not in $tau$, at least $n_4 - 3$ of them, lie in $tau_1$ and in no other seam; they are simple in $P$ by @p2-lem-closed-seams (2), and they are not in $T$. So there are at least three light elements far from $T$.

  _$m' = 3$ and $t_0 subset T$._ If $C != B_0$, let $conv Sigma_1$ be the other seam of $C$; as $T$ is on the other side of it, $t_0 subset Sigma_1$. If $C = B_0$, put $Sigma_1 = T$. In both cases $conv Sigma'$ and $conv Sigma_1$ are tetrahedral facets of $C$ that share the triangle $t_0$; so $C$ is not $hyp$. Let $p$ be the vertex of $Sigma'$ that is not in $t_0$. The three triangles of $Sigma'$ at $p$ are in $M(Sigma')$, so the seam is closed at $p$, and no other seam of $C$ contains $p$. By @p2-lem-closed-seams (1), with $s = 1$, $C$ is not a simplex. So
  $C = pyr(K)$, $Sigma' = pyr(tau_1)$ and $Sigma_1 = pyr(tau_2)$, where $tau_1$ and $tau_2$ share an edge; the apex is in $t_0$, and $p$ is the vertex of $tau_1$ that is not in $tau_2$. By @p2-lem-marked-triangles for ${tau_1, tau_2}$ we have $n_"far" + n_4 >= 6$. At most three of the vertices counted by $n_4$ are in $tau_2$, and the only other one that can be counted is $p$. If it is counted, it is simple in $P$ by @p2-lem-closed-seams (2). So we find at least three light elements: tetrahedral facets $pyr(tau')$ of $C$ that share no triangle with
  $conv Sigma'$ and $conv Sigma_1$, and possibly $p$. As before they are light elements of $P$ and far from $T$.
]

#computation(name: [`code/part-2/check_gluings.py`])[
  + @p2-lem-marked-triangles holds for the bipyramids over $k$-gons, $4 <= k <= 9$, the antiprisms over $k$-gons, $4 <= k <= 8$, the cuboctahedron and the icosahedron, with all $21056$ sets $cal(H)$. Equality occurs $458$ times.
  + @p2-thm-four-light holds for $3000$ random gluings or their polars, with levels up to $51$. None of them has exactly four light elements.
  For the census see @p2-comp-defect.
] <p2-comp-light-count>


== Checks by computer <p2-sec-consequences-checks>

#computation(name: [`code/part-2/check_census.py`, `code/part-2/check_pyramids.py` and `code/part-2/check_gluings.py`])[
  No proof of this section depends on these runs.
  + _Crossing sections._ @p2-lem-crossing-sections holds for the $450303$ crossing pairs in the census types and their polars, and @p2-lem-sections-of-pieces for the $143916$ cuts of those of them that have at most $40$ sections.
  + _Rooted steps._ For all $3$-polytopes with $5$ to $8$ vertices and all their triangular faces, $2151$ pairs, a $tau$-far step with $q >= 1$ is reached after no step with $q = 0$ in $2064$ cases and after one in $87$ cases.
  + _Moves and sections._ In $300$ random gluings with at most $20$ vertices @p2-lem-transfer (1) holds in $8784$ cases and (2) in $10241$ cases; in $418$ further cases the hypothesis of (2) fails, and a vertex of $Sigma$ is deleted.
  + _Reduction._ $150$ random gluings with levels up to $26$ were reduced to the simplex by removal moves.
  + _Peeling._ All census types and their polars, and the $3000$ random gluings of @p2-comp-light-count, are flag-peelable.
  + _Only flips._ In the census the types with only sections of flip kind, in $P$ and in $P^*$, are the simplex, which has no section, and seven pyramids. Among $1000$ random gluings of up to three building blocks there were $92$ polytopes other than the simplex with this property: $55$ pyramids and $37$ times $hyp$ or $hyp^*$.
  The proof of @p2-thm-rational was not tested by a program.
] <p2-comp-consequences>

#computation(name: [the census; `code/part-2/check_census.py`])[
  All census types other than the simplex have a simple vertex or a tetrahedral facet, are
  flag-peelable, and are reduced to the simplex by removal moves alone. In these reductions a removal move with $q >= 1$ was always possible after at most one flip. Flips cannot be avoided: $7$ census types have no removal move with $q >= 1$. So an induction on $f_0 + f_3$ alone does not
  suffice for @p2-thm-reduction.
] <p2-comp-moves-before>

All results of this section except those of @p2-sec-crossing-sections, @p2-sec-rooted and @p2-lem-blocks-defect, @p2-lem-transfer, @p2-lem-block-moves, @p2-lem-peel-count, @p2-ex-degenerate, @p2-lem-closed-seams and @p2-lem-marked-triangles depend on the classification (@p2-cor-classification).


