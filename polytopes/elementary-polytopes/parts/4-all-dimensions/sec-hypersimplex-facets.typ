#import "notation.typ": *
#import "fig-prisms.typ": fig-prisms

= Facets that are simplices or hypersimplices <p4-sec-hypersimplex-facets>

In this section we treat the other case of the induction: all facets are simplices or copies of $hyp(d)$. *Throughout this section let $d >= 5$, and let $P$ be an elementary $d$-polytope without section that is not a simplex and such that every facet of $P$ is a simplex or combinatorially equivalent to $hyp(d)$.* We show that $P$ is $hyp(d + 1)$ (@p4-prop-hypersimplex).

If all facets of $P$ were simplices, $P$ would be stacked by @p4-thm-stacked. So it would have a simple vertex, and by @p4-cor-no-section (2) a section. So $P$ has a facet $F = hyp(d)$. We label its vertices by the pairs $k l$ of nodes in ${1, ..., d}$. The ridges of $P$ in $F$ are $O'_i$, the set of the pairs that do not contain $i$, and $T'_i$, the set of the pairs that contain $i$, for $i = 1, ..., d$. Here $T'_i$ is a simplex, and $O'_i$ is a copy of $hyp(d - 1)$, not
a simplex because $d - 1 >= 4$. Let $G_i$ be the facet of $P$ other than $F$ that contains $O'_i$. It is a copy of $hyp(d)$.

#lemma[
  For $i != j$ the face $G_i inter G_j$ is a ridge of $P$ and not a simplex.
] <p4-lem-neighbours-meet>

#proof(title: [Proof for $d >= 6$])[
  The set $O'_i inter O'_j$ is a copy of $hyp(d - 2)$. It is a $(d-3)$-face of $P$ and not a simplex, because $d - 2 >= 4$. By @p4-cor-faces its quotient is a simplex, a triangle. So it lies in exactly three facets, and any two of these meet in a ridge that contains it. The three facets are $F$, $G_i$ and $G_j$.
]

For $d = 5$ the set $O'_i inter O'_j$ is a triangle, and the argument fails. We go to a vertex figure and use @p4-lem-prisms.

== A lemma on 4-polytopes with prisms as facets <p4-sec-prisms>

#lemma[
  Let $S$ be a stacked $4$-polytope and $x y$ an edge of $S$. The vertices $z$ for which $x y z$ is a $2$-face of $S$ form a cycle, the _link_ of $x y$, in which $z$ and $z'$ are neighbours if $x y z z'$ is a facet. If this cycle has $r$ vertices, then, regarded as an $r$-gon, it has a triangulation without new vertices all of whose diagonals are edges of $S$.
] <p4-lem-stacked-link>

#proof[
  The first statement holds for every simplicial $4$-polytope; the cycle is the boundary of the polygon $S \/ x y$. We prove the second by induction on the number of simplices that are glued. In the $4$-simplex all links of edges are triangles. Let $S'$ arise from $S$ by gluing a simplex with the new vertex $w$ onto the facet $x y s t$. The link in $S'$ of an edge of $S$ that is not contained in this facet is the same as in $S$. The link of $x y$ in $S$ contains the edge $s t$ of the cycle, and in $S'$ this edge is replaced by the path $s, w, t$. The edge $s t$ of $S$ is
  still an edge of $S'$. So we add the triangle $s w t$ to the triangulation. The same holds for the other edges of the facet. The link in $S'$ of an edge $w x$ is the triangle $y s t$, and similarly for the other edges at $w$.
]

Let a _prism_ be a $3$-polytope combinatorially equivalent to the product of a triangle and a segment. If it has the triangles $a_1 a_2 a_3$ and $b_1 b_2 b_3$ and the edges $a_k b_k$, then its quadrilaterals are $a_k b_k b_l a_l$. Every proper face of a prism with at least four vertices is a quadrilateral.

#lemma[
  Let $Q$ be an elementary $4$-polytope all of whose facets are tetrahedra or prisms. Let $A$ be a facet that is a prism with the triangles $a_1 a_2 a_3$, $b_1 b_2 b_3$ and the edges $a_k b_k$, and for ${j, k, l} = {1, 2, 3}$ let $A_j$ be the facet of $Q$ other than $A$ that contains the quadrilateral $a_k b_k b_l a_l$. Then $A_1$, $A_2$, $A_3$ are prisms, and any two of them have a quadrilateral in common.
] <p4-lem-prisms>

#fig-prisms() <p4-fig-prisms>

#proof[
  The facet $A_j$ has a $2$-face that is a quadrilateral, so it is a prism. We use the following consequence of @p4-thm-triples:

  #block(inset: (left: 1em))[
    (R) _Let $s$, $t$ be opposite vertices of a quadrilateral $R$ of $Q$. If a vertex $z$ is related to $s$ and to $t$, then $z$ lies in one of the two facets of $Q$ that contain $R$._
  ]

  Indeed $z$, $s$, $t$ lie in a common facet, and it contains $cl(s, t) = R$.

  The intersection $A inter A_j$ is exactly the quadrilateral $a_k b_k b_l a_l$. So $A_1$, $A_2$, $A_3$ are pairwise different, and the two vertices of $A_j$ that are not in this quadrilateral are not in $A$.

  _Pulling._ For a linear order of the vertices of $Q$ let $Tr$ be the triangulation of $partial Q$ obtained by pulling the vertices in this order, as in the proof of @p4-prop-bending. Any two vertices of a prism or of a tetrahedron lie in a common $2$-face of it. So the edges of $Tr$ are the edges
  of $Q$ and one diagonal in each quadrilateral, that is, the bars of a framework of Kalai of $Q$. So $Tr$ is a triangulated $3$-sphere with $f_1 - 4 f_0 + 10 = g_2(Q) = 0$. By @p4-thm-stacked, in the version for triangulated manifolds, $Tr$ is the boundary complex of a stacked $4$-polytope $S$. By @p4-lem-stacked-link the link of every edge of $Tr$ has a triangulation all of whose diagonals are edges of $Tr$. A diagonal of a quadrilateral of $Q$ that was not chosen is not an edge of $Tr$.

  _The two positions of $A_2$._ The prism $A_2$ contains the quadrilateral $a_1 b_1 b_3 a_3$ and two more vertices. The edges of the quadrilateral are of two kinds: two opposite edges connect the two triangles of $A_2$, and the other two lie in the triangles. So, with a suitable choice of the names $p$ and $q$ of the two new vertices, one of the following holds, see @p4-fig-prisms.

  - _Parallel position._ The triangles of $A_2$ are $a_1 a_3 p$ and $b_1 b_3 q$. The edges between them are $a_1 b_1$, $a_3 b_3$ and $p q$.
  - _Crossed position._ The triangles of $A_2$ are $a_1 b_1 p$ and $a_3 b_3 q$. The edges between them are $a_1 a_3$, $b_1 b_3$ and $p q$.

  _The link of $a_1 b_3$._ Choose the order in which $a_1$, $q$, $a_2$ come first, in this order. In $A$ the first vertex is $a_1$, and the first vertex of the quadrilateral $a_2 b_2 b_3 a_3$ is $a_2$. So the diagonals $a_1 b_3$, $a_1 b_2$, $a_2 b_3$ are chosen, and the tetrahedra of $Tr$ in $A$ are
  $ a_1 b_1 b_2 b_3 , quad a_1 a_2 b_2 b_3 , quad a_1 a_2 a_3 b_3 . $
  In $A_2$ the first vertex is $a_1$ and the second is $q$. In the parallel position the faces of $A_2$ that do not contain $a_1$ are the triangle $b_1 b_3 q$ and the quadrilateral $a_3 b_3 q p$, which gets the diagonal $q a_3$; in the crossed position they are the triangle $a_3 b_3 q$ and the quadrilateral $b_1 b_3 q p$, which gets the diagonal $q b_1$. The tetrahedra of $Tr$ in $A_2$ are
  $ a_1 b_1 b_3 q , quad a_1 a_3 b_3 q , quad a_1 a_3 p q quad "or" quad a_1 a_3 b_3 q , quad a_1 b_1 b_3 q , quad a_1 b_1 p q . $
  The edge $a_1 b_3$ of $Tr$ lies in the relative interior of the quadrilateral $a_1 b_1 b_3 a_3 = A inter A_2$; so all tetrahedra of $Tr$ that contain it are in $A$ or $A_2$. In both positions its link is the pentagon with the vertices $a_3, a_2, b_2, b_1, q$ in this cyclic order. Three of its five diagonals, $a_3 b_2$, $a_3 b_1$ and $a_2 b_1$, are diagonals of quadrilaterals of $A$ that were not chosen, so they are not edges of $Tr$. A triangulation of the pentagon has two diagonals. So these are $q a_2$ and $q b_2$,
  and both are edges of $Tr$. Hence $q$ is related to $a_2$ and $b_2$. As a vertex of the prism $A_2$, $q$ is also related to $a_1$, $b_1$, $a_3$, $b_3$, and $q in.not A$. By (R) for the quadrilateral $a_1 b_1 b_2 a_2$ and its vertices $a_1$, $b_2$, and for the quadrilateral $a_2 b_2 b_3 a_3$ and its vertices $a_2$, $b_3$,
  $ q in A_3 quad "and" quad q in A_1 . $

  _Parallel position._ The exchange of the letters $a$ and $b$ exchanges $p$ and $q$ and maps the assumptions to themselves. The order in the argument can be chosen anew, with $b_1$, $p$, $b_2$ first. So also $p in A_1 inter A_3$. Therefore $a_3, b_3, p, q in A_1 inter A_2$, $a_1, b_1, p, q in A_2 inter A_3$ and $a_2, b_2, p, q in A_1 inter A_3$. In each of the three sets the four vertices are different, since $p, q in.not A$. The three intersections are proper faces of prisms with at least four vertices, so they are quadrilaterals.

  _Crossed position._ We show that this position does not occur. The exchange of the indices $1$ and $3$ exchanges $A_1$ and $A_3$, and $p$ and $q$, and maps the assumptions to themselves. So $p in A_1 inter A_3$. So the vertices of $A_3$ are $a_1, b_1, a_2, b_2, p, q$, and those of $A_1$ are $a_2, b_2, a_3, b_3, p, q$. In a prism every vertex has three neighbours. In $A_2$ the neighbours of $p$ are $a_1$, $b_1$ and $q$. All of them are in $A_3$, so they are the neighbours of $p$ in $A_3$. In $A_1$ the vertex $p$ has three neighbours, and
  $a_3$, $b_3$ are not among them, because they are not adjacent to $p$ in $A_2$. So they are $q$, $a_2$, $b_2$. But $a_2$ and $b_2$ are in $A_3$ and are not neighbours of $p$ in $A_3$, a contradiction.
]

#proof(title: [Proof of @p4-lem-neighbours-meet for $d = 5$])[
  Let ${i, j, r, k, l} = {1, ..., 5}$, and let $v = k l$, a vertex of $F$. The vertex figure $Q = P \/ v$ is an elementary $4$-polytope (@p4-cor-faces). Its facets are vertex figures of simplices and of $hyp(5)$, so tetrahedra and prisms. The neighbours of $v$ in $F$ are $k x$ and $l x$ for $x in {i, j, r}$. So $F \/ v$ is a prism with the triangles $a_i a_j a_r$ and $b_i b_j b_r$, where $a_x = k x$ and $b_x = l x$, and with the edges $a_x b_x$. For $x in {i, j, r}$ the ridge $O'_x$ of $F$ contains $v$, and $O'_x \/ v$ is
  the quadrilateral of $F \/ v$ that does not contain $a_x$ and $b_x$. The facet of $Q$ on the other side of it is $G_x \/ v$. By @p4-lem-prisms the facets $G_i \/ v$ and $G_j \/ v$ have a quadrilateral in common. So $G_i inter G_j$ is a face of $P$ of dimension at least $3$, and it is a ridge, since $G_i != G_j$. Its vertex figure at $v$ is a quadrilateral; so it is not a simplex.
]

== The hypersimplex <p4-sec-hypersimplex-end>

#proposition[
  $P$ is combinatorially equivalent to $hyp(d + 1)$.
] <p4-prop-hypersimplex>

#proof[
  _The other vertices of the $G_i$._ The facet $G_i$ is a copy of $hyp(d)$. So it contains exactly $d$ ridges of $P$ that are not simplices. The ridge $F inter G_i = O'_i$ and the ridges $G_i inter G_j$ for $j != i$ are $d$ such ridges (@p4-lem-neighbours-meet), and they are different, since a ridge lies in only two facets. So they are all such ridges in $G_i$. A vertex of $hyp(d)$ is determined by the two facets $O_x$ of $hyp(d)$ that do not contain it, and every pair of these facets occurs. A vertex $k l$ of $F$ is in $G_j$ if and only if $j in.not {k, l}$, because $F inter G_j = O'_j$.
  So the vertices of $G_i$ that are not in $F$ are vertices $w_k^i$, $k != i$, where $w_k^i$ is not in $F$ and not in $G_k$, and is in $G_j$ for all $j != k$. Let $i, j != k$ be different. Then $w_k^i$ is a vertex of $G_j$ that is neither in $F$ nor in $G_k$. So $w_k^i = w_k^j$. We write $w_k$ for this vertex. So $w_1, ..., w_d$ are different, they are not in $F$, and $w_k in G_i$ if and only if $i != k$.

  _Two facets more._ In $G_i$ two vertices are adjacent if and only if their pairs of missed ridges have an element in common. The vertices $k l$ and $w_k$, $l != k$, are in $G_i$ for every $i != k, l$; the first misses $G_k inter G_i$ and $G_l inter G_i$, and the second misses $F inter G_i$ and $G_k inter G_i$. So they are adjacent. Similarly $w_k$ and $w_l$ are adjacent, since both miss $F inter G_i$. So the sets
  $ X_k = {k l : l != k} union {w_k} quad (k = 1, ..., d) quad "and" quad Y = {w_1, ..., w_d} $
  consist of $d$ pairwise adjacent vertices. Since $P$ has no section, by @p4-thm-cliques each of them lies in a facet of $P$.

  _$conv X_k$ and $conv Y$ are facets._ The set $X_k without {w_k}$ is the ridge $T'_k$ of $F$, a simplex, and $w_k in.not F$. So $X_k$ is affinely independent. The facets of the simplex $conv X_k$ are $T'_k$ and, for $l != k$, the sets $X_k without {k l}$. The latter is the set of the $d - 1$ vertices of $G_l$ that miss $G_k inter G_l$, so it is a ridge of $P$ in $G_l$. So all facets of the $(d-1)$-simplex $conv X_k$ are ridges of $P$. Let $Z$ be a facet of $P$ that contains $X_k$. Then $conv X_k$ is a $(d-1)$-polytope in $Z$ whose relative boundary lies in that of $Z$. So
  $conv X_k = Z$. For $Y$ argue in the same way: $Y without {w_i}$ is the set of the $d - 1$ vertices of $G_i$ that miss $F inter G_i$, so it is a ridge of $P$ in $G_i$ and a simplex, and $w_i in.not G_i$.

  _These are all facets._ The ridges of $P$ in $F$ are $O'_i = F inter G_i$ and $T'_k = F inter conv X_k$. The ridges in $G_i$ are $F inter G_i$, $G_i inter G_j$, the sets $X_k without {k i} = G_i inter conv X_k$ for $k != i$, and $Y without {w_i} = G_i inter conv Y$. The ridges in $conv X_k$ and in $conv Y$ are among these. So the set of the $2 d + 2$ facets $F$, $G_i$, $conv X_k$, $conv Y$ contains with every facet all facets adjacent to it. By @p4-sec-faces it is the set of all facets.

  Now let $*$ be a new node, and write $k *$ for $w_k$. Every vertex of $P$ lies in one of the facets, so the vertices of $P$ are the pairs of nodes in ${1, ..., d, *}$. The facets are $F = O_*$, $G_i = O_i$, $conv X_k = T_k$ and $conv Y = T_*$. These are the facets of $hyp(d + 1)$.
]
