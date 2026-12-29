#import "notation.typ": *

= Facets that are pyramids <p4-sec-pyramid-facets>

In this section we show that an elementary $d$-polytope, $d >= 5$, is a pyramid if neither it nor any of its facets has a section and one of its facets is a pyramid but not a simplex (@p4-prop-pyramid). The proof belongs to an induction on $d$. *Throughout this section we assume:*

#block(inset: (left: 1em))[
  (i) $d >= 5$, and the elementary $(d-1)$-polytopes without section are exactly the elements of $BB_(d-1)$; \
  (ii) $P$ is an elementary $d$-polytope, and no facet of $P$ has a section; \
  (iii) $F$ is a facet of $P$ that is not a simplex and is a pyramid with apex $e$.
]

By (i), (ii) and @p4-cor-faces all facets of $P$ are elements of $BB_(d-1)$. From @p4-lem-vertex-figure-uncut on we also assume

#block(inset: (left: 1em))[
  (iv) $P$ has no section.
]

The plan is as follows. We study the vertex figure $Q = P \/ e$. We show that it has no section, that it determines the facets of $P$ at $e$, and that every vertex related to $e$ is adjacent to $e$ (@p4-sec-vertex-figure). Then we show by a count of dimensions that every vertex of $P$ is adjacent to $e$ (@p4-sec-all-adjacent), and finally that $P$ is a pyramid (@p4-sec-end-pyramid). As an example of the final situation the reader may think of $P = e * (g * K)$ with a $3$-polytope $K$; then $Q = g * K$, and $e$ is adjacent to all vertices.

== The vertex figure at the apex <p4-sec-vertex-figure>

#lemma[
  Let $R$ be a ridge of $P$ that is not a simplex and is a pyramid with apex $a$. Then both facets of $P$ that contain $R$ are pyramids with apex $a$.
] <p4-lem-ridge-apex>

#proof[
  Let $Y$ be one of these facets. It is an element of $BB_(d-1)$ and not a simplex, so $Y = E * B$ as in @p4-lem-blocks (2). The facet $R$ of $Y$ is $(E without {x}) * B$ with $x in E$, or $E * B'$ with a facet $B'$ of $B$. In the first case the set of apexes of $R$ is $E without {x}$. In the second case $B'$ is not a simplex, since $R$ is not a simplex; so $B'$ is not a pyramid by @p4-lem-blocks (2), and the set of apexes of $R$ is
  $E$ (@p4-sec-faces). So $a in E$.
]

Let $Q = P \/ e$. It is an elementary $(d-1)$-polytope (@p4-cor-faces) with the vertex set $N(e)$, and its facets are the $Y \/ e$ for the facets $Y$ of $P$ that contain $e$. In particular $F \/ e$ is a facet of $Q$, and $F = e * (F \/ e)$. It is not a simplex, and it has no section, because $F$ has none (@p4-lem-pyramid; note that $dim(F\/e) = d - 2 >= 3$).

We cut $Q$ along a section, then the pieces along sections, and so on, until no piece has a section. This ends, because the numbers of vertices decrease. By @p4-prop-additive all pieces are elementary; so the final pieces are elements of $BB_(d-1)$ by (i). We use the following facts on this process; we fix one such decomposition.

#block(inset: (left: 1em))[
  (D1) _A facet of $Q$, or a facet of a piece, that has no section is not cut in later steps._ Let $G$ be a facet of a piece $Q'$, let $Sigma'$ be a section of $Q'$, and suppose that $G$ has vertices on both sides of $aff Sigma'$. By @p4-prop-cut (3) $G$ contains $d - 2$ elements of $Sigma'$. No edge of $G$ joins the two sides (@p4-lem-section (4)). So the graph of $G$ without these $d - 2 = dim G$ vertices is not connected, and they are a section of $G$ by @p4-prop-separators, since $dim G >= 3$. So $G$ is a facet of exactly one of the two new pieces, and the argument can be repeated.

  (D2) _Every facet of a final piece $Q^*$ is contained in a facet of $Q$, or it is a simplex._ By @p4-prop-cut (1) a facet of a piece at a section $Sigma'$ is $conv Sigma'$ or contained in a facet of the polytope that is cut. A part of a simplex facet is this facet itself, by (D1).

  (D3) _Vertices that are related in a piece are related in $Q$._ An edge or a $2$-face of a piece at a section $Sigma'$ is contained in $conv Sigma'$ or in an edge or a $2$-face of the polytope that is cut, by @p4-prop-cut (1), and the elements of $Sigma'$ are pairwise related there. The vertices of the pieces are vertices of $Q$.
]

By (D1) the facet $F \/ e$ is a facet of one of the final pieces. We denote this piece by $Qb$. It is an element of $BB_(d-1)$ and not a simplex, because it has the facet $F \/ e$. Write $Qb = E * B$ as in @p4-lem-blocks (2).

#lemma[
  If $C$ is a facet of $Qb$ that is not a simplex, then $C$ is a facet of $Q$, and $e * C$ is a facet of $P$.
] <p4-lem-nonsimplex-facets>

#proof[
  Call a facet $C$ of $Qb$ that is not a simplex _good_ if the statement holds for it. The facet $F \/ e$ is good.

  _Let $C$ be good, and let $C'$ be another facet of $Qb$ that is not a simplex such that $D = C inter C'$ is a ridge of $Qb$ and not a simplex. Then $C'$ is good._ Indeed, $D$ is a facet of $C$, so $e * D$ is a ridge of $P$ in the facet $e * C$. It is a pyramid with apex $e$ and not a simplex. By @p4-lem-ridge-apex the other facet of $P$ that contains $e * D$ is $e * C''$ with a facet $C''$ of $Q$, and $C inter C'' = D$. The facet $C$ has no section, because $e * C$ has none; so by (D1) it is never cut, and it is a facet of exactly one final piece, which is $Qb$. The facet $C''$ has no section either, because $e * C''$ has none; so it is
  not cut. If a cut along $Sigma'$ separated $C$ from $C''$, so that they lie in different pieces, then $D = C inter C''$ would lie in $aff Sigma'$ and would be a face of the simplex $conv Sigma'$. But $D$ is not a simplex. So $C''$ is a facet of $Qb$. The ridge $D$ of $Qb$ lies in exactly two facets, so $C'' = C'$.

  It remains to show that the facets of $Qb$ that are not simplices are connected through ridges that are not simplices. Suppose that $E != emptyset$. These facets are $(E without {x}) * B$ for $x in E$ and $E * B'$ for the facets $B'$ of $B$ that are not simplices. Two facets of the first kind meet in $(E without {x, y}) * B$, and one of the first and one of the second kind meet in $(E without {x}) * B'$. These ridges are not simplices, and there is a facet of
  the first kind. Suppose that $E = emptyset$. Then $Qb = B$ has dimension $d - 1 >= 4$, so $Qb = hyp(d)$. Its facets that are not simplices are $O_1, ..., O_d$, and $O_i inter O_j = hyp(d - 2)$. If $d >= 6$, this is not a simplex.

  _The case $d = 5$, $Qb = hyp(5)$._ Here the facets that are not simplices are the octahedra $O_1, ..., O_5$, and they meet in triangles. We show directly that every $O_i$ is good. By (D2), $O_i$ is contained in a facet $Phi$ of $Q$. Let $Phi = Y \/ e$ with a facet $Y$ of $P$. The vertices of $O_i$ are vertices of $Phi$. By (i), $Y in BB_4$.
  - If $Y$ is a simplex, then $Phi$ has only four vertices, but $O_i$ has six.
  - Let $Y = g * K$ with $g != e$ and a $3$-polytope $K$ as in @p4-def-blocks. Then $e in K$, and $Phi = g * (K \/ e)$ is a pyramid over a polygon. So at least five of the six vertices of $O_i$ lie in one facet of $Phi$, and hence in a proper face of $O_i$. This is impossible, because the proper faces of $O_i$ have at most three vertices.
  - Let $Y = hyp(5)$. Then $Phi$ is a triangular prism, the vertex figure of $hyp(5)$. It has six vertices, so $O_i = Phi$, but an octahedron is not a prism.
  - So $Y = e * K$, and $Phi = K$ has no section. By (D1) it is not cut, so it is a facet of a final piece. This piece is $Qb$: otherwise a cut along some $Sigma'$ would separate it from $Qb$, and $O_i$, which is contained in both pieces, would lie in $conv Sigma'$. But by @p4-lem-section (1) only the four elements of $Sigma'$ are vertices of $Q$ in $conv Sigma'$. So $Phi$ and $O_i$ are facets of $Qb$ with $O_i subset Phi$, and $Phi = O_i$. So $O_i$ is a facet of $Q$, and $e * O_i = Y$ is a facet of $P$.
]

#lemma[
  Any two adjacent vertices of $Qb$ are related in $P$.
] <p4-lem-adjacent-related>

#proof[
  Let $C$ be a facet of $Qb$ that is not a simplex. By @p4-lem-nonsimplex-facets $C$ is a face of $P$, so the edges of $C$ are edges of $P$. So we have to consider the edges of $Qb$ that lie in no such facet.

  If $E = emptyset$, then $Qb = hyp(d)$ with $d >= 5$, and the edge between $i k$ and $j k$ lies in $O_l$ for every $l != i, j, k$. If $abs(E) >= 3$, every edge lies in a facet $(E without {x}) * B$. If $abs(E) = 1$, $E = {c}$, the edges that are not in $B$ are the edges $c x$ with $x in B$. If $abs(E) = 2$, $E = {g, h}$, the only edge that lies in neither $g * B$ nor $h * B$ is $g h$. These edges lie in the facet $E * B'$ for every facet $B'$ of $B$ that contains $x$ in the case $abs(E) = 1$, and for
  every $B'$ if $abs(E) = 2$. If one can choose $B'$ such that it is not a simplex, we are done. This is possible for $B = hyp(m)$, $m >= 5$: take a facet $O_l$, with $l in.not x$ in the first case. It remains the case that $B = K$ is a $3$-polytope, and $d - 1 = abs(E) + 3$.

  (a) _$d = 5$, $Qb = c * K$, and all $2$-faces of $K$ that contain $x$ are triangles._ Suppose that $c$ and $x$ are not related in $P$. By (D3) they are related in $Q$. They are not adjacent in $Q$, because then $e$, $c$, $x$ would lie in a common $2$-face of $P$. So $D = cl_Q (c, x)$, the smallest face of $Q$ that contains $c$ and $x$, is a $2$-face with at least four vertices. It is a ridge of the $4$-polytope $Q$, so it lies in exactly two facets $Phi_1$, $Phi_2$ of $Q$. By @p4-lem-nonsimplex-facets $K$ is a
  facet of $Q$; it does not contain $c$, so $K != Phi_1, Phi_2$. Let $y$ be a neighbour of $x$ in $K$. In $Qb$ it is adjacent to $c$ and $x$. So the vertices $c$, $x$, $y$ are pairwise related in $Q$, by (D3), and by @p4-thm-triples they lie in a common facet of $Q$. This facet contains $D$. So $y in Phi_1$ or $y in Phi_2$. Now $Phi_i inter K$ is a proper face of $K$ that contains $x$; so it is a vertex, an edge or a triangle, and contains at most two neighbours of $x$. But $x$ has at least four neighbours in $K$
  (@p4-lem-blocks (3)). So it has exactly four, $y_1, ..., y_4$, and we may assume that $Phi_1 inter K$ is the triangle $x y_1 y_2$ and $Phi_2 inter K$ is the triangle $x y_3 y_4$. Therefore $D inter K = Phi_1 inter Phi_2 inter K = {x}$, and $y_1, y_2 in.not D$. Let $Phi_1 = Y \/ e$ with a facet $Y in BB_4$ of $P$. Since $Phi_1$ has the $2$-face $D$, it is not a simplex, and neither is $Y$.
  - If $Y = e * Phi_1$, then $D$ is a $2$-face of $P$ that contains $c$ and $x$, against the assumption.
  - If $Y = g * K'$ with $g != e$, then $Phi_1 = g * (K' \/ e)$ is a pyramid over a polygon, and $D$ is its base. So only one vertex of $Phi_1$ is not in $D$, but $y_1$ and $y_2$ are not in $D$.
  - If $Y = hyp(5)$, then $Phi_1$ is a triangular prism, $D$ is one of its quadrilaterals, and $x y_1 y_2$ is one of its two triangles. A quadrilateral of the prism contains two vertices of each triangle, but $D$ contains only $x$.
  So all cases are impossible.

  (b) _$d = 6$, $Qb = g * h * K$, and $K$ is simplicial._ By @p4-lem-nonsimplex-facets $e * g * K$ and $e * h * K$ are facets of $P$. So $K$ is a $3$-face of $P$ and not a simplex, and by @p4-cor-faces $P \/ K$ is a triangle. Its vertices correspond to the $4$-faces $e * K$, $g * K$, $h * K$ of $P$, and its edges to three facets, namely $e * g * K$, $e * h * K$ and a facet $Z$ that contains the ridges $g * K$ and $h * K$ of $P$. By @p4-lem-ridge-apex, $g$ and $h$ are apexes of $Z$. So $g$ and $h$ are adjacent in $P$.
]

*From now on we also assume (iv): $P$ has no section.*

#lemma[
  $Q = Qb$. The facets of $P$ that contain $e$ are the pyramids $e * C$ over the facets $C$ of $Q$, and every vertex of $P$ that is related to $e$ is adjacent to $e$.
] <p4-lem-vertex-figure-uncut>

#proof[
  _If $C$ is a facet of $Qb$ that is a simplex, then its $d - 1$ vertices lie in a facet of $Q$._ They are pairwise adjacent in $Qb$, so pairwise related in $P$ by @p4-lem-adjacent-related, and they are adjacent to $e$. So $e$ and the vertices of $C$ are $d$ pairwise related vertices of $P$. Since $P$ has no section, they lie in a facet of $P$ by @p4-thm-cliques. This proves the claim.

  Suppose that $Qb != Q$. Let $Sigma'$ be the section along which the last cut was made that produced $Qb$, a section of a piece $Q'$. Then $conv Sigma'$ is a facet of $Qb$ and a simplex. So $Sigma'$ lies in a facet $G$ of $Q$. The face $G inter Q'$ of $Q'$ is proper and contains $Sigma'$, but no facet of $Q'$ contains the section $Sigma'$, a contradiction. So $Q = Qb$.

  Let $Y$ be a facet of $P$ that contains $e$, and $C = Y \/ e$. If $C$ is not a simplex, then $Y = e * C$ by @p4-lem-nonsimplex-facets. If $C$ is a simplex, then $e$ is a simple vertex of $Y$. Since $Y$ has no section, it is a simplex by @p4-cor-no-section (2), so $Y = e * C$. A vertex related to $e$ lies with $e$ in a common $2$-face, so in one of these facets, whose vertices are $e$ and neighbours of $e$.
]

We write $N = N(e)$ and $nu = abs(N)$, so $N$ is the vertex set of $Q$, and $V$ for the vertex set of $P$. Fix a framework of Kalai $Fw$ of $P$, and let $Fw_N$ be the set of its bars with both ends in $N$.

#lemma[
  Two elements of $N$ are related in $P$ if and only if they are related in $Q$. The set $Fw_N$ is a framework of Kalai of $Q$. So it consists of $(d - 1) nu - binom(d, 2)$ bars.
] <p4-lem-bars-in-N>

#proof[
  By @p4-lem-vertex-figure-uncut every facet $C$ of $Q$ is a face of $P$. So the edges and $2$-faces of $Q$ are faces of $P$. Conversely let $x, y in N$ be related in $P$. Then $e, x, y$ are pairwise related, and by @p4-thm-triples they lie in a common $3$-face, so in a facet $e * C$. The smallest face $cl(x, y)$ of $P$ is a face of $e * C$ that is contained in $C$, because $x, y in C$. So it is an edge or a $2$-face of $Q$. This proves the first statement, and it shows that a $2$-face of $P$ that has a
  diagonal with both ends in $N$ is a $2$-face of $Q$. So $Fw_N$ consists of the edges of $Q$ and of the diagonals of the triangulations of the $2$-faces of $Q$ that are given by $Fw$. The number of bars is @p4-eq-number-of-bars for the elementary $(d-1)$-polytope $Q$.
]

== Every vertex is adjacent to the apex <p4-sec-all-adjacent>

#proposition[
  $V = N union {e}$.
] <p4-prop-all-adjacent>

#proof[
  Let $U = V without (N union {e})$, suppose that $U != emptyset$, and let $U_1, ..., U_s$ be the vertex sets of the connected components of the graph induced on $U$. By @p4-lem-vertex-figure-uncut every $3$-face that contains $e$ lies in some $e * C$, so in $N union {e}$; it does not meet $U$.

  (a) _For $i != j$ no element of $U_i$ is related to an element of $U_j$._ Elements of $U_i$ and $U_j$ are not adjacent. Suppose that $u in U_i$ and $u' in U_j$ lie in a $2$-face $R$. Then $e in.not R$, because $u in.not N$ and every vertex related to $e$ is in $N$. Both arcs of the polygon $R$ between $u$ and $u'$ contain a vertex that is not in $U$, so an element of $N$, say $n_1$ and $n_2$. These are not adjacent, so $R = cl(n_1, n_2)$. The vertices $e$, $n_1$, $n_2$ are pairwise related, so by @p4-thm-triples
  they lie in a common $3$-face. It contains $R$, so it contains $u in U$ and $e$, a contradiction.

  By (a) and since $e$ is not related to any element of $U$, we have $W^2_(U_i) = U_i union S_i$ with $S_i subset N$. All neighbours of $U_i$ outside $U_i$ are in $S_i$. So $S_i$ separates $U_i$ from $e$ in the graph of $P$.

  (b) _$S_i$ is not contained in an affine subspace $L$ of dimension at most $d - 2$._ Suppose that it is. By @p4-lem-flat the graph of $P$ without the vertices in $L$ is connected. Since $S_i subset L$, its vertex set lies in $U_i$ or is disjoint from $U_i$. In the first case $L$ contains $N union {e}$, in the second case $L$ contains $U_i union S_i = W^2_(U_i)$. But the points of $N[e]$, and those of $W^2_(U_i)$, which contains $N[u]$ for $u in U_i$, affinely span $bb(R)^d$.

  (c) _A count of dimensions._ Let $Vel^+$ be the space of the velocity fields on $V without {e}$ that are orthogonal to the rows of all bars of $Fw$ that do not contain $e$, and let $Vel$ be the space of the velocity fields on $N$, with values in $bb(R)^d$, that are orthogonal to the rows of the bars in $Fw_N$. The rows of the bars of $Fw$ are linearly independent, their number is $d f_0 - binom(d + 1, 2)$, and exactly $nu$ bars contain $e$, by @p4-lem-vertex-figure-uncut. So with @p4-lem-bars-in-N
  $ dim Vel^+ &= d(f_0 - 1) - (d f_0 - binom(d + 1, 2) - nu) = nu + binom(d + 1, 2) - d = nu + binom(d, 2) , \
    dim Vel &= d nu - ((d - 1) nu - binom(d, 2)) = nu + binom(d, 2) . $

  (d) _The restriction $Vel^+ -> Vel$ is bijective._ By (c) it is enough that it is injective. Let $vb(mu) in Vel^+$. The $3$-faces that meet $U_i$ do not contain $e$, so $vb(mu)$ is orthogonal to the rows of the bars in them. By @p4-prop-core and @p4-lem-isometries (2), $vb(mu)$ is trivial on $W^2_(U_i) = U_i union S_i$, which spans $bb(R)^d$. If $vb(mu)$ vanishes on $N$, then this infinitesimal isometry vanishes on $S_i$, whose affine span has dimension at least $d - 1$ by (b). So it is zero by @p4-lem-isometries (1), and $vb(mu)$ vanishes on
  $U_i$. This holds for all $i$, so $vb(mu) = 0$.

  So every field in $Vel$ is the restriction of a field in $Vel^+$, and therefore _every field in $Vel$ is trivial on $S_i$._

  (e) _Conclusion._ After a translation we may assume that $vb(e) = vb(0)$. The rows of the bars $e p$, $p in N$, and of the bars in $Fw_N$ are linearly independent. So for every family $(c_p)_(p in N)$ of real numbers there is a velocity field $vb(mu)$ on $N union {e}$ that is orthogonal to the rows of $Fw_N$ and satisfies $(vb(p) - vb(e)) dot (vb(mu)_p - vb(mu)_e) = c_p$ for all $p in N$. After subtracting a constant field we have $vb(mu)_e = vb(0)$ and $vb(p) dot vb(mu)_p = c_p$. The restriction of $vb(mu)$ to $N$
  is in $Vel$, so by (d) there are a skew-symmetric matrix $S$ and a vector $vb(s)$ with $vb(mu)_p = S vb(p) + vb(s)$ for $p in S_1$. So $c_p = vb(p) dot vb(s)$ for all $p in S_1$. Since the numbers $c_p$ were arbitrary, the linear map $bb(R)^d -> bb(R)^(S_1)$, $vb(s) |-> (vb(p) dot vb(s))_p$, is surjective, and $abs(S_1) <= d$. The set $S_1$ separates $U_1$ from $e$. So $abs(S_1) = d$ by @p4-thm-balinski, and $S_1$ is a section of $P$ by @p4-prop-separators. This contradicts (iv).
]

== The end of the proof <p4-sec-end-pyramid>

#proposition[
  Under the assumptions (i) to (iv) the polytope $P$ is a pyramid.
] <p4-prop-pyramid>

#proof[
  Let $C$ be a facet of $Q$ that is not a simplex. Then $e * C$ is a facet of $P$ and $C$ is a ridge of $P$. Let $G$ be the other facet of $P$ that contains $C$. Since $G inter (e * C) = C$, we have $e in.not G$, so $vert G subset N$ by @p4-prop-all-adjacent, and $G$ contains an element of $N$ that is not in $C$. _If $vert G = N$, then $P = e * G$_, and we are done.

  Suppose that $Q$ has an apex $g$. We take for $C$ the facet with $Q = g * C$. It is not a simplex, since $Q$ is not. Then $N = vert C union {g}$, so $vert G = N$.

  Suppose that $Q$ is not a pyramid. Then $Q = hyp(d)$ by @p4-lem-blocks (2), since $d - 1 >= 4$, and $N$ is the set of the edges of the complete graph on the nodes $1, ..., d$. We take $C = O_i$ for some $i$, the set of the edges that do not contain $i$. So $J = vert G$ is a graph on the nodes $1, ..., d$ that contains all edges of $O_i$ and at least one edge at $i$. The facet $G$ is elementary, so by @p4-eq-number-of-bars every framework of Kalai of $G$ has $(d - 1) abs(J) - binom(d, 2)$ bars. Two elements of $J$ are related in $G$ if and only if they are
  related in $P$, and by @p4-lem-bars-in-N if and only if they are related in $Q = hyp(d)$, that is, if and only if the two edges have a common node. In this case they are adjacent in $Q$ and, since the edges of $Q$ are edges of $P$, in $G$. So the bars of $G$ are the pairs of edges in $J$ with a common node. Let $delta_x$ be the degree of the node $x$ in the graph $J$. Then $sum_x delta_x = 2 abs(J)$ and
  $ sum_x binom(delta_x, 2) = (d - 1) / 2 sum_x delta_x - binom(d, 2) , quad "that is" quad sum_(x = 1)^d delta_x (d - delta_x) = d(d - 1) . $
  All degrees satisfy $1 <= delta_x <= d - 1$. For such $delta_x$ we have $delta_x (d - delta_x) >= d - 1$, with equality only for $delta_x in {1, d - 1}$. So every $delta_x$ is $1$ or $d - 1$. For $x != i$ we have $delta_x >= d - 2 > 1$, so $delta_x = d - 1$. So $J$ contains all edges at all nodes $x != i$, hence all edges, and $vert G = N$.
]
