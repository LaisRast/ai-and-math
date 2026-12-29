#import "notation.typ": *
#import "fig-crossing.typ": fig-crossing
#import "fig-cube-pieces.typ": fig-cube-pieces

= Uniqueness of decompositions <p4-sec-uniqueness>

By @p4-thm-decomposition an elementary polytope can be cut along sections into elements of $BB_d$. How far are the pieces determined by the polytope? In this section we answer the question for arbitrary $d$-polytopes, elementary or not. Let $m(Sigma)$ be the number of ridges of the simplex $conv Sigma$ that are not faces. If one cuts only along sections with $m <= d - 1$, then the final pieces are unique up to isomorphism (@p4-thm-unique). If sections with $m = d$ are allowed as well,
then this is false in every dimension, and for elementary polytopes there is no additive invariant other than the number of vertices (@p4-thm-additive).

For $d = 4$ the uniqueness theorems are proved in Part III, in @p3-sec-uniqueness. The canonical tree is @p3-thm-canonical there, @p4-thm-unique is @p3-thm-unique-three, @p4-thm-two-sided is @p3-thm-unique-two with @p3-prop-sharp, and the counterexamples in @p4-prop-sharp are those of @p3-prop-sharp. The proofs below are for all $d >= 3$ and do not use Part III. The results on additive functions are proved here only.

Throughout this section $P$ is a $d$-polytope, $d >= 3$. For a section $Sigma$ of $P$ let $M(Sigma) = M_P (Sigma)$ be the set of the ridges of $conv Sigma$ that are not faces of $P$, as in @p4-prop-cut (3), and $m(Sigma) = abs(M(Sigma))$. "On one side of $Sigma$" means on one side of the hyperplane $aff Sigma$.

== Crossing sections <p4-sec-crossing>

#definition[
  A section $Sigma$ of $P$ _separates_ two vertices if they lie strictly on different sides of $Sigma$. Two sections $Sigma$ and $Sigma'$ _cross_ if $Sigma$ separates two elements of $Sigma'$.
] <p4-def-crossing>

We shall see in @p4-lem-crossing that this relation is symmetric. If $Sigma$ does not separate two elements of $Sigma' != Sigma$, then $Sigma'$ is contained in exactly one of the two pieces of $P$ at $Sigma$.

#lemma(name: [for $d = 4$ @p2-lem-sections-of-pieces])[
  Let $Q$ be a piece of $P$ at the section $Sigma$.
  + The sections of $Q$ are the sections $Sigma' != Sigma$ of $P$ with $Sigma' subset vert Q$.
  + For such a section $Sigma'$ we have $M_Q (Sigma') = M_P (Sigma') without M_P (Sigma)$, and $M_P (Sigma') inter M_P (Sigma)$ has at most one element.
] <p4-lem-sections-of-pieces>

#proof[
  By @p4-prop-cut (1) the facets of $Q$ are $conv Sigma$ and the sets $G inter Q$ for the facets $G$ of $P$ that have a vertex strictly on the side of $Q$.

  (1) Let $Sigma' != Sigma$ be a section of $P$ in $Q$, and let $tau subset Sigma'$ have $d - 1$ elements. It lies in a facet $G$ of $P$. If $G$ has a vertex strictly on the side of $Q$, then $tau$ lies in the facet $G inter Q$ of $Q$. Otherwise $tau subset G inter Q subset conv Sigma$. The set $Sigma'$ lies in no facet of $Q$, because it lies in no facet of $P$ and is not $Sigma$. So it is a section of $Q$. Conversely let $Sigma'$ be a section of $Q$. Each subset of $Sigma'$ with $d - 1$ elements lies in a facet of $P$, since every subset of $Sigma$ with $d - 1$ elements does. Suppose that $Sigma' subset G$
  for a facet $G$ of $P$. Then $Sigma' subset G inter Q$, which is a facet of $Q$ or a proper face of $conv Sigma$. In both cases $Sigma'$ lies in a facet of $Q$, a contradiction. So $Sigma'$ is a section of $P$. It is not $Sigma$, which lies in a facet of $Q$.

  (2) Let $tau$ be a ridge of $conv Sigma'$. If $tau$ is a face of $P$, then it is a face of $Q$. If $tau in M_P (Sigma') inter M_P (Sigma)$, then it is a face of the facet $conv Sigma$ of $Q$. Let $tau in M_P (Sigma') without M_P (Sigma)$. Then $tau subset.not Sigma$, since otherwise $tau$ would be a ridge of $conv Sigma$ that is not in $M_P (Sigma)$, so a face of $P$. So the relative interior of $tau$ lies strictly on the side of $Q$. By @p4-prop-cut (3) it lies in the relative interior of a facet $G$ of $P$. So $G inter Q$ is the smallest face of $Q$ that contains $tau$, and
  $tau$ is not a face of $Q$. The last statement holds because two different sets with $d$ elements have at most one common subset with $d - 1$ elements.
]

#lemma(name: [for $d = 4$ @p2-lem-crossing-sections])[
  Let $Sigma$ and $Sigma'$ be sections of $P$, and suppose that $Sigma$ separates the elements $x$, $y$ of $Sigma'$.
  + The face $R = cl(x, y)$ is a $2$-face, $Sigma' inter R = {x, y}$, $Sigma inter R$ consists of two vertices $u$, $v$, and $x y$ and $u v$ are crossing diagonals of $R$. So $Sigma'$ separates $u$ and $v$.
  + The quotient $P \/ R$ is a simplex of dimension $d - 3$. Let $Theta_1, ..., Theta_(d - 2)$ be the $3$-faces of $P$ that contain $R$ (for $d = 3$ this is $Theta_1 = P$), and let $G_i$ be the facet of $P$ that contains $R$ but not $Theta_i$. Then $Sigma' = {x, y, a_1, ..., a_(d - 2)}$ and $Sigma = {u, v, c_1, ..., c_(d - 2)}$ with $a_i, c_i in Theta_i without R$. So $a_i in G_j$ if and only if $i != j$, and the same holds for $c_i$.
  + For all $i$ we have $Sigma' without {a_i} in M(Sigma')$ and $Sigma without {c_i} in M(Sigma)$. In particular $m(Sigma), m(Sigma') >= d - 2$.
] <p4-lem-crossing>

#fig-crossing() <p4-fig-crossing>

The new point for $d >= 5$ is that $P \/ R$ is a simplex although $P$ need not be elementary; for elementary polytopes this is @p4-cor-faces. @p4-fig-crossing (a) shows the face $R$.

#proof[
  (1) By @p4-lem-section (4) no edge of $P$ joins the two sides of $Sigma$, and $x$ and $y$ are related. So $R$ is a $2$-face, and it has vertices strictly on both sides of $Sigma$. By @p4-lem-section (2) and (4), $R inter aff Sigma$ is a diagonal $u v$ of $R$ that is an edge of the simplex $conv Sigma$; so $Sigma inter R = {u, v}$. By @p4-lem-section (3), applied to the section $Sigma'$ and its subset ${x, y}$, $R inter aff Sigma' = conv{x, y}$; so $Sigma' inter R = {x, y}$. The line through $u$ and $v$ separates $x$ and $y$ in the polygon $R$. So the two diagonals cross, and the line through $x$ and
  $y$ separates $u$ and $v$.

  (2) For $d = 3$ we have to show only that the third element of $Sigma'$ is not in $R$, which is (1). Let $d >= 4$ and $A = Sigma' without {x, y}$, a set with $d - 2$ elements. For $B subset A$ put $Phi_B = cl({x, y} union B)$. So $Phi_emptyset = R$, and $Phi_A = P$ because no facet contains $Sigma'$. For $B != A$ the simplex $conv({x, y} union B)$ is not a face of $P$, because $x y$ is not an edge. So $dim Phi_B = abs(B) + 2$ by @p4-lem-section (3), and $Phi_B inter Sigma' = {x, y} union B$. This holds for $B = A$ too, apart from the last equation, which is trivial. Hence $Phi_B \/ R$ is a face of $P \/ R$ of dimension $abs(B) - 1$, and different sets $B$ give different faces.

  _Claim: $Phi_B \/ R$ is a simplex, and its vertices are the $Phi_({a}) \/ R$, $a in B$._ This is clear for $abs(B) = 1$, and for $abs(B) = 2$ because an edge has exactly two vertices. Let $abs(B) >= 3$. The faces $Phi_(B without {a}) \/ R$, $a in B$, are different facets of $Phi_B \/ R$. By induction each of them is a simplex, and its facets are the $Phi_(B without {a, b}) \/ R$, $b in B without {a}$. Such a facet lies in $Phi_(B without {b}) \/ R$ too. So this set of facets of $Phi_B \/ R$ contains with every facet all facets adjacent to it, and it is the set of all facets (@p4-sec-faces). A
  polytope of dimension $abs(B) - 1$ with $abs(B)$ facets is a simplex. Its vertices are the vertices of its facets. This proves the claim.

  For $B = A$ the claim says that $P \/ R$ is a simplex of dimension $d - 3$, and that the $Phi_({a})$, $a in A$, are all the $3$-faces that contain $R$. Each of them contains exactly one element of $A$, which is not in $R$. By (1) the same holds for $Sigma$, $u$, $v$ in place of $Sigma'$, $x$, $y$. This gives the names $a_i$ and $c_i$. For $j != i$ we have $a_i in Theta_i subset G_j$. If $a_i in G_i$, then $Theta_i = cl(x, y, a_i) subset G_i$, a contradiction. The same proof works for $c_i$.

  (3) The set $Sigma' without {a_i}$ contains the vertices $x$ and $y$, which are not adjacent. So its convex hull is not a face. The same holds for $Sigma without {c_i}$.
]

== The canonical tree of pieces <p4-sec-canonical>

Let us cut $P$ along a section, then one of the pieces along a section, and so on, until no piece has a section. By @p4-lem-sections-of-pieces (1) all sections that are used are sections of $P$. We call the set $DD$ of these sections a _decomposition_ of $P$, and the last polytopes its _final pieces_.

#lemma(name: [for $d = 4$ @p2-lem-tree])[
  + Let $DD$ be a set of $n$ pairwise non-crossing sections of $P$. Cutting along the elements of $DD$, in any order, gives the same $n + 1$ polytopes, which we call the pieces of $DD$. The graph whose nodes are the pieces and whose edges are the elements of $DD$, where $Sigma$ joins the two pieces that have the facet $conv Sigma$, is a tree. The facets of a piece $Z$ are the simplices $conv Sigma$ with $Sigma in DD$ in its boundary and the sets $G inter Z$ of dimension $d - 1$, where $G$ is a facet of $P$.
  + The decompositions of $P$ are the maximal sets of pairwise non-crossing sections.
] <p4-lem-tree>

#proof[
  (1) We use induction on $n$. Let $Sigma in DD$ be the first section that is cut. Every other element of $DD$ is contained in exactly one of the two pieces of $P$ at $Sigma$, is a section of it by @p4-lem-sections-of-pieces (1), and the sections in the same piece do not cross there. So one can cut along all of them. The final polytopes are the closures of the connected components of $P without union.big_(Sigma in DD) conv Sigma$, because by @p4-lem-section (1) the hyperplane $aff Sigma$ meets the polytope that is cut in $conv Sigma$ only. So they do not depend on the order. Since the vertices of $Sigma$ are pairwise adjacent in both pieces at
  $Sigma$, the facet $conv Sigma$ is not cut later (@p4-lem-section (4)). So it is a facet of exactly two final pieces, one on each side, and the two trees that exist by induction are joined by one edge. The statement on the facets follows from @p4-prop-cut (1) by induction.

  (2) Sections used in a process of cutting do not cross: a section of a piece at $Sigma$ is contained in this piece. Let $DD$ be a set of pairwise non-crossing sections, and let $Sigma' in.not DD$ be a section that crosses no element of $DD$. In every step $Sigma'$ is contained in one piece, so it is a section of a piece of $DD$. Conversely every section of a piece of $DD$ is a section of $P$ that crosses no element of $DD$. So no piece of $DD$ has a section if and only if $DD$ is maximal.
]

#theorem(name: [canonical tree; for $d = 4$ @p3-thm-canonical])[
  Let $DD_0$ be the set of the sections of $P$ that are crossed by no other section. It contains all sections with $m <= d - 3$. Every decomposition of $P$ contains $DD_0$. The pieces of $DD_0$ and their tree depend only on the type of $P$, and in such a piece every section is crossed by another section of the same piece.
] <p4-thm-canonical>

#proof[
  The second sentence is @p4-lem-crossing (3), and the third follows from @p4-lem-tree (2). Whether two sections cross can be seen in the graph of $P$, by @p4-prop-cut (2); so $DD_0$ depends only on the type.

  Let $Sigma$ be a section of the piece $Z$ of $DD_0$. It is a section of $P$ and not in $DD_0$, because the elements of $DD_0$ that lie in $Z$ are vertex sets of facets of $Z$. So it is crossed by a section $Sigma'$ of $P$, with the diagonals $x y$ and $u v$ of @p4-lem-crossing (1), and $Sigma' in.not DD_0$. No element of $DD_0$ crosses $Sigma'$, so $Sigma'$ is contained in one piece $Z'$ of $DD_0$. Suppose that $Z' != Z$. Then some $Sigma_0 in DD_0$ has $Z$ and $Z'$ on different sides. The common point of the segments $u v subset Z$ and $x y subset Z'$ lies in $aff Sigma_0$.
  It is an interior point of both segments, and each segment lies weakly on one side of $Sigma_0$. So $x, y, u, v in aff Sigma_0$, and by @p4-lem-section (1) they are elements of $Sigma_0$. But four points in a plane are affinely dependent, a contradiction. So $Z' = Z$.
]

#corollary[
  If all $2$-faces of $P$ are triangles, then no two sections of $P$ cross, and $P$ has exactly one decomposition.
] <p4-cor-unique-two-simplicial>

#proof[
  By @p4-lem-crossing (1) crossing sections give a $2$-face with two crossing diagonals.
]

So the decomposition of a $2$-simplicial elementary polytope in @p4-cor-two-simplicial is unique. For $m <= d - 2$ the sections that cross can be described completely. Part (1) of the following result is used in the proof of @p4-thm-two-sided; part (2) is not used later in this part. Both are used in Part V.

#proposition[
  + Two sections $Sigma$, $Sigma'$ cross and satisfy $m(Sigma), m(Sigma') <= d - 2$ if and only if there are a $2$-face $R$ with crossing diagonals $x y$, $u v$ and a set $A$ with $d - 2$ elements such that $Sigma' = {x, y} union A$, $Sigma = {u, v} union A$, both are sections, and ${z} union A$ is a face of $P$ for $z = x, y, u, v$.
  + Let $R$ be a $2$-face such that $P \/ R$ is a simplex, $A$ a set of vertices with exactly one element $a_i$ in each $Theta_i without R$, where $Theta_i$, $G_i$ are as in @p4-lem-crossing (2), and let $X$ be the set of the vertices $z$ of $R$ for which ${z} union A$ is a face of $P$. Suppose that $X$ has $k >= 4$ elements. Then $conv(X union A)$ is the $(d - 2)$-fold pyramid $A * conv X$ over a $k$-gon, and each of its facets lies in $partial P$ or is $conv W$ for a section $W$ with $m(W) <= d - 2$ that is crossed by no section with $m <= d - 2$. If one cuts along these sections $W$, then $conv(X union A)$ is a
    piece, and its decompositions correspond to the triangulations of the $k$-gon $conv X$; each of them consists of $k - 2$ simplices.
] <p4-prop-small-m>

So, if only sections with $m <= d - 2$, computed in $P$, are used, the only freedom is the choice of a triangulation for some polygons.

#proof[
  (1) Let $Sigma$ and $Sigma'$ cross, with the notation of @p4-lem-crossing, and let both numbers be at most $d - 2$. By @p4-lem-crossing (3), $M(Sigma')$ consists of the sets $Sigma' without {a_i}$. So with $A = {a_1, ..., a_(d - 2)}$ the other two ridges ${x} union A$ and ${y} union A$ are faces of $P$. Similarly ${u} union C$ and ${v} union C$ are faces, $C = {c_1, ..., c_(d - 2)}$. Suppose that $a_i != c_i$ for some $i$. By @p4-lem-crossing the only element of $Sigma$ in $Theta_i without R$ is $c_i$, so $a_i in.not Sigma$, and $a_i$ lies strictly on one side of $Sigma$ (@p4-lem-section (1)). But it is adjacent to $x$
  and to $y$, which lie strictly on different sides, against @p4-lem-section (4). So $A = C$. Conversely suppose that the sets are as described. The interiors of the segments $x y$ and $u v$ have a common point, which lies in $aff Sigma$, and $x, y in.not Sigma$. So $Sigma$ separates $x$ and $y$. The ridges of $conv Sigma'$ other than ${x} union A$ and ${y} union A$ are $d - 2$ in number. So $m(Sigma') <= d - 2$, and the same holds for $Sigma$.

  (2) Let $L$ be the direction space of $aff R$. Since $P \/ R$ is a simplex, the image in $bb(R)^d \/ L$ of the cone spanned by $P - vb(z)$, $vb(z)$ in the relative interior of $R$, is generated by $d - 2$ linearly independent vectors, one for each $Theta_i$, and the image of $vb(a)_i - vb(z)$ is a positive multiple of the $i$-th. So $conv(X union A) = A * conv X$. Its facets are the sets $(A without {a_i}) * conv X$, which lie in $G_i$, and the simplices on $W = A union {x, x'}$ for the edges $x x'$ of the polygon $conv X$. Let $W$ be such a set. Each of its subsets with $d - 1$ elements
  lies in a facet of $P$: $W without {a_i} subset G_i$, and $W without {x}$ and $W without {x'}$ are faces. So $W$ is a section or lies in a facet $F$. In the second case, $aff(W without {a_i})$ supports $F$, since $G_i inter F$ contains $W without {a_i}$ and not $a_i$, and the hyperplanes in $aff F$ spanned by the faces $W without {x}$ and $W without {x'}$ support $F$ as well. So $F subset conv W$, and $conv W = F subset partial P$. In the first case $m(W) <= d - 2$. Suppose that a section $Sigma''$ with $m(Sigma'') <= d - 2$ crosses $W$. By (1), $W = {p, q} union A'$ and
  $Sigma'' = {r, s} union A'$, where $p$ and $q$ are not adjacent. All pairs in $W$ other than ${x, x'}$ lie in one of the faces $A union {x}$, $A union {x'}$, which are simplices, so they are adjacent. So ${p, q} = {x, x'}$, $A' = A$, the $2$-face in (1) is $cl(x, x') = R$, and $r, s in X$. But a diagonal $r s$ of $R$ with $r, s in X$ does not cross $x x'$, because $x$ and $x'$ are consecutive in $X$. This is a contradiction.

  So the sections $W$ do not cross, and we can cut along them. All facets of $conv(X union A)$ lie in $partial P$ or are $conv W$ for one of these sections. So $conv(X union A)$ is a piece. By @p4-prop-separators its sections are the sets with $d$ elements that separate its graph. Such a set contains all apexes, that is $A$, and two vertices of the polygon $conv X$ that are not adjacent. Two of them cross if and only if the two diagonals of the $k$-gon cross. So the decompositions correspond to the triangulations of the $k$-gon by diagonals, and a triangle $x x' x''$ gives the piece $A * conv{x, x', x''}$, a simplex.
]

== Uniqueness for sections with $m <= d - 1$ <p4-sec-unique-theorem>

The next lemma is a part of the proof of @p4-thm-unique. It is stated separately, because it is also used in Part V. An example is @p4-fig-crossing (b), (c).

#lemma[
  Let $P$ be a $d$-polytope, $d >= 3$, and let $Sigma'$ and $Sigma$ be crossing sections, with the notation of @p4-lem-crossing, $A = {a_1, ..., a_(d-2)}$ and $C = {c_1, ..., c_(d - 2)}$. Suppose that $A != C$ and that ${x} union A$ and ${u} union C$ are faces of $P$. Let $W_v = {v, x} union A$ and $W_y = {y, u} union C$.
  + There is a facet $G''$ of $P$ with ${y, v} union A union C subset G''$ and $x, u in.not G''$.
  + Each of $W_v$, $W_y$ is a section with $m <= d - 1$ or the vertex set of a facet of $P$.
  + Those of $W_v$, $W_y$ that are sections cross neither $Sigma$ nor $Sigma'$ nor each other. If $W_y$ is a section, then $v$ and $x$ are strictly on one side of it and the $a_i$ weakly on this side; if $W_v$ is a section, then the same holds for $y$ and $u$ and the $c_i$.
] <p4-lem-third-facet>

#proof[
  _The facet $G''$._ After renumbering, $a_1 != c_1$. By @p4-lem-crossing the only element of $Sigma$ in $Theta_1 without R$ is $c_1$. So $a_1 in.not Sigma$. Since $a_1$ is adjacent to $x$, it is not on the side of $y$. So $Sigma$ separates the elements $a_1$ and $y$ of $Sigma'$. By @p4-lem-crossing (1) the face $R' = cl(a_1, y)$ is a $2$-face, and $Sigma inter R'$ consists of two vertices that are not adjacent. Since $R' subset Theta_1$, they are in ${u, v, c_1}$. They are not $u$, $v$, because $cl(u, v) = R$ does not contain $a_1$, and not $u$, $c_1$, which are adjacent. So $Sigma inter R' = {v, c_1}$. The two different $2$-faces $R$ and $R'$ both contain $y$ and
  $v$. So $y v$ is an edge.

  Let $G''$ be a facet of $P$ that contains $Sigma' without {x}$. It contains $a_1$ and $y$, so it contains $R'$ and $v$. It does not contain $x$, because no facet contains $Sigma'$. It is none of the $G_i$, since $a_i in.not G_i$. We apply @p4-lem-crossing (2) to the $2$-face $R'$: exactly $d - 2$ facets of $P$ contain $R'$, and each of them contains all but one of the elements of $Sigma without {v, c_1}$, a different one for each facet. The facets $G_2, ..., G_(d - 2)$ contain $a_1$ and $y$, so $R'$, and $G_j$ does not contain $c_j$. So $G''$ is the facet that does not contain $u$, and it contains all $c_i$:
  $ {y, v} union A union C subset G'' , quad quad x, u in.not G'' . $ <p4-eq-third-facet>
  This is (1). This statement and the assumptions of the lemma are symmetric with respect to the exchange of $(x, y, A)$ and $(u, v, C)$.

  _The two sets._ The exchange above maps $W_v$ to $W_y$. The subsets of $W_v$ with $d - 1$ elements lie in facets: $W_v without {a_i} subset G_i$, $W_v without {x} subset G''$, and $W_v without {v} = {x} union A$ is a face. So $W_v$ is a section with $m(W_v) <= d - 1$, or it lies in a facet $F$. In the second case, $v$ is not in the affine hull of the face ${x} union A$, so $conv W_v$ is a $(d-1)$-simplex, and $F != G_i$, $F != G''$. In $aff F$ the hyperplanes spanned by the facets of this simplex all support $F$, by the list just given. So $F = conv W_v$. The
  same holds for $W_y$. This proves (2).

  _The sections do not cross._ The sets $W_v$ and $Sigma'$ have $d - 1$ common elements, so they do not cross. Let $W_y$ be a section. It contains $y$ and $u$, but no other of the points $x$, $u$, $y$, $v$, and no other element of it is in $R$. So its hyperplane meets $R$ in the segment $y u$. In the cyclic order of $R$ the points are $y, v, x, u$; so $v$ and $x$ are strictly on the same side of $W_y$. The $a_i$ are adjacent to $x$, so they are weakly on this side. So $W_y$ crosses neither $Sigma'$ nor $W_v$. By symmetry $W_v$ does not cross $Sigma$, and if it is a section, then $y$ and $u$ are strictly on one side of it and
  the $c_i$ weakly.
]

#theorem(name: [for $d = 4$ @p3-thm-unique-three])[
  Let $P$ be a $d$-polytope, $d >= 3$. Starting from $P$, replace a polytope by its two pieces at a section with $m <= d - 1$, where $m$ is computed in the polytope that is cut, as long as this is possible. The multiset of the types of the final polytopes does not depend on the choices.
] <p4-thm-unique>

For sections with $m = 0$, that is, for connected sums along simplices, uniqueness is due to Nevo, Pineda-Villavicencio, Ugon and Yost [NPUY20, §3, Lemma 3.2 and the text after it], for all $d >= 3$. The assumption $m <= d - 1$ cannot be weakened, see @p4-prop-sharp.

#proof[
  _Reduction._ We use induction on $f_0 (P)$. For polytopes $Q$ with fewer vertices let $n(Q)$ be the final multiset, which is unique by induction. Let $Sigma'$ and $Sigma$ be two possible first cuts. We have to show that the sum of the $n(Q)$ over the two pieces at $Sigma'$ is the same as for $Sigma$. By induction this sum does not change when the pieces are cut further along sections with $m <= d - 1$. If $Sigma'$ and $Sigma$ do not cross, then after the cut along one of them one can cut along the other, because the number $m$ does not grow (@p4-lem-sections-of-pieces (2)), and the result is the same for both orders.

  Let $Sigma'$ and $Sigma$ cross, with the notation of @p4-lem-crossing, $A = {a_1, ..., a_(d-2)}$ and $C = {c_1, ..., c_(d - 2)}$. By @p4-lem-crossing (3) and since $m(Sigma') <= d - 1$, one of the ridges ${x} union A$ and ${y} union A$ of $conv Sigma'$ is a face of $P$. We choose the names such that
  #align(center)[${x} union A$ and ${u} union C$ are faces of $P$.]
  Then $x$ is adjacent to all $a_i$ and $u$ to all $c_i$. It is enough to find further cuts, allowed after the cut along $Sigma'$ and after the cut along $Sigma$, respectively, that lead to the same types.

  _Case 1: $A = C$._ For $p in {x, y}$ and $q in {u, v}$ let $W_(p q) = A union {p, q}$. Its subsets with $d - 1$ elements lie in facets: $W_(p q) without {a_i} subset G_i$, $A union {p} subset Sigma'$, $A union {q} subset Sigma$. So $W_(p q)$ is a section or lies in a facet. The points $x, u, y, v$ are in this cyclic order the vertices of a convex quadrilateral in $R$, and $p q$ is one of its sides. If $W_(p q)$ is a section, then its hyperplane meets $R$ in a face of $conv W_(p q)$, so in the segment $p q$. So the other two of the four points are strictly on the same side of $W_(p q)$. It follows
  that the sets $W_(p q)$ that are sections cross neither each other nor $Sigma$, $Sigma'$.

  We show that all these cuts are allowed, after $Sigma'$ and after $Sigma$. The sets $A union {x}$ and $A union {u}$ are faces of $P$. So $m(W_(x u)) <= d - 2$, and $m(W_(x v)), m(W_(y u)) <= d - 1$. If $m(W_(y v)) = d$, then $A union {y}$ and $A union {v}$ are not faces of $P$. Then $A union {y}$ is a common element of $M(Sigma')$ and $M(W_(y v))$, and by @p4-lem-sections-of-pieces (2) after the cut along $Sigma'$ the number for $W_(y v)$ is $d - 1$. After the cut along $Sigma$ the same holds because of $A union {v}$.

  After the cuts along $Sigma'$ and the sections $W_(p q)$ the pieces are the following. The simplex $conv(Sigma' union {u})$ has the facets $conv Sigma'$, $conv W_(x u)$, $conv W_(y u)$ and $conv((Sigma' without {a_i}) union {u}) subset G_i$. So each of its facets lies in $partial P$ or belongs to a cut, and it is a piece. The same holds for $conv(Sigma' union {v})$. The other pieces are the parts of $P$ behind the sections $W_(p q)$. After the cuts along $Sigma$ and the $W_(p q)$ the pieces are the simplices $conv(Sigma union {x})$ and $conv(Sigma union {y})$ and the same parts behind the $W_(p q)$. So
  the types agree.

  _Case 2: $A != C$._ After renumbering, $a_1 != c_1$. Then $c_1 in.not Sigma'$, since $a_1$ is the only element of $Sigma'$ in $Theta_1 without R$. We use @p4-lem-third-facet with its notation. The situation is symmetric with respect to the exchange of $(x, y, A)$ and $(u, v, C)$.

  _The pieces._ Cut $P$ along $Sigma'$ and those of $W_v$, $W_y$ that are sections. The simplex $conv(Sigma' union {v})$ has the facets $conv Sigma'$, $conv W_v$, $conv(Sigma' union {v} without {a_i}) subset G_i$ and $conv({y, v} union A) subset G''$. So it is a piece. If $W_v$ is a section, let $P_v$ be the part of $P$ behind it, on the side without $y$. If $W_y$ is a section, let $P_y$ be the part behind it, on the side without $v$. Since the other sections are not behind $W_v$ and $W_y$, these are pieces. By @p4-lem-tree (1) there is exactly one more piece, which we call $Z_1$. The pieces on the side of $Sigma'$ that contains $v$ are
  $conv(Sigma' union {v})$ and $P_v$. In the same way, the cuts along $Sigma$ and those of $W_v$, $W_y$ that are sections give the simplex $conv(Sigma union {y})$, the same $P_v$ and $P_y$, and one more piece $Z_2$. We show that $Z_1$ and $Z_2$ have the same type. This completes the proof.

  Let $O$ be the set of all vertices of $P$ except $y$, $v$ and the vertices strictly behind $W_v$ and $W_y$. By the description of the pieces
  $ vert Z_1 = O union {y} , quad vert Z_2 = O union {v} , quad quad {x, u} union A union C subset O . $

  _Claim. Let $F$ be a facet of $P$ with $y in F$, $F != conv W_y$ and $dim(F inter Z_1) = d - 1$. Then $F$ is $G''$ or one of the $G_i$._ Let $Q$ be the piece of $P$ at $W_y$ on the side of $v$, or $Q = P$ if $W_y$ is not a section. So $Z_1 subset Q$. The simplex $conv(W_y union {v}) subset Q$ has $d$ facets that contain $y$, namely $conv W_y$, $conv(W_y union {v} without {c_i}) subset G_i$ and $conv(W_y union {v} without {u}) subset G''$, by @p4-eq-third-facet. All of them lie in supporting hyperplanes of $Q$. So near $y$ the polytope $Q$ coincides with the simplex, and the facets of $Q$ that contain $y$ are $conv W_y$, the
  $G_i inter Q$ and $G'' inter Q$. The set $F inter Q$ is a facet of $Q$ that contains $y$ and is not $conv W_y$. This proves the claim. By symmetry, _a facet $F != conv W_v$ of $P$ with $v in F$ and $dim(F inter Z_2) = d - 1$ is $G''$ or one of the $G_i$._

  _The facets of $Z_1$_ have by @p4-lem-tree (1) the following vertex sets:
  - $Sigma' = {y} union ({x} union A)$ and $W_y = {y} union ({u} union C)$;
  - $F inter (O union {y})$ for $F = G''$ and $F = G_1, ..., G_(d - 2)$. Indeed, these are the only other facets of $P$ through $y$ that can occur, by the claim, and they do occur: $G_i$ contains $Sigma' without {a_i}$ and $u in.not aff Sigma'$, and $G''$ contains $Sigma' without {x}$ and $c_1 in.not aff Sigma'$; so the dimension of $F inter Z_1$ is $d - 1$;
  - the sets $F inter O$ of dimension $d - 1$ for the facets $F$ of $P$ with $y in.not F$. For these also $v in.not F$: otherwise $dim(F inter Z_2) = d - 1$, and $F$ would be $conv W_v$ or $G''$ or a $G_i$; the last ones contain $y$, and $W_v inter O = {x} union A$ has only $d - 1$ elements.

  By symmetry the facets of $Z_2$ have the vertex sets ${v} union ({u} union C) = Sigma$ and ${v} union ({x} union A) = W_v$, the sets $F inter (O union {v})$ for $F = G''$ and $F = G_i$, and the sets $F inter O$ of dimension $d - 1$ with $y, v in.not F$. The facets $G''$ and $G_i$ contain both $y$ and $v$. So the bijection $O union {y} -> O union {v}$ that maps $y$ to $v$ and is the identity on $O$ maps the facets of $Z_1$ to the facets of $Z_2$.
]

#remark[
  In Case 1 the assumption $m <= d - 1$ was used only to see that the cuts are allowed. So if sections with $m = d$ are allowed, uniqueness can fail only through crossing sections as in Case 2 for which ${x} union A$ and ${y} union A$, or ${u} union C$ and ${v} union C$, are not faces. If for example ${u} union C$ is not a face, then $conv W_y$ can be a proper subset of a facet, and $Z_1$ and $Z_2$ can be different.
] <p4-rem-case-one>

== Sections with $m = d$ <p4-sec-sharp>

#proposition[
  For every $d >= 3$ the polytope $pyr^(d - 3)$ of the $3$-cube has a decomposition with five pieces, all of them simplices, and a decomposition with three pieces, two simplices and $pyr^(d - 3)$ of the octahedron. All its sections have $m = d$.
] <p4-prop-sharp>

#fig-cube-pieces() <p4-fig-cube-pieces>

#proof[
  _The cube._ Let the vertices be the points in ${0, 1}^3$. The elements $p, q, r$ of a section are pairwise related, so any two of them agree in a coordinate, and there is no coordinate in which all three agree. Suppose that two of them, $p$ and $q$, differ only in the first coordinate. Then $r$ differs from both in the other two coordinates, and in the first from one of them, a contradiction. So any two of $p$, $q$, $r$ differ in exactly two coordinates, and they are three of the four vertices of one parity. So ${p, q, r} = N(w)$ for a vertex $w$. Conversely $N(w)$ is a section by @p4-cor-no-section (2). None of the
  edges of the triangle on $N(w)$ is an edge of the cube, so $m = 3$. The section $N(w)$ separates $w$ from all other vertices outside $N(w)$. So $N(w)$ and $N(w')$ cross if and only if $w$ and $w'$ are adjacent. The four sections $N(w)$ for the vertices $w$ of even parity do not cross. They cut off four tetrahedra, and the convex hull of the vertices of odd parity, a tetrahedron, remains. If $w$ and $w'$ are opposite vertices, then $N(w)$ and $N(w')$ cut off two tetrahedra, and the other six vertices form an octahedron, which has no section, since its graph is $4$-connected. See @p4-fig-cube-pieces.

  _Pyramids._ By @p4-lem-pyramid (2) the sections of $e * Q$ are the sets ${e} union Sigma$ for the sections $Sigma$ of $Q$, and the pieces are the pyramids over the pieces of $Q$. The ridges of $conv({e} union Sigma)$ are $conv Sigma$, which is not a face, and the sets ${e} union tau$ for the ridges $tau$ of $conv Sigma$; such a set is a face of $e * Q$ if and only if $tau$ is a face of $Q$. So $m({e} union Sigma) = m(Sigma) + 1$.
]

#proposition(name: "an exchange for hypersimplices")[
  Let $d >= 3$, and let $P$ be the convex hull of $hyp(d + 1)$ and the point $2 vb(e)_1$. Then $P$ is an elementary $d$-polytope. It has a decomposition with the pieces $hyp(d + 1)$ and one simplex, and it can be cut along $d$ sections into $d$ simplices and the pyramid over $hyp(d)$.
] <p4-prop-exchange>

For $d >= 4$ all these pieces are elements of $BB_d$. For $d = 3$ the pieces are an octahedron and a tetrahedron in the first case, and four tetrahedra in the second; here $P$ is a cube of which one corner has been cut off by the plane through the three neighbours of a vertex.

#proof[
  In the hyperplane $sum_i x_i = 2$ of $bb(R)^(d + 1)$ consider the simplex ${x >= 0}$ with the vertices $2 vb(e)_i$. Cutting off all corners by the inequalities $x_i <= 1$ gives $hyp(d + 1)$, and the corners ${x_i > 1}$ are disjoint. If the first corner is not cut off, one obtains $P$. So $P$ has the facets $O_l = {x_l = 0}$, $1 <= l <= d + 1$, and $T_i = {x_i = 1}$, $2 <= i <= d + 1$, and the vertices $w = 2 vb(e)_1$ and $i j$, $i < j$. We use that two vertices with $d - 1$ common facets at a simple vertex are adjacent.

  The vertex $w$ lies in exactly the $d$ facets $O_l$, $l != 1$. So it is simple, and $N(w) = {1 j : j >= 2}$. By @p4-cor-no-section (2) this is a section, and the pieces are a simplex and the convex hull of all $i j$, which is $hyp(d + 1)$. For $d = 3$ this is an octahedron; for $d >= 4$ it has no section by @p4-lem-blocks (1). By @p4-prop-additive $P$ is elementary.

  Let $i >= 2$. The vertex $1 i$ lies in the facets $O_l$, $l != 1, i$, and in $T_i$. These are $d$ facets, so it is simple. Its neighbours are $w$ and the $i j$ with $j != 1, i$: these are $d$ vertices, and each of them lies in $d - 1$ of the $d$ facets. So $N(1 i)$ is a section that isolates $1 i$, and it contains no vertex $1 j$. So the $d$ sections $N(1 i)$, $i >= 2$, do not cross. They cut off $d$ simplices. The remaining piece is the convex hull of $w$ and the $i j$ with $i, j >= 2$. The latter form the hypersimplex $hyp(d)$ in the hyperplane $x_1 = 0$. So this piece is a pyramid over $hyp(d)$.
]

== Additive functions <p4-sec-additive>

A function $phi$ on the types of $d$-polytopes of some class, with values in an abelian group, is called _additive for a set of cuts_ if $phi(P) = phi(Q_1) + phi(Q_2)$ for all these cuts, where $Q_1$ and $Q_2$ are the pieces. For cuts with $m <= d - 1$ there are many additive functions: let $cal(E)$ be the set of the types of elementary $d$-polytopes that have no section with $m <= d - 1$. By @p4-thm-unique the number of final pieces of a given type in $cal(E)$ is an additive function, and every function on $cal(E)$ extends uniquely to an additive function. If all cuts are allowed, then on elementary polytopes there is essentially one additive function, the
number of vertices.

#theorem[
  Let $d >= 4$, and let $phi$ be a function on the types of elementary $d$-polytopes with values in an abelian group that is additive for all cuts along sections. Then $phi(P) = (f_0 (P) - d) dot phi(Delta_d)$ for all $P$, where $Delta_d$ is the $d$-simplex.
] <p4-thm-additive>

On all $d$-polytopes $g_2$ is another function that is additive for all cuts (@p4-prop-additive). By @p4-thm-additive neither the number of pieces of a decomposition nor the number of hypersimplices or of non-simplices among them is determined by $P$, and @p4-prop-sharp and @p4-prop-exchange give examples. This is the answer to the question how far the pieces in @p4-thm-decomposition are unique.

The proof uses the case $d = 3$, and for this case the reduction of $3$-polytopes to the tetrahedron that is behind Steinitz' theorem. Let $K$ be a $3$-polytope other than the tetrahedron. If $v$ is a simple vertex of $K$, let $K - v = conv(vert K without {v})$. By @p4-cor-no-section (2) this is the piece of $K$ at the section $N(v)$ that does not contain $v$. By @p4-prop-cut (1) its graph arises from that of $K$ by deleting $v$ and joining the three neighbours of $v$ pairwise. If $T$ is a triangular face of $K$, it is a simple vertex of $K^*$, and we put $K_T = (K^* - T)^*$. We call the passage from $K$ to $K - v$ or to $K_T$ a _step_. These are the steps of @p2-sec-pyr-moves, without the words on planar graphs: $K - v$ is a $Y Delta$-step and $K_T$ a $Delta Y$-step. By @p2-lem-rooted, applied to $K$ or to $K^*$, one of which has a triangular face,
$ #[every $3$-polytope is transformed into a tetrahedron by finitely many steps.] $ <p4-eq-steps>
Here one uses that the polar of a step is a step.

#lemma[
  Let $phi$ be a function on the types of $3$-polytopes with values in an abelian group that is additive for all cuts along sections. Then $phi(K) = (f_0 (K) - 3) dot phi(Delta_3)$ for all $K$.
] <p4-lem-additive-three>

#proof[
  The function $f_0 - 3$ is additive for all cuts, because $f_0(K_1) + f_0(K_2) = f_0(K) + 3$ for the pieces. So $psi(K) = phi(K) - (f_0 (K) - 3) phi(Delta_3)$ is additive, and $psi(Delta_3) = 0$. If $v$ is a simple vertex of $K != Delta_3$, then the pieces at $N(v)$ are a tetrahedron and $K - v$. So
  $ psi(K) = psi(K - v) . $ <p4-eq-remove-simple>
  We show that $psi(K) = psi(K_T)$ for every triangular face $T$ of $K != Delta_3$. Then $psi(K) = psi(Delta_3) = 0$ for all $K$ by @p4-eq-steps.

  _The polytope $K_T$._ Let $F_1$, $F_2$, $F_3$ be the faces adjacent to $T$. They are the neighbours of the vertex $T$ of $K^*$. By @p4-prop-cut (1), applied to $K^*$ and its section ${F_1, F_2, F_3}$, the faces of $K_T$ are the faces of $K$ other than $T$. Its vertices are a new vertex $y$, which lies exactly in $F_1$, $F_2$, $F_3$, and the vertices of $K$ that lie in a face other than $T$, $F_1$, $F_2$, $F_3$; their incidences are those of $K$. The vertices of $K$ that are lost are the vertices $a_1, ..., a_i$ of $T$ that are simple in $K$. Indeed, a vertex $p in.not T$ that lies in no other face than $F_1$, $F_2$, $F_3$ lies in all three of them. Then ${F_1, F_2, F_3}$ is the vertex set of a face of $K^*$ and of the section $N(T)$, which is impossible.

  The vertex $y$ is simple. Let $T^*$ be the set of its three neighbours. For $j != k$ let $a$ be the vertex of $T$ in $F_j inter F_k$. If $a$ is not simple, the neighbour of $y$ in $F_j inter F_k$ is $a$. If $a = a_l$ is simple, it is the neighbour $p_l$ of $a_l$ outside $T$, which is not lost. So $T^*$ consists of the vertices of $T$ that are not simple and of $p_1, ..., p_i$, and these three vertices are different.

  _The case $f_0 (K) - i >= 4$._ We remove $a_1, ..., a_i$ from $K$ one after the other. When $a_1$ is removed, its neighbours, the other two vertices of $T$ and $p_1$, are joined pairwise. So in the graph of $K - a_1$ the vertex $p_1$ takes the place of $a_1$ in the triangle, and $a_2$ still has exactly three neighbours, since $p_1 != p_2$. The same holds in the next step. Before each removal there are at least five vertices, so the polytope is not a tetrahedron. We arrive at a $3$-polytope $K'$ whose vertices are the vertices of $K$ except $a_1, ..., a_i$. Its edges are the edges of $K$ between these vertices and the three pairs in $T^*$. The $3$-polytope $K_T$ has at least five
  vertices, so it is not a tetrahedron, and $K_T - y$ has the same vertices as $K'$. Two of them are joined by an edge of $K_T$ if and only if they have two common faces in $K$ other than $T$, that is, if they are adjacent in $K$ and not both in $T$. In $K_T - y$ the pairs in $T^*$ are added, and among them is every pair of vertices of $T$ that are not simple. So $K'$ and $K_T - y$ have the same graph, and they have the same type, since the type of a $3$-polytope is determined by its graph [Zie95, Lecture 4]. By @p4-eq-remove-simple, $psi(K) = psi(K') = psi(K_T - y) = psi(K_T)$.

  _The case $f_0 (K) - i = 3$._ Smaller values do not occur, since $K_T$ has $f_0 (K) - i + 1$ vertices. So $K_T$ is a tetrahedron and $psi(K_T) = 0$. As above we remove $a_1, ..., a_(i - 1)$ from $K$. Before each removal there are at least five vertices, and at the end there are four. So $psi(K) = psi(Delta_3) = 0$.
]

#proof(title: [Proof of @p4-thm-additive])[
  Let $psi(P) = phi(P) - (f_0 (P) - d) phi(Delta_d)$. This function is additive for all cuts, and $psi(Delta_d) = 0$. By @p4-thm-decomposition it is enough to show that $psi = 0$ on $BB_d$.

  Let $E$ be a set of $d - 3$ apexes. By @p4-lem-pyramid (2) and @p4-prop-separators the pieces of $E * K$ at the section $E union Sigma$ are $E * K_1$ and $E * K_2$, where $K_1$ and $K_2$ are the pieces of the $3$-polytope $K$ at $Sigma$. So $K |-> psi(E * K)$ is additive for all cuts, and it is zero for $K = Delta_3$. By @p4-lem-additive-three it is zero for all $K$.

  Let $5 <= m <= d + 1$ and $abs(E) = d - m + 1$. Take the polytope of @p4-prop-exchange for $d = m - 1$, and the pyramids with the apexes $E$ over it and all pieces. Since $psi$ vanishes on simplices, the two decompositions give
  $ psi(E * hyp(m)) = psi(E * pyr(hyp(m - 1))) = psi(E' * hyp(m - 1)) $
  with $abs(E') = abs(E) + 1$. After $m - 4$ such steps we arrive at $hyp(4)$, the octahedron, with $d - 3$ apexes, where $psi$ is zero.
]

== The polar <p4-sec-dual-sections>

A _dual section_ of a $d$-polytope $P$ is a set $Phi$ of $d$ facets such that any $d - 1$ of them have a common vertex and all $d$ have none; that is, a section of $P^*$. By @p4-prop-separators, applied to $P^*$, a set of $d$ facets is a dual section if and only if the remaining facets do not form a connected graph, where two facets are joined if they share a ridge. If $P$ is elementary, then by @p4-thm-polar and @p4-thm-cliques $d$ facets form a dual section if and only if they have no common vertex and any two of them have a common face of dimension at least $d - 3$. The simplest dual sections are the $d$ facets adjacent to a simplex facet. An elementary $d$-polytope, $d >= 4$, that has neither
a section nor a dual section is a simplex (@p4-cor-polar).

There is no simple relation between the decompositions of $P$ and those of $P^*$. The bipyramid over a $(d-1)$-simplex has exactly one section and two pieces, while its polar, the prism, can be cut into $d$ simplices (@p4-ex-prism).

One can also cut $P$ and $P^*$ alternately. A cut of $P^*$ along a section replaces $P$ by the polars of the two pieces of $P^*$. The next theorem says for which sections the final types are still unique. The number $m$ is always computed in the polytope that is cut, and "$m <= -1$" means that the cut is never allowed.

#theorem(name: [for $d = 4$ and $j, k >= 0$ contained in @p3-thm-unique-two and @p3-prop-sharp])[
  Let $d >= 3$ and $-1 <= j, k <= d$. Starting from a $d$-polytope $P$, replace a polytope by its pieces at a section with $m <= j$, or by the polars of the pieces of its polar at a section with $m <= k$, as long as this is possible. The multiset of the types of the final polytopes is independent of the choices for all $d$-polytopes $P$ if and only if $j, k <= d - 2$, or one of $j$, $k$ is $-1$ and the other one is at most $d - 1$.
] <p4-thm-two-sided>

If $j$ and $k$ are not both $d$, every process ends. Indeed, let $lambda(P) = f_0 (P) + f_(d - 1)(P) - 2(d + 1) >= 0$; it is zero only for the simplex, which has no section. By @p4-prop-cut
$ lambda(P) = lambda(Q_1) + lambda(Q_2) + d - m(Sigma) $ <p4-eq-lambda-cut>
for the pieces at a section $Sigma$, and the same holds for cuts of $P^*$. So $lambda$ does not grow, and if it is the same for a piece as for $P$, then $m(Sigma) = d$, the other piece is a simplex, and this piece has one vertex less than $P$ (for a cut of $P$) or one facet less (for a cut of $P^*$). If $k < d$, the second case does not occur, so for every piece the pair $(lambda, f_0)$ is lexicographically smaller than for the polytope that is cut; if $j < d$, use $(lambda, f_(d - 1))$. So the process ends. For $j = k = d$ there are infinite processes. For example, cut the $d$-cube along $N(v)$. In the piece without $v$ the $d$ facets adjacent to the new simplex facet form a dual section with $m = d$, and the cut along it gives a simplex and again a polytope of the type of the $d$-cube. In this case the theorem speaks about the processes that end.

If one of the two numbers is $-1$, this is @p4-thm-unique, with @p4-prop-sharp for the case $d$; for a bound smaller than $d - 1$ the proof of @p4-thm-unique applies, because two sections with $m <= d - 3$ do not cross, and for $d - 2$ only Case 1 occurs, by @p4-prop-small-m (1). There all four sets ${z} union A$, $z = x, y, u, v$, are faces. So at most the $d - 2$ ridges $W_(p q) without {a_i}$ of $conv W_(p q)$ are not faces, and the cuts along the $W_(p q)$ are allowed. The new case is that of a section of $P$ and a section of $P^*$. We need some notation.

Let $Sigma$ be a section of $P$ and $Phi = {F_1, ..., F_d}$ a dual section, with $m(Sigma) <= d - 2$ and $m(Phi) <= d - 2$, where $m(Phi)$ is computed in $P^*$. Let $V_1$, $V_2$ be the sets of the vertices of $P$ on side $1$ and on side $2$ of $Sigma$. Let $cal(H)_c$ be the set of the cut facets, and $cal(H)_1$, $cal(H)_2$ the sets of the other facets that have a vertex in $V_1$ or in $V_2$, respectively. So $abs(cal(H)_c) = m(Sigma)$, and every element of $cal(H)_c$ contains exactly $d - 1$ elements of $Sigma$ (@p4-prop-cut (3)). Dually let $cal(G)_+$, $cal(G)_-$ be the sets of the facets on the two sides of $Phi$, $V_0$ the set of the vertices that lie in facets of both sides, and $V_+$, $V_-$ the sets of
the other vertices that lie in a facet of $cal(G)_+$ or of $cal(G)_-$, respectively. Every vertex is in one of these three sets, since it lies in at least $d$ facets and not in all $F_i$. We have $abs(V_0) = m(Phi)$, and an element of $V_0$ is the only common vertex of some $d - 1$ of the $F_i$. The pair $(Sigma, Phi)$ is _compatible_ if $Phi inter cal(H)_i = emptyset$ and $Sigma inter V_plus.minus = emptyset$ for one $i$ and one of the two signs.

#lemma[
  Let $(Sigma, Phi)$ be compatible, with $Phi inter cal(H)_2 = emptyset$ and $Sigma inter V_- = emptyset$. Then $Phi$ gives a dual section of the piece $Q_1$, and $Sigma$ gives a section of the polar $R_+$ of the piece of $P^*$ on the side $cal(G)_+$, with the same numbers $m$. Both orders of cutting lead to the same three types.
] <p4-lem-compatible>

#proof[
  _(a) No $v in V_2$ lies in $d - 1$ of the $F_i$._ Otherwise these $F_i$ have a vertex on side $2$, so they are in $cal(H)_c$, which has at most $d - 2$ elements. In particular $V_0 inter V_2 = emptyset$. Dually no element of $cal(G)_-$ contains $d - 1$ elements of $Sigma$, and $cal(G)_- inter cal(H)_c = emptyset$.

  _(b) $V_2 subset V_+$ and $cal(G)_- subset cal(H)_1$._ A facet that contains a vertex of $V_+$ and one of $V_-$ is in $Phi$. If two such vertices are adjacent, they have at least $d - 1$ common facets, and by (a) none of the two is in $V_2$. The graph of $P$ on $V_2$ is connected (@p4-prop-cut (2)), so $V_2 subset V_+$ or $V_2 subset V_-$. Suppose the latter. Each $p in Sigma$ has a neighbour in $V_2$, since it has degree at least $d$ in $Q_2$. So $p in.not V_+$, and $p in.not V_-$ by assumption. So $Sigma subset V_0$, against $abs(V_0) <= d - 2$. The second statement is dual. It follows that $V_- subset V_1$ and
  $cal(H)_2 subset cal(G)_+$.

  _(c) $Phi$ in $Q_1$._ The $F_i$ are not in $cal(H)_2$, so the sets $F_i inter Q_1$ are facets of $Q_1$. By (a) the common face $E$ of $d - 1$ of the $F_i$ has no vertex in $V_2$. So it is also the common face of these facets of $Q_1$, and $Phi$ is a dual section of $Q_1$. A ridge of the simplex on $Phi$ is a face of $P^*$ if and only if $dim E >= 1$, so $m$ is the same for $P$ and $Q_1$. The statement on $Sigma$ is dual.

  _(d) The sides in $Q_1$._ The facets of $Q_1$ are $T = conv Sigma$ and the $G inter Q_1$ with $G in cal(H)_1 union cal(H)_c$. Let $G in cal(G)_-$, and let $G'$ be a facet of $Q_1$ that is not in $cal(G)_- union Phi$. If $G'$ comes from a facet of $P$, then this facet is in $cal(G)_+$ and has no common ridge with $G$ in $P$, so none in $Q_1$ (a ridge of $Q_1$ in $conv Sigma$ lies in only one facet other than $T$). If $G' = T$ and $tau$ is a common ridge of $G$ and $T$, then $tau in.not M(Sigma)$, because $G in.not cal(H)_c$. So $tau$ is a ridge of $P$, and the other facet at $tau$ is in $cal(H)_2 subset cal(G)_+$, a contradiction. By @p4-prop-cut (2), applied to $Q_1^*$, there are exactly two sides. So they are
  $cal(G)_-$ and the set of all other facets not in $Phi$, to which $T$ belongs.

  _(e) The three types._ The piece of $Q_1^*$ on the side $cal(G)_-$ is the piece of $P^*$ on this side. The polar of the other one has the facets $(cal(G)_+ union Phi) without cal(H)_2$ and $T$, and the vertices $(V_1 union Sigma) without V_-$ and a new vertex $w$. The vertex $w$ lies exactly in the elements of $Phi$, $T$ contains exactly the elements of $Sigma$, and all other incidences are those of $P$. This description does not change if one passes to $P^*$ and exchanges $1$ with $+$, $2$ with $-$, and $T$ with $w$. So if one cuts first at $Phi$ and then at $Sigma$, one gets the same polytope, together with $Q_2$ and the polar of the piece on the side $cal(G)_-$.
]

#lemma[
  Let $Sigma$ and $Phi = {F_1, ..., F_d}$ be as above, and let $F_1 in cal(H)_1$ and $F_2 in cal(H)_2$. Then $m(Sigma) = m(Phi) = d - 2$, and with suitable names $Sigma = A union {x, y}$, $A = {a_3, ..., a_d}$, the following holds.
  + $F_1 inter F_2 = conv A$, $V_0 = A$, $cal(H)_c = {F_3, ..., F_d}$, $a_i in F_j$ if and only if $i != j$ ($3 <= i, j <= d$), and $a_j$ is the only common vertex of the $F_i$ with $i != j$.
  + $R = F_3 inter dots.c inter F_d$ is a $2$-face with the diagonal $x y$. It lies in no other facet. $F_1 inter R$ and $F_2 inter R$ are edges, and they lie in no facets other than $F_1, F_3, ..., F_d$ and $F_2, F_3, ..., F_d$, respectively.
  + $A union {x}$ and $A union {y}$ are ridges of $P$, and $x in V_+$, $y in V_-$ if the signs are chosen suitably.
] <p4-lem-incompatible>

#proof[
  The face $F_1 inter F_2$ has no vertex in $V_1 union V_2$. So it is the convex hull of a set $S subset Sigma$, and $S != Sigma$. For $j >= 3$ let $A_j$ be the vertex set of the common face of the $F_i$ with $i != j$. The $A_j$ are non-empty subsets of $S$, and they are pairwise disjoint, because no vertex lies in all $F_i$. So $d - 2 <= abs(S) <= d - 1$. Let $K = F_3 inter dots.c inter F_d$. The faces $K inter F_1$ and $K inter F_2$ are not empty, and $K$ contains no element of $S$, because $S subset F_1 inter F_2$.

  _$abs(S) = d - 2$._ Let $abs(S) = d - 1$ and $Sigma = S union {q}$. If a vertex of $K inter F_1$ is in $Sigma$, it is $q$, and then $Sigma subset F_1$, which is impossible. So $K inter F_1$ has a vertex in $V_1$, and in the same way $K inter F_2$ has one in $V_2$. So $K$ has vertices on both sides of $Sigma$. Since no edge has this property, $dim K >= 2$, and $K inter aff Sigma$ has dimension at least $1$ (@p4-lem-section (2)). By @p4-lem-section (1), (2) it is the convex hull of a subset of $Sigma inter K subset {q}$, a contradiction.

  So $A_j = {a_j}$ and $S = A$. This gives $a_i in F_j$ if and only if $i != j$, and with $Sigma = A union {x, y}$ also $F_1 inter F_2 = conv A$. The $d - 2$ common faces of the $F_i$ with $i != j$, $j >= 3$, are vertices, so $m(Phi) >= d - 2$. Hence $m(Phi) = d - 2$, $V_0 = A$, and the common faces $K inter F_1$ and $K inter F_2$ have dimension at least $1$. As $Phi without {F_2}$ and $Phi without {F_1}$ are vertex sets of ridges of $P^*$, they are edges and lie in no other facets.

  If $K inter F_1$ has no vertex in $V_1$, then its vertices are in $Sigma inter K subset {x, y}$. So they are $x$ and $y$, and $Sigma subset F_1$, a contradiction. The same holds for $F_2$. As above $dim K >= 2$ and $K inter aff Sigma = conv(Sigma inter K)$ has dimension $dim K - 1$. So $Sigma inter K = {x, y}$, $dim K = 2$, and $x y$ is a diagonal of $R = K$. A facet that contains $R$ contains both edges, so it is one of $F_3, ..., F_d$. These have vertices on both sides. So they are in $cal(H)_c$, and since $m(Sigma) <= d - 2$, they are all its elements. As $F_j inter Sigma = Sigma without {a_j}$, we have $M(Sigma) = {Sigma without {a_j} : 3 <= j <= d}$. So
  $A union {x}$ and $A union {y}$ are ridges of $P$.

  _The sides._ The face $conv A$ has dimension $d - 3$. So the facets that contain it form a cycle, in which neighbours share a ridge. None of them is in $cal(H)_c$. If two neighbours are of different kind, one in $cal(H)_1$ and one in $cal(H)_2$, then their common ridge has all its vertices in $Sigma$, so it is on $A union {x}$ or $A union {y}$. Since $F_1$ and $F_2$ are in the cycle and are of different kind, both changes occur, on the two different arcs from $F_1$ to $F_2$. As $F_1 inter F_2$ is not a ridge, both arcs have inner elements. In $P^*$ the cycle is a $2$-face that contains exactly the two vertices $F_1$, $F_2$ of $Phi$, and they are
  not adjacent. So $aff Phi$ cuts this polygon in a diagonal, and the inner elements of the two arcs are on different sides of $Phi$. At least one of the two facets at the ridge $A union {x}$ is an inner element of its arc, and the same holds for $A union {y}$. So $x$ lies in a facet of one side, say $cal(G)_+$, and $y$ in a facet of $cal(G)_-$. As $x, y in.not A = V_0$, we have $x in V_+$ and $y in V_-$.
]

If $Phi$ meets both $cal(H)_1$ and $cal(H)_2$, then by the lemma $Sigma$ meets both $V_+$ and $V_-$. By the lemma for $P^*$ the converse is also true. So every pair $(Sigma, Phi)$ is compatible or, up to the names, as in @p4-lem-incompatible.

#lemma[
  In the situation of @p4-lem-incompatible let $i in {1, 2}$. Let $Z_(i +)$ be the incidence structure with the vertices $(V_i inter V_+) union A union {x, w}$ and the facets $(cal(H)_i inter cal(G)_+) union {T, F_i, F_3, ..., F_d}$, where $T$ contains exactly $A union {x, w}$, $w$ lies exactly in $T, F_i, F_3, ..., F_d$, and the other incidences are those of $P$. Define $Z_(i -)$ in the same way with $V_-$, $cal(G)_-$ and $y$ in place of $V_+$, $cal(G)_+$ and $x$.
  + If $x, y in.not F_i$, then $Lambda = {conv Sigma, F_i, F_3, ..., F_d}$ is a dual section of $Q_i$ with $m = d - 2$, and the polars of the pieces of $Q_i^*$ at $Lambda$ are $Z_(i +)$ and $Z_(i -)$.
  + If $x in F_i$, then $Q_i$ is isomorphic to $Z_(i -)$. If $y in F_i$, then $Q_i$ is isomorphic to $Z_(i +)$.
] <p4-lem-diamond>

#proof[
  Let $i = 1$ and $T_1 = conv Sigma$. By @p4-lem-incompatible (1) $V_0 = A$ is disjoint from $V_1$. So the vertices of $Q_1$ are $Sigma$ and the elements of $V_1 inter V_+$ and $V_1 inter V_-$. Its facets are $T_1$, $F_1$, $F_3, ..., F_d$ and the elements of $cal(H)_1 inter cal(G)_+$ and $cal(H)_1 inter cal(G)_-$. Two facets of the last two kinds share no ridge of $P$, so no ridge of $Q_1$, if they are of different kind.

  (1) The common face of $T_1, F_3, ..., F_d$ is the edge of $Q_1$ on ${x, y}$, which does not meet $F_1$. So no vertex lies in all elements of $Lambda$. The common face of $F_1, F_3, ..., F_d$ is the edge $F_1 inter R$. Without $F_j$ the common face is ${a_j}$, because $T_1 inter F_1 = conv A$. So $Lambda$ is a dual section with $m = d - 2$. The vertex $x$ lies in at least $d$ facets of $Q_1$, and $T_1, F_3, ..., F_d$ are only $d - 1$ of them. So it lies in an element of $cal(H)_1$, which is in $cal(G)_+$, since $x in V_+$. In the same way $y$ lies in an element of $cal(H)_1 inter cal(G)_-$. So these two sets are not empty, and they
  are the two sides of $Lambda$. Consider the piece on the side of $cal(H)_1 inter cal(G)_+$. Its polar has as vertices a new one, which lies exactly in the elements of $Lambda$, and the vertices of $Q_1$ that lie in an element of $cal(H)_1 inter cal(G)_+$. A vertex in $V_1 inter V_+$ lies in an element of $cal(G)_+$. This facet has a vertex in $V_1$ and is not in $Phi supset cal(H)_c$, so it is in $cal(H)_1 inter cal(G)_+$. The $a_j$ are the common vertices of $d - 1$ elements of $Lambda$, so they lie in facets of both sides (@p4-prop-cut (3) for $Q_1^*$). The
  elements of $V_1 inter V_-$ and $y$ lie in no element of $cal(G)_+$. So the polar is $Z_(1 +)$. The other side is treated in the same way.

  (2) Let $x in F_1$. Then $x$ is an end of the edge $F_1 inter R$. Let $x'$ be the other end. It is not $y$, because $Sigma subset.not F_1$, so $x' in V_1$. In the $(d - 1)$-polytope $Q_1 \/ x$ the vertex $x'$ lies in exactly $d - 1$ facets, those of $F_1, F_3, ..., F_d$. So it is simple, and each of its neighbours lies in all but one of these facets. The facet $T_1 \/ x$ is a simplex with the vertices $a_3, ..., a_d, y$. As $a_j$ lies in all these facets except that of $F_j$, and $y$ in all except that of $F_1$, the neighbours of $x'$ are the vertices of $T_1 \/ x$. So all neighbours of the simple vertex $x'$ lie in one facet. Since $Q_1 \/ x$ lies in the simplicial cone at $x'$ and on one side of this facet, it is a simplex.
  Hence $x$ lies in exactly the facets $T_1, F_1, F_3, ..., F_d$ of $Q_1$. The other facets of $Q_1$ are the vertices of $Q_1^*$ outside the facet of $x$, and they form a connected graph: a linear function that is maximal on this facet decreases along paths from them to the face on which it is minimal. So one of the sets $cal(H)_1 inter cal(G)_+$ and $cal(H)_1 inter cal(G)_-$ is empty. The vertex $y$ is not in $F_1$, so as in (1) it lies in an element of $cal(H)_1 inter cal(G)_-$, and the first set is empty. As we saw in (1), a vertex in $V_1 inter V_+$ would lie in an element of it, so there is none. So $Q_1$ is $Z_(1 -)$, with $x$ in the role of $w$. The case $y in F_1$ is the same with the signs exchanged.
]

#proof(title: [Proof of @p4-thm-two-sided])[
  _Sufficiency._ If $j = -1$ or $k = -1$, see the remark after the theorem. Let $0 <= j, k <= d - 2$. By @p4-eq-lambda-cut $lambda$ is smaller for the pieces. We use induction on $lambda$. As in the proof of @p4-thm-unique it is enough to find for two possible first cuts further allowed cuts after which the types agree. For two sections of $P$, or two of $P^*$, this is done there: they do not cross, or Case 1 applies, $j = d - 2$ or $k = d - 2$, respectively, and the sections $W_(p q)$ have $m <= d - 2$, as we saw after the theorem. Let
  one of the cuts be at a section $Sigma$ of $P$ and the other one at a dual section $Phi$. If the pair is compatible, use @p4-lem-compatible.

  Otherwise we are in the situation of @p4-lem-incompatible, and $j = k = d - 2$. The points $x$ and $y$ are not both in $F_i$, since $Sigma subset.not F_i$. We call the index $i +$ void if $x in F_i$, and $i -$ void if $y in F_i$. By @p4-lem-diamond, after the cut at $Sigma$ further cuts with $m = d - 2$ lead to the $Z_(i plus.minus)$ whose index is not void. The conclusions of @p4-lem-incompatible do not change if one passes to $P^*$ and exchanges
  $ a_j <-> F_j , quad x <-> F_1 , quad y <-> F_2 , quad + <-> 1 , quad - <-> 2 . $
  For example, $F_1 inter F_2 = conv A$ corresponds to the fact that the facets that contain $x$ and $y$ are exactly $F_3, ..., F_d$, since they contain $R = cl(x, y)$.
  Here $V_1 inter V_+$ is exchanged with $cal(H)_1 inter cal(G)_+$, $V_2 inter V_-$ with $cal(H)_2 inter cal(G)_-$, $V_1 inter V_-$ with $cal(H)_2 inter cal(G)_+$, and $V_2 inter V_+$ with $cal(H)_1 inter cal(G)_-$; the condition $x in F_1$ is preserved, as is $y in F_2$, and $x in F_2$ is exchanged with $y in F_1$. With $w <-> T$ the structures $Z_(1 +)$ and $Z_(2 -)$ are mapped to their own polars, and $Z_(1 -)$ and $Z_(2 +)$ to the polars of each other. So @p4-lem-diamond for $P^*$ says that after the cut at $Phi$ further cuts with $m = d - 2$ lead to the same types.

  _Necessity._ If one of the numbers is $-1$ and the other is $d$, use @p4-prop-sharp. Otherwise let $j >= d - 1$ and $k >= 0$; the case $k >= d - 1$, $j >= 0$ is polar. Let $P$ be the prism over a $(d - 1)$-simplex with the vertices $a_i$, $b_i$ as in @p4-ex-prism. Its polar has a section with $m = 0$, and this gives two simplices. On the other hand, the section $N(a_1)$ has $m = d - 1$. It cuts off a simplex, and the other piece is not a simplex: it has $2 d - 1$ vertices, and it can be cut further along $N(b_2)$, with $m <= d - 1$. So a process that starts with $N(a_1)$ and ends, ends with at least three polytopes. For example, the cuts in @p4-ex-prism give $d$ simplices.
]

#example[
  Let $P = A * R$ be the $(d - 2)$-fold pyramid over a hexagon $R$ with the vertices $1, ..., 6$ in this order. Its facets are $F_j = (A without {a_j}) * R$ and the $A * e$ for the edges $e$ of $R$. The pair of $Sigma = A union {1, 4}$ and $Phi = {A * 23, A * 56, F_3, ..., F_d}$ is not compatible. The cut at $Sigma$ gives the pyramids over the quadrilaterals $1234$ and $4561$. The cut at $Phi$ gives two pyramids over quadrilaterals, too, one with the vertices $6, 1, 2$ and one with $3, 4, 5$, each with a new vertex $w$ that lies in both facets $A * 23$ and $A * 56$. After one more cut of each piece both ways end with four simplices.
] <p4-ex-two-sided>
