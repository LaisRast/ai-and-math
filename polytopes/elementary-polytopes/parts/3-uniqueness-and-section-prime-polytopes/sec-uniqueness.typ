#import "notation.typ": *
#import "fig-edge.typ": fig-edge

= Uniqueness of decompositions <p3-sec-uniqueness>

How far do the pieces of a decomposition depend on the choice of the cuts? We answer this for the cuts along sections with a bounded number $m$ of triangles
that are not $2$-faces. If only $P$ is cut, the types of the final pieces are unique for the bound $m <= 3$ and not for $m <= 4$ (@p3-sec-unique-one). If $P$ and $P^*$ are cut, they are unique for the bound $m <= 2$ on
both sides, and for no larger bound (@p3-sec-unique-two, @p3-sec-sharp). The results of @p3-sec-canonical to @p3-sec-sharp hold for _all_ $4$-polytopes; elementarity is assumed only where it is said, and the decomposition theorem is not used. Part IV generalizes the two uniqueness theorems of this section to $d$-polytopes for all $d >= 3$, with the bounds $d - 1$ and $d - 2$ in the place of $3$ and $2$ (@p4-thm-unique, @p4-thm-two-sided); the proofs here are independent of it and say in more detail which pieces occur in dimension $4$. For
elementary polytopes we describe at the end the realization space for a whole family of sections (@p3-sec-real-family).

We use the terms and the lemmas of @p2-sec-crossing-sections. In particular $M(Sigma)$ is the set of the triangles of $Sigma$ that are not $2$-faces, and $m(Sigma)$ is its size; a triangle of $Sigma$ is a $2$-face if and only if it lies in two facets. We call a set of vertices _cofacial_ if it
lies in a facet.

== The canonical part of a decomposition <p3-sec-canonical>

#theorem(name: [the canonical part; for sections with $m = 0$ this is known, see below])[
  Let $P$ be a $4$-polytope and $FF_0$ the set of the sections that no other section crosses.
  + $FF_0$ contains all sections with $m <= 1$. The pieces of $P$ at $FF_0$ and their tree depend only on $P$.
  + Every maximal set of pairwise non-crossing sections contains $FF_0$. These maximal sets are exactly the families of cuts that decompose $P$, without use of the polar, into pieces without sections.
  + This decomposition is unique, as a set of cuts, if and only if no two sections cross. This is the case if all $2$-faces of $P$ are triangles.
] <p3-thm-canonical>

#proof[
  (1) is @p2-lem-crossing-sections (3) and @p2-lem-tree. (2) A section of $FF_0$ can be added to every set of pairwise non-crossing sections. The second statement is @p2-lem-tree (4). (3) If no two sections cross, the set of all sections is the only maximal set. If two sections cross, each of them lies in a maximal set, and these are different. If $Sigma$ and
  $Sigma'$ cross, there is a $2$-face with a diagonal (@p2-lem-crossing-sections (1)).
]

So the decomposition along the sections with $m = 0$ does not depend on the order, for every $4$-polytope; the final pieces have no section with $m = 0$, because $m$ drops only by common triangles in $M$, and every cut that is made has $M = emptyset$ in the current polytope. If
one cuts along all sections with $m <= 1$, a piece can have new sections with $m <= 1$, which come from sections with $m = 2$; the question what is left when nothing more can be cut is treated in @p3-sec-unique-one. For $2$-simplicial elementary polytopes
the decomposition of @p2-cor-decomposition is unique even as a set of cuts, since the set of all sections is the only maximal family.

_What is known._ The case $m = 0$ is known for all $d$-polytopes, $d >= 3$: Nevo, Pineda-Villavicencio, Ugon and Yost cut a $d$-polytope along its missing facets, which for $d = 4$ are the sections with $m = 0$, and state that this prime decomposition is a tree and unique
[NPUY20, §3, Lemma 3.2 and the text after it], with another proof: two missing facets have no common point in the interior of $P$. For simplicial polytopes the uniqueness is stated in [NN11, after Thm 1.3]. For $m > 0$ a few web searches found nothing.
For a simplicial $3$-polytope $K$ the triangular sections are the separating triangles, and for $pyr(K)$ the decomposition of @p3-thm-canonical is that of a planar triangulation into its $4$-connected parts. The tree of the parts is known as the $4$-block tree; it is attributed to Kant [Kan97]. We have not seen this article and know the attribution from other papers.

== Cuts of $P$ with $m <= 3$ <p3-sec-unique-one>

A _$3$-process_ from $P$ works on a finite multiset of polytopes, at the beginning ${P}$. In a step one member is replaced by its two pieces at a section with $m <= 3$, where $m$ is taken in the current member. The process ends when no member has such a
section. It ends, because the pieces have fewer vertices.

#theorem(name: [uniqueness for $m <= 3$])[
  Let $P$ be a $4$-polytope. All $3$-processes from $P$ end with the same multiset of combinatorial types. We denote it by $End(P)$.
] <p3-thm-unique-three>

The proof follows Newman's argument for rewriting systems [New42]: it is enough to compare two first cuts. Cuts in different members of a multiset do not influence each other. Two sections that do not cross can be cut in both orders. For two crossing sections we need a complete list
of the cases. Let $Sigma_1 = {x, y, a, b}$ and $Sigma_2 = {u, v, c, d}$ be crossing sections with $m <= 3$, and $R$, $G$, $G'$ as in @p2-lem-crossing-sections, so that $x y$ and $u v$ are crossing diagonals of $R = G inter G'$, $a, c in G without G'$ and
$b, d in G' without G$. Since $x y a, x y b in M(Sigma_1)$ and $m(Sigma_1) <= 3$, one of $x a b$, $y a b$ is a $2$-face.
$ #stmt[We name $x$, $y$ so that $x a b$ is a $2$-face, and $u$, $v$ so that $u c d$ is a $2$-face.] $ <p3-eq-naming>
The cyclic order of the four points in $R$ is $y$, $v$, $x$, $u$.

#lemma(name: [the cases])[
  Either $a = c$ and $b = d$, or $y v$ is an edge of $P$ that lies in exactly three facets $G$, $G'$, $G''$, with the $2$-faces $R = G inter G' in.rev x, u$; $R' = G inter G'' in.rev a, c$; $R'' = G' inter G'' in.rev b, d$. In the second case at least
  one of $a != c$, $b != d$ holds.
] <p3-lem-cases>

#proof[
  Let $a != c$. Then $a in.not Sigma_2$, since $a in.not R$ and $a in.not G'$. So $a$ is strictly on one side of $Sigma_2$, and $x$, $y$ are on different sides. As $a x$ is an edge by @p3-eq-naming, $Sigma_2$ separates $a$ and $y$. By @p2-lem-crossing-sections (1), $a y$ is a diagonal of a
  $2$-face $R'$, and it is crossed by a diagonal with both ends in $Sigma_2$. The facet $G$ contains $a$ and $y$, so $R' subset G$, and the ends of the second diagonal are in $Sigma_2 inter G = {u, v, c}$. It is not $u v$, since the smallest face that contains $u$ and $v$ is $R$ and
  $a in.not R$, and not $u c$, which is an edge. So it is $v c$, and $a, y, c, v in R'$. The $2$-faces $R != R'$ of $G$ share $y$ and $v$, so $y v$ is an edge and $R inter R' = y v$.

  The triple ${y, a, b}$ of $Sigma_1$ lies in a facet $G''$. It contains $R'$, the smallest face with $a$ and $y$, and $G'' != G$, since $b in.not G$. So $R' = G inter G''$. Also $G'' != G'$, since $a in.not G'$, and $G' inter G''$ contains the points $y$, $v$, $b$, which are not on a line; so
  it is a $2$-face $R''$. Hence $G$, $G'$, $G''$ are pairwise adjacent along the $2$-faces $R$, $R'$, $R''$ through $y v$. The facets at an edge form one cycle, so there are only these three.

  If $b != d$, the same argument with $G$ and $G'$ exchanged shows that $b y$ is a diagonal of a $2$-face in $G'$, crossed by $d v$. This $2$-face contains $y$ and $v$ and is not $R$, so it is $R''$, and $d in R''$. If $b = d$, then $d in R''$ anyway. If $a = c$ and $b != d$, exchange $G$ and $G'$.
]

#lemma(name: [the case $a = c$, $b = d$])[
  For $p in {x, y}$ and $q in {u, v}$ put $W_(p q) = {a, b, p, q}$. Each $W_(p q)$ is a section or lies in a facet. Among the sections in the list $Sigma_1$, $Sigma_2$, $W_(x u)$, $W_(x v)$, $W_(y u)$, $W_(y v)$ only $Sigma_1$ and $Sigma_2$ cross. After a cut along $Sigma_1$, all $W_(p q)$ that are sections have
  $m <= 3$ in the current polytope and can be cut. The pieces are the two simplices $conv(Sigma_1 union {u})$, $conv(Sigma_1 union {v})$ and, for every section $W_(p q)$, the piece of $P$ at $W_(p q)$ on the side that does not contain the rest of ${x, y, u, v}$. The same holds for $Sigma_2$, with the simplices $conv(Sigma_2 union {x})$ and
  $conv(Sigma_2 union {y})$.
] <p3-lem-case-equal>

#proof[
  The triples $a b p$, $a b q$ are triples of $Sigma_1$, $Sigma_2$, and $a p q subset G$, $b p q subset G'$. So every triple is cofacial, which gives the first statement. Let $W_(p q)$ be a section. The face of $conv W_(p q)$ on $W_(p q) inter R = {p, q}$ is $R inter aff W_(p q)$; so $aff W_(p q)$ meets the plane of $R$ in the line $p q$, which contains a side of the
  convex quadrilateral on $x$, $u$, $y$, $v$. The two other vertices of the quadrilateral are strictly on one side of this line, so of $W_(p q)$, and $a$, $b$ lie in all sets of the list. So $W_(p q)$ separates no two vertices of the other sets.

  _The number $m$._ The triangles $x a b$ and $u a b$ are $2$-faces. So $W_(x u)$ has $m <= 2$, and $W_(x v)$, $W_(y u)$ have $m <= 3$. If $m(W_(y v)) = 4$, then $y a b in M(Sigma_1) inter M(W_(y v))$, and after the cut along $Sigma_1$ the number has dropped to $3$ (@p2-lem-sections-of-pieces (2)); after a cut along $Sigma_2$ use $v a b$ in the same way. Further cuts do not raise $m$.

  _The pieces._ Let $S = conv(Sigma_1 union {u})$; we have $u in.not aff Sigma_1$. The facets of $S$ are $conv Sigma_1$, $conv W_(x u)$, $conv W_(y u)$, $conv{x, y, u, a} subset G$ and $conv{x, y, u, b} subset G'$. So each of them lies in $partial P$ or is one of the cuts. The other cuts $W_(x v)$, $W_(y v)$ lie on the other side of $Sigma_1$, as they contain $v$. So $S$ is
  one of the pieces of @p2-lem-tree, and in the same way $conv(Sigma_1 union {v})$ is one. By @p2-lem-tree the number of the remaining pieces is the number of the sections $W_(p q)$. Each $W_(p q)$ is a seam of one of the two simplices. All other cuts have their vertices in ${a, b, x, y, u, v}$, so they lie weakly on the side of this simplex; so on the other side of $W_(p q)$ there is no further cut, and the piece there
  is a piece of $P$ at $W_(p q)$.
]

#lemma(name: [the case of the edge $y v$])[
  Let $y v$ be an edge as in @p3-lem-cases, and $W_v = {v, x, a, b}$, $W_y = {y, u, c, d}$.
  + Each of $W_v$, $W_y$ is a section of $P$ with $m <= 3$ or the vertex set of a tetrahedral facet of $P$. The sections among $Sigma_1$, $W_v$, $W_y$ are pairwise non-crossing, and so are those among $Sigma_2$, $W_v$, $W_y$.
  + The cuts along $Sigma_1$ and those of $W_v$, $W_y$ that are sections give the following pieces: the simplex $S_1 = conv(Sigma_1 union {v})$; the piece $Q_v$ of $P$ at $W_v$ on the side without $y$; the piece $Q_y$ of $P$ at $W_y$ on the side without $v$; and one more polytope $B_1$. Here $Q_v$ or $Q_y$ is missing if $W_v$, respectively $W_y$, is a facet. The cuts along $Sigma_2$, $W_v$, $W_y$ give the simplex
    $S_2 = conv(Sigma_2 union {y})$, the same $Q_v$, $Q_y$, and one more polytope $B_2$.
  + $B_1$ and $B_2$ are combinatorially equivalent.
] <p3-lem-case-edge>

@p3-fig-edge shows the situation and, in (b), an example in which $W_v$ and $W_y$ are facets.

#fig-edge() <p3-fig-edge>
#v(0.6em)

#proof[
  The situation is symmetric under the exchange of $(Sigma_1, x, y, a, b, W_v)$ with $(Sigma_2, u, v, c, d, W_y)$.

  (1) For the triples of $W_v$ we have $v x a subset G$, $v x b subset G'$, $v a b subset G''$, since $v, a in R' subset G''$ and $b in R''$; and $x a b$ is a $2$-face. So $W_v$ is a section with $m <= 3$, or it lies in a facet $F$. In the second case $F$ is not $G$ ($b in.not G$), not $G'$ ($a in.not G'$) and not $G''$ (otherwise $x in G inter G' inter G'' = y v$).
  The sets $F inter G in.rev v, x, a$; $F inter G' in.rev v, x, b$; $F inter G'' in.rev v, a, b$ are $2$-faces of $F$. They are different, since $a in.not G'$, $b in.not G$, $x in.not G''$, and they meet pairwise in the edges $v x$, $v a$, $v b$. So $v$ has degree $3$ in $F$, with the neighbours $x$, $a$, $b$. These are pairwise adjacent, because $x a b$ is a $2$-face. So the three $2$-faces are triangles, with $x a b$ they
  close up, and $F$ is the tetrahedron on $W_v$.

  _Non-crossing._ $Sigma_1$ and $W_v$ have three common vertices, so they do not cross. Let $W_y$ be a section. The vertices $x$ and $v$ are not in $W_y$: $x$ and $v$ are vertices of $R$ other than $y$, $u$, and $c, d in.not R$. If $W_y$ separated $v$ and $x$, then $R$ would be cut along a diagonal with both ends in $W_y inter R = {y, u}$ (@p2-sec-crossing-sections), but $v$ and $x$ are on the same side of the line
  $y u$ in $R$. So $v$ and $x$ are strictly on the same side of $W_y$, and $a$, $b$, which are adjacent to $x$, are weakly on this side. As $y in W_y$, the section $W_y$ crosses neither $Sigma_1$ nor $W_v$. By symmetry $W_v$, if it is a section, does not cross $Sigma_2$.

  (2) We have $v in.not aff Sigma_1$. The facets of $S_1$ are $conv Sigma_1$, $conv W_v$, $conv{y, v, x, a} subset G$, $conv{y, v, x, b} subset G'$ and $conv{y, v, a, b} subset G''$. So each of them is in $partial P$ or is $conv Sigma_1$ or $conv W_v$, and $S_1$ is a piece of $P$ at $Sigma_1$ and $W_v$. As a simplex it has no section; so it remains a piece after the cut along $W_y$. The sections
  $Sigma_1$ and $W_y$ contain $y$ and do not cross $W_v$, so they lie weakly on the side of $y$, and $Q_v$ is a piece. The sections $Sigma_1$ and $W_v$ lie weakly on the side of $v$ of $W_y$, by the proof of (1); so $Q_y$ is a piece. By @p2-lem-tree there is exactly one more piece $B_1$. The statement for $Sigma_2$ follows by symmetry.

  (3) Let $U_v$ be the set of the vertices strictly on the side of $W_v$ without $y$, empty if $W_v$ is a facet, let $U_y$ be the set of the vertices strictly on the side of $W_y$ without $v$, and $V' = vert P without ({y, v} union U_v union U_y)$. The side of $Sigma_1$ that contains $v$ is cut by $W_v$ into $S_1$ and $Q_v$; so its vertices outside $Sigma_1$ are $v$ and those in $U_v$. The other side is cut by $W_y$ into $B_1$ and
  $Q_y$. So $vert B_1 = V' union {y}$. By symmetry $vert B_2 = V' union {v}$. We show that $y |-> v$, together with the identity on $V'$, is an isomorphism.

  _Claim. Let $F$ be a facet of $P$ with $y in F$ and $F != conv W_y$, such that $F inter B_1$ is $3$-dimensional. Then $F in {G, G', G''}$._ Let $Q$ be the piece of $P$ at $W_y$ on the side of $v$, or $Q = P$ if $W_y$ is a facet. Then $B_1 subset Q$, and $F inter Q$ is a facet of $Q$. Consider the vertex figure of $Q$ at $y$. Let $v'$, $u'$, $c'$, $d'$ be the points of the edges $y v$, $y u$, $y c$, $y d$; these are edges of $Q$, the
  last three because $conv W_y$ is a tetrahedral facet of $Q$. The edge $y v$ lies exactly in the facets $G inter Q$, $G' inter Q$, $G'' inter Q$ of $Q$. So $v'$ has degree $3$, with the faces $g$, $g'$, $g''$ that belong to them. The face $w$ of $conv W_y$ is the triangle $u' c' d'$. The triangle $y u c$ is a $2$-face of $Q$ and lies in $conv W_y$ and in $G$; so $w$ and $g$ share the edge $u' c'$. In the same way $w$ and $g'$ share
  $u' d'$, and $w$ and $g''$ share $c' d'$. The edge $g inter g'$ contains $v'$ and $u'$, since $u in R$; so it is $v' u'$. Similarly $g inter g'' = v' c'$ and $g' inter g'' = v' d'$. So $g$ has the three pairwise adjacent vertices $v'$, $u'$, $c'$ and is a triangle; likewise $g'$ and $g''$. The four triangles $w$, $g$, $g'$, $g''$ close up, and the vertex figure is a tetrahedron. So the only facets of $Q$ through $y$ are $conv W_y$ and those that
  belong to $G$, $G'$, $G''$. This proves the claim. By symmetry it holds with $(v, W_v, B_2)$ in place of $(y, W_y, B_1)$.

  So the facets of $B_1$ are the following, given by their vertex sets: ${y, x, a, b} = Sigma_1$; ${y, u, c, d} = W_y$; $F inter (V' union {y})$ for $F in {G, G', G''}$; and the $3$-dimensional sets $F inter V'$ for the facets $F$ of $P$ with $y in.not F$. (The set $conv W_v$ is not a facet of $B_1$, since $v in.not vert B_1$.) In the last kind we may add the condition $v in.not F$. Indeed, let $v in F$ and $y in.not F$. If
  $F = conv W_v$, then $F inter V' = {x, a, b}$. Otherwise $F inter B_2$ is not $3$-dimensional by the claim for $v$, and $F inter V' subset F inter B_2$. By symmetry the facets of $B_2$ are: ${v, x, a, b} = W_v$; ${v, u, c, d} = Sigma_2$; $F inter (V' union {v})$ for $F in {G, G', G''}$; and the $3$-dimensional sets $F inter V'$ with $y, v in.not F$.
  So $y |-> v$ maps the facets of $B_1$ to those of $B_2$, provided that the three sets for $G$, $G'$, $G''$ are $3$-dimensional on both sides. For $G$ and $B_1$: $y$, $x$, $u$ are three vertices of the polygon $R$, and $a in G without R$. For $G'$ take $y$, $x$, $u$ and $b$. For $G''$: if $a != c$, then $y, a, c in R'$ and $b in R'' without R'$; if $b != d$, then $y, b, d in R''$ and $a in R' without R''$. For $B_2$ the same holds with $v$ in
  place of $y$. A polytope is determined by its vertex–facet incidences.
]

#proof(title: [Proof of @p3-thm-unique-three])[
  Induction on $f_0(P)$. For the polytopes $Q$ with fewer vertices let $End(Q)$ be the well-defined result. Let $Sigma_1$, $Sigma_2$ be the first cuts of two $3$-processes, with the pieces $Q_1$, $Q'_1$ and $Q_2$, $Q'_2$. We have to show that $End(Q_1) + End(Q'_1) = End(Q_2) + End(Q'_2)$ for the sums of multisets.

  If $Sigma_1$ and $Sigma_2$ do not cross, $Sigma_2$ is a section of one of the pieces at $Sigma_1$, with $m$ not larger (@p2-lem-sections-of-pieces), and conversely. So both sides are the sum of $End$ over the three pieces of $P$ at ${Sigma_1, Sigma_2}$. If they cross, then by @p3-lem-cases, @p3-lem-case-equal and @p3-lem-case-edge one can go on with cuts with $m <= 3$, after $Sigma_1$ and after $Sigma_2$, such that the two multisets of
  pieces agree up to isomorphism: in the case of @p3-lem-case-equal both consist of two simplices and the pieces behind the sections $W_(p q)$; in the case of @p3-lem-case-edge both consist of a simplex, $Q_v$, $Q_y$ (if they exist) and $B_1 tilde.equiv B_2$. By the induction hypothesis the order of the cuts in the pieces does not matter.
]

The final pieces are unique as types, not as subsets of $P$: $B_1$ and $B_2$ are different subsets. One would expect that crossing cuts $Sigma_1$, $Sigma_2$ can be refined to the same cuts; this is impossible in general, because $B_1$ need not have any section. For the type 8-50, elementary with $(f_0, f_3) = (8, 9)$, there are two crossing sections for which it is the pyramid over the octahedron (@p3-fig-edge (b)).
The number of final pieces is not determined by $f_0$ and $f_3$: the elementary types 7-11 and 7-12, both with $(f_0, f_3) = (7, 9)$, have three and one. (Both numbers are computed by `examples.cpp`.)

== Sections with $m <= 2$ <p3-sec-unique-small>

If the bound is $2$, one can say more: the ambiguity is that of the triangulations of polygons.

#proposition(name: [sections with $m <= 2$])[
  Let $FF_(<= 2)$ be the set of the sections of $P$ with $m <= 2$.
  + Two members $Sigma_1$, $Sigma_2$ of $FF_(<= 2)$ cross if and only if $Sigma_1 = {x, y, a, b}$ and $Sigma_2 = {u, v, a, b}$, where $x y$ and $u v$ are crossing diagonals of a $2$-face $R$. Then $a b$ is an edge and $x a b$, $y a b$, $u a b$, $v a b$ are $2$-faces.
  + For a $2$-face $R = G inter G'$ and an edge $a b$ with $a in G without G'$, $b in G' without G$ let $V(R, a b)$ be the set of the vertices $x$ of $R$ for which $x a b$ is a $2$-face. If $x, y in V(R, a b)$ are not adjacent, then ${x, y, a, b}$ is a section with $m = 2$.
  + The members of $FF_(<= 2)$ that are crossed by no member of $FF_(<= 2)$ cut $P$ into pieces that depend only on $P$. For every pair $(R, a b)$ with $k = abs(V(R, a b)) >= 4$ one of these pieces is $conv(V(R, a b) union {a, b})$, a $2$-fold pyramid over a $k$-gon. The members of $FF_(<= 2)$ that cross another member lie in these pieces, and there they are the sets ${x, y, a, b}$ for the diagonals $x y$ of the $k$-gon $V(R, a b)$.
  So the decompositions of $P$ along maximal non-crossing subsets of $FF_(<= 2)$ correspond to the choices of a triangulation for each of these $k$-gons, and each choice cuts the piece into $k - 2$ simplices.
] <p3-prop-two-canonical>

#proof[
  (1) Let them cross, with the notation of @p2-lem-crossing-sections. As $m(Sigma_1) <= 2$, we have $M(Sigma_1) = {x y a, x y b}$, so $x a b$ and $y a b$ are $2$-faces. Suppose $a != c$. Then $a in.not Sigma_2$, since $a in.not G' in.rev u, v, d$. So $a$ is strictly on one side of $Sigma_2$. But $a$ is adjacent to $x$ and to $y$, which are strictly on different sides, and no edge is cut. So $a = c$, and in the same way $b = d$. Conversely let $Sigma_1$, $Sigma_2$ be of this form. If $a in R$, then $aff Sigma_1$ contains the plane of $R$, since $x$, $y$, $a$ are not on a line; so $R subset conv Sigma_1$, and $R$ is the triangle $x y a$, although it has the vertices $u$, $v$. So $a, b in.not R$, the hyperplane $aff Sigma_1$ meets the plane of $R$ in the line $x y$, and $Sigma_1$ separates $u$ and $v$.

  (2) $x y a subset G$ and $x y b subset G'$, and $x a b$, $y a b$ are $2$-faces. The facets that contain $x$ and $y$ are $G$ and $G'$ only, and none of them contains both $a$ and $b$. So this is a section, and $x y a$, $x y b$ are not $2$-faces.

  (3) The first statement is @p2-lem-tree. Let $X = V(R, a b)$, $abs(X) = k >= 4$, and $B = conv(X union {a, b})$. Let $x$, $x'$ be consecutive in the convex polygon $X$. If they are not adjacent in $R$, then ${x, x', a, b} in FF_(<= 2)$ by (2). A member of $FF_(<= 2)$ that crosses it is ${u, v, a, b}$ with $u, v in X$ and $u v$ crossing $x x'$, since $x$, $x'$ is the only pair in it that is not adjacent; this is impossible for consecutive points. If
  $x$, $x'$ are adjacent, all triples of ${x, x', a, b}$ are cofacial. So this set lies in a facet, or it is a section with $m <= 2$, because of $x a b$, $x' a b$; as its vertices are pairwise adjacent, no section crosses it. So every facet of $B$, that is, $conv(X union {a}) subset G$, $conv(X union {b}) subset G'$ and the $k$ tetrahedra on ${x, x', a, b}$, lies in $partial P$ or is $conv Sigma$ for an uncrossed $Sigma in FF_(<= 2)$. So $B$ is the intersection of
  $P$ with half-spaces of uncrossed members $Sigma_i$ of $FF_(<= 2)$.

  Suppose that $conv Sigma$, for an uncrossed $Sigma in FF_(<= 2)$, meets the interior of $B$. It does not cross the $Sigma_i$, so it lies weakly on one side of each of them, and this is the side of $B$. So $Sigma subset X union {a, b}$. As $X union {a} subset G$ and $X union {b} subset G'$, we have $Sigma = {x, y, a, b}$ with $x, y in X$. If $x$, $y$ are consecutive in $X$, $conv Sigma$ is a facet of $B$ and does not meet the interior. If not, there are $u, v in X$ such that $u v$ crosses
  $x y$, and ${u, v, a, b} in FF_(<= 2)$ crosses $Sigma$. Both are contradictions. So $B$ is one of the pieces. By (1) and (2) the crossed members of $FF_(<= 2)$ are as stated.
]

@p2-fig-crossing-sections (b) shows a piece of this kind with $k = 6$.

== Cuts of $P$ and of $P^*$ with $m <= 2$ <p3-sec-unique-two>

A section of $P^*$ is a set $Sigma^* = {F_1, ..., F_4}$ of four facets of $P$ of which every three have a common vertex and the four have none. The two sides of $Sigma^*$ are two sets of facets of $P$, which we call $cal(G)_A$ and $cal(G)_B$. Let $V_A$, $V_B$ and $V_c$ be the sets of the vertices of $P$ whose facets are all in $cal(G)_A union Sigma^*$, all in $cal(G)_B union Sigma^*$,
or neither. By @p2-prop-cut (3) for $P^*$, every vertex in $V_c$ is the only common vertex of three of the $F_i$, and $abs(V_c) = m(Sigma^*)$. The _polar cut_ along $Sigma^*$ replaces $P$ by the polars $Q_A$, $Q_B$ of the two pieces of $P^*$. In terms of incidences, $Q_A$ has the facets $cal(G)_A union Sigma^*$, the vertices $V_A union V_c$ and one new vertex $w$, which lies exactly in $F_1, ..., F_4$; all other
incidences are those of $P$. The same holds for $Q_B$.

A _$(2, 2)$-process_ from $P$ works on multisets of polytopes as above. In a step a member is replaced by its two pieces at a section with $m <= 2$, or by the two polytopes of the polar cut at a section of its polar with $m <= 2$, until this is impossible. It ends, since by @p2-eq-level the pieces have smaller level.

#theorem(name: [uniqueness for $m <= 2$ in $P$ and in $P^*$])[
  Let $P$ be a $4$-polytope. All $(2, 2)$-processes from $P$ end with the same multiset of combinatorial types.
] <p3-thm-unique-two>

As in @p3-thm-unique-three it is enough, by induction on the level, to compare two first cuts. For two sections of $P$ that do not cross nothing changes. If they cross, we are in the situation of @p3-prop-two-canonical (1) and @p3-lem-case-equal, and now all $W_(p q)$ have $m <= 2$, because $x a b$, $y a b$, $u a b$, $v a b$ are $2$-faces. For two sections of $P^*$ we apply this to $P^*$. There remains the case of one
section $Sigma$ of $P$ and one section $Sigma^*$ of $P^*$, both with $m <= 2$.

Let $V_1$, $V_2$ be the sets of the vertices strictly on side $1$ and side $2$ of $Sigma$, $cal(G)_1$, $cal(G)_2$ the sets of the facets with vertices strictly on side $1$ only, respectively on side $2$ only, and $cal(G)_c$ the set of the $m(Sigma)$ cut facets. Every facet is of one of the three kinds.

#lemma(name: [compatible pairs commute])[
  Suppose that $Sigma^* inter cal(G)_2 = emptyset$ and $Sigma inter V_B = emptyset$. Then $Sigma^*$ is a section of the polar of the piece $Q_1$, and $Sigma$ is a section of $Q_A$, both with $m$ not larger than before; and the two orders of cutting give the same three polytopes.
] <p3-lem-compatible>

#proof[
  The hypothesis is invariant under polarity, that is, under the exchange of $(P, Sigma, 1, 2, V, cal(G), T)$ with $(P^*, Sigma^*, A, B, cal(G), V, w)$, which takes $V_2$ to $cal(G)_B$ and $V_B$ to $cal(G)_2$. By "the dual statement" we mean the statement after this exchange. We first show:
  $ #stmt[No vertex in $V_2$ lies in three of the $F_i$; in particular $V_c inter V_2 = emptyset$.] $ <p3-eq-no-three>
  Otherwise three of the $F_i$ have a vertex strictly on side $2$. They are not in $cal(G)_2$, so they are in $cal(G)_c$, but $abs(cal(G)_c) = m(Sigma) <= 2$. The dual statement is: no facet in $cal(G)_B$ contains three of the vertices of $Sigma$, and $cal(G)_B inter cal(G)_c = emptyset$.

  _$V_2 subset V_A$._ If $v in V_A$ and $v' in V_B$ are adjacent, their common facets, at least three, are in $Sigma^*$. So both lie in three of the $F_i$. By @p3-eq-no-three this does not happen if $v$ or $v'$ is in $V_2$. The graph of $P$ on $V_2$ is connected and $V_2 subset V_A union V_B$; so $V_2 subset V_A$ or $V_2 subset V_B$. Suppose that $V_2 subset V_B$. Every $p in Sigma$ has a neighbour in $V_2$, since its degree in $Q_2$ is at
  least $4$. By hypothesis $p in.not V_B$, and $p in V_A$ is excluded by what we have just said. So $Sigma subset V_c$ and $m(Sigma^*) >= 4$, a contradiction. The dual statement is $cal(G)_B subset cal(G)_1$. So $V_B subset V_1$ and $cal(G)_2 subset cal(G)_A$.

  _$Sigma^*$ in $Q_1$._ The $F_i$ have vertices strictly on side $1$, so the $F_i inter Q_1$ are facets of $Q_1$. Let $e$ be the intersection of three of the $F_i$. It is a vertex or an edge of $P$, and it has no vertex in $V_2$ by @p3-eq-no-three, so it is contained in $Q_1$. The four have no common vertex. So $Sigma^*$ is a section of $Q_1^*$. If the triple is a $2$-face of $P^*$, then $e$ is an edge, the triple has two common vertices in $Q_1$, and so it is
  a $2$-face of $Q_1^*$. So $m$ does not grow. The dual statement is that $Sigma$ is a section of $Q_A$ with $m$ not larger.

  _The pieces._ The facets of $Q_1$ are $T = conv Sigma$ and the parts in $Q_1$ of the facets in $cal(G)_1 union cal(G)_c$. In the graph of $Q_1^*$ without $Sigma^*$, no $G in cal(G)_B$ is adjacent to a facet $H$ of the rest. For $H in cal(G)_A$ a common $2$-face in $Q_1$ contains three common vertices of $G$ and $H$ that are not on a line; so $G inter H$ is a $2$-face of $P$, but $G$ and $H$ are on different sides of $Sigma^*$. For $H = T$ the common triangle of $G$ and $T$ is
  a $2$-face of $P$, since $G$ is not cut, and the other facet of $P$ at it is in $cal(G)_2 subset cal(G)_A$; again two facets on different sides would be adjacent. Neither $cal(G)_B$ nor the rest, which contains $T$, is empty. So these are the two sides of $Sigma^*$ in $Q_1^*$. The polytope of the polar cut of $Q_1$ on the side of $cal(G)_B$ has the facets $cal(G)_B union Sigma^*$, the vertices of $Q_1$ on a facet in $cal(G)_B$, which are those in $V_B union V_c subset V_1 union Sigma$, and
  $w$. This is $Q_B$. The other one has the facets $(cal(G)_A without cal(G)_2) union Sigma^* union {T}$ and the vertices $(V_1 union Sigma) without V_B$ and $w$; all incidences are those of $P$, except that $w$ lies exactly in the members of $Sigma^*$ and $T$ contains exactly $Sigma$. Here we use that every $p in Sigma$ is on $T$, and that a vertex in $V_c inter V_1$ has a facet in $cal(G)_A$, which is not in $cal(G)_2$; so these are vertices of this polytope. The description is
  symmetric under polarity. So if we first cut along $Sigma^*$ and then along $Sigma$, we get the same polytope, together with $Q_B$ and $Q_2$.
]

#lemma(name: [incompatible pairs])[
  Suppose that $F_1 in cal(G)_1$ and $F_2 in cal(G)_2$. Then $m(Sigma) = m(Sigma^*) = 2$, and with a suitable naming $Sigma = {a, b, x, y}$:
  + $F_1 inter F_2$ is the edge $a b$; $F_1 inter F_2 inter F_3 = {a}$ and $F_1 inter F_2 inter F_4 = {b}$; $V_c = {a, b}$; $cal(G)_c = {F_3, F_4}$;
  + $F_3 inter F_4$ is a $2$-face $R$ with the diagonal $x y$; $a b x$ and $a b y$ are $2$-faces; $e_1 = F_1 inter F_3 inter F_4$ and $e_2 = F_2 inter F_3 inter F_4$ are edges of $R$ that lie in no other facet;
  + $x in V_A$ and $y in V_B$, for a suitable naming of the sides of $Sigma^*$.
] <p3-lem-incompatible>

#proof[
  $F_1 inter F_2$ is a face of $P$ in $conv Sigma$, with vertices in $Sigma$. Let $a in F_1 inter F_2 inter F_3$ and $b in F_1 inter F_2 inter F_4$ be vertices. They are in $Sigma$, $a in.not F_4$ and $b in.not F_3$. Let $z_1$, $z_2$ be vertices in $F_1 inter F_3 inter F_4$ and in $F_2 inter F_3 inter F_4$, and $Sigma = {a, b, x, y}$.

  _$F_1 inter F_2$ is not a triangle._ Suppose that $F_1 inter F_2 = a b x$. If $z_1 in Sigma$, then $z_1 in {x, y}$. If $z_1 = x$, then $x$ is in all four $F_i$; if $z_1 = y$, then $Sigma subset F_1$; both are impossible. So $z_1$ is strictly on side $1$, and in the same way $z_2$ is strictly on side $2$. So the face $F_3 inter F_4$ has vertices strictly on both sides. It is not an edge, so it is a $2$-face, and it is cut along a diagonal with ends in $Sigma inter F_3 inter F_4 subset {x, y}$. So $x$ is in all four
  $F_i$, a contradiction.

  So $F_1 inter F_2$ is the edge $a b$. The triples $F_1 F_2 F_3$ and $F_1 F_2 F_4$ have only one common vertex and are in $M(Sigma^*)$. As $m(Sigma^*) <= 2$, these are all, $V_c = {a, b}$, and the other two triples are $2$-faces of $P^*$: $e_1$ and $e_2$ are edges of $P$ with exactly three facets each. Not both ends of $e_1$ are in $Sigma$, since $a, b in.not F_3 inter F_4$ and ${x, y} subset F_1$ would give $Sigma subset F_1$. So $e_1$ has a vertex strictly on side $1$, and $e_2$ has one
  strictly on side $2$. As before, $F_3 inter F_4$ is a $2$-face $R$ that is cut along a diagonal with ends in $Sigma inter F_3 inter F_4 = {x, y}$. $F_3$ and $F_4$ have vertices strictly on both sides, so they are the cut facets, as $m(Sigma) <= 2$, along the triangles $x y a$ and $x y b$. The other two triangles $a b x$ and $a b y$ are $2$-faces.

  _The sides._ Consider the cycle of the facets through the edge $a b$; its consecutive pairs are the $2$-faces through $a b$. The section $Sigma$ separates $F_1$ and $F_2$, and it meets the cycle in the two $2$-faces $a b x$ and $a b y$. So these are on the two different arcs between $F_1$ and $F_2$. In $P^*$ the edge $a b$ is a $2$-face that contains the vertices $F_1$, $F_2$ of $Sigma^*$. They are not adjacent, since $F_1 inter F_2$ is not a $2$-face. So $Sigma^*$ cuts this
  $2$-face along the diagonal $F_1 F_2$, and the facets on the two arcs, which are not empty, belong to the two sides $cal(G)_A$ and $cal(G)_B$. So $x$ lies in a facet in $cal(G)_A$, say, and $y$ in one in $cal(G)_B$. As $x in.not V_c = {a, b}$, we have $x in V_A$; likewise $y in V_B$.
]

The conclusion of @p3-lem-incompatible contains the dual hypothesis, $x in V_A$ and $y in V_B$. So, by the lemma for $P$ and for $P^*$, the set $Sigma^*$ meets both $cal(G)_1$ and $cal(G)_2$ if and only if $Sigma$ meets both $V_A$ and $V_B$. Hence every pair $Sigma$, $Sigma^*$ satisfies the hypothesis of @p3-lem-compatible, for a suitable naming of the sides, or that of @p3-lem-incompatible.

#lemma(name: [common refinement for incompatible pairs])[
  In the situation of @p3-lem-incompatible let $V_(i X) = V_i inter V_X$ and $cal(G)_(i X) = (cal(G)_i inter cal(G)_X) without Sigma^*$ for $i = 1, 2$ and $X = A, B$. Let $C_(i A)$ be the incidence structure with the vertices $V_(i A) union {a, b, x, w}$ and the facets $cal(G)_(i A) union {T, F_i, F_3, F_4}$, where $T = {a, b, x, w}$, the vertex $w$ lies exactly in $T, F_i, F_3, F_4$, and all other incidences are those of $P$. Let $C_(i B)$ be defined in the same way with $y$ in place of $x$.
  + If $x, y in.not F_1$, then ${T, F_1, F_3, F_4}$, with $T = conv Sigma$, is a section with $m = 2$ of the polar of $Q_1$, and the polar cut along it gives $C_(1 A)$ and $C_(1 B)$.
  + If $x in F_1$, then $V_(1 A) = emptyset$, $cal(G)_(1 A) = emptyset$, and $Q_1$ is isomorphic to $C_(1 B)$, with $x$ in the role of $w$.
] <p3-lem-refine-incompatible>

#proof[
  We have $V_1 inter V_c = emptyset$, and $cal(G)_1 union cal(G)_2$ contains all facets except $F_3$, $F_4$. So $Q_1$ has the vertices ${a, b, x, y} union V_(1 A) union V_(1 B)$ and the facets $T$, $F_1$, $F_3$, $F_4$ and those in $cal(G)_(1 A) union cal(G)_(1 B)$. No facet in $cal(G)_(1 A)$ is adjacent in $Q_1$ to one in $cal(G)_(1 B)$, as in the proof of @p3-lem-compatible.

  (1) $T inter F_3 inter F_4 = {x, y}$ is disjoint from $F_1$, so the four facets have no common vertex. The triples have the sets of common vertices ${x, y}$, $e_1$, $T inter F_1 inter F_3 = {a}$ and $T inter F_1 inter F_4 = {b}$, since $T inter F_1 = {a, b}$. So this is a section of $Q_1^*$ with $m = 2$, and the corresponding set of two vertices is ${a, b}$. The vertex $x$ lies in at least four facets of $Q_1$ and not in $F_1$; so it lies in a facet in $cal(G)_(1 A) union cal(G)_(1 B)$, and as $x in V_A$ it lies in one in
  $cal(G)_(1 A)$, which is therefore not empty. Likewise $cal(G)_(1 B) != emptyset$ by $y$. So these are the two sides. A vertex in $V_(1 A)$ lies in at least four facets of $Q_1$ and not in $T$, so in a facet in $cal(G)_(1 A)$. So the polytope on the side of $cal(G)_(1 A)$ has the vertices $V_(1 A) union {x} union {a, b}$ and the new vertex, and it is $C_(1 A)$. Likewise for $C_(1 B)$.

  (2) Now $T inter F_1 = a b x$, and $x$ is a vertex of the edge $e_1$, since $x in F_1 inter F_3 inter F_4$. In the vertex figure of $Q_1$ at $x$ the face of $T$ is a triangle $a' b' y'$, where a prime denotes the point of the edge from $x$. It is adjacent along $a' b'$ to the face $f_1$ of $F_1$, along $a' y'$ to the face $f_3$ of $F_3$, and along $b' y'$ to the face $f_4$ of $F_4$, since $a x y subset F_3$ and $b x y subset F_4$. The edge $e_1$ lies in the facets $F_1$, $F_3$, $F_4$ only. So its point $e'_1$ has degree $3$, with the faces
  $f_1$, $f_3$, $f_4$, and the edges $f_1 inter f_3 in.rev a'$, $f_1 inter f_4 in.rev b'$, $f_3 inter f_4 in.rev y'$ join $e'_1$ to $a'$, $b'$, $y'$. So the four faces are triangles, and the vertex figure is a tetrahedron: $x$ is simple in $Q_1$, with the facets $T$, $F_1$, $F_3$, $F_4$. The facets of a polytope that do not contain a given vertex are connected through $2$-faces (in the polar, this is the graph without the vertices of a facet). So $cal(G)_(1 A) union cal(G)_(1 B)$ is connected. It contains no
  adjacent pair of different kinds, and $cal(G)_(1 B) != emptyset$ because of $y$, as $y in.not F_1$. So $cal(G)_(1 A) = emptyset$. A vertex in $V_(1 A)$ would lie in at most three facets, so $V_(1 A) = emptyset$. So $Q_1$ has the vertices ${a, b, x, y} union V_(1 B)$ and the facets $cal(G)_(1 B) union {T, F_1, F_3, F_4}$, with $x$ exactly in the last four. This is $C_(1 B)$.
]

#proof(title: [Proof of @p3-thm-unique-two, end])[
  For compatible pairs use @p3-lem-compatible. Let the pair be incompatible. The vertices $x$, $y$ are not both in $F_1$, and not both in $F_2$, and neither is in $F_1 inter F_2$. Call the index $i A$ _void_ if $x in F_i$, and $i B$ if $y in F_i$. By @p3-lem-refine-incompatible for the sides $1$ and $2$ one can continue after the cut along $Sigma$, by polar cuts with $m <= 2$, and arrives at the multiset of the $C_(i X)$ for the indices that are not void. The configuration of @p3-lem-incompatible is self-polar: polarity exchanges
  $a$ with $F_3$, $b$ with $F_4$, $x$ with $F_1$, $y$ with $F_2$, the sides $1$, $2$ with $A$, $B$, and $w$ with $T$. So $C_(1 B)$ is exchanged with $C_(2 A)$, and $C_(1 A)$ and $C_(2 B)$ are each taken to the structure with the same name. The definition of $C_(i X)$ and the condition "void", an incidence between $F_i$ and $x$ or $y$, are symmetric under this exchange. So @p3-lem-refine-incompatible for $P^*$ says that after the polar cut along $Sigma^*$ one can continue by cuts with $m <= 2$ and arrives at the same multiset. With the induction on the level this proves the theorem.
]

The bound $2$ is used essentially in two places: in @p3-lem-compatible to exclude that three of the $F_i$ meet only strictly on one side of $Sigma$, since they would be three cut facets, and in @p3-lem-incompatible for the edges $e_1$, $e_2$.

== The bounds are sharp; connected sums; additive invariants <p3-sec-sharp>

#proposition(name: [sharpness])[
  Let $i, j in {0, ..., 4}$.
  + Consider the processes that cut $P$ along sections with $m <= i$ until this is impossible. The final multiset of types is unique for all $4$-polytopes $P$ if and only if $i <= 3$. For $i = 4$ it is not unique for the pyramid over the cube.
  + Consider the processes that cut $P$ along sections with $m <= i$ and $P^*$ along sections with $m <= j$. The final multiset is unique for all $P$ if and only if $i, j <= 2$. For $i >= 0$, $j >= 3$ it is not unique for the bipyramid over the tetrahedron, and for $i >= 3$, $j >= 0$ it is not unique for the prism over the tetrahedron.
] <p3-prop-sharp>

#proof[
  _Uniqueness for smaller bounds._ In (1) let $i = 2$. Crossing pairs have $m = 2$, and by @p3-prop-two-canonical (1) we are in the case of @p3-lem-case-equal, where all $W_(p q)$ have $m <= 2$. So the proof of @p3-thm-unique-three applies. For $i <= 1$ there are no crossing pairs. In (2) let $i, j <= 2$, not both equal to $2$. Two sections of $P$, or of $P^*$, are treated as in (1). An incompatible pair has $m(Sigma) = m(Sigma^*) = 2$, so there is none. For compatible pairs @p3-lem-compatible does not raise $m$.

  _The pyramid over the cube, $i = 4$._ By @p2-thm-pyr-sections and @p2-ex-pyr its sections are ${a} union N(v)$ for the eight vertices $v$ of the cube, where $a$ is the apex and $N(v)$ is the set of the neighbours of $v$; all have $m = 4$. As $v$ is alone on its side, the section of $v$ separates two vertices of the section of $v'$ if and only if $v in N(v')$. So a maximal non-crossing family is a maximal set of pairwise non-adjacent vertices of the cube. The four vertices of one colour give five simplices. Two
  opposite vertices give two simplices and the pyramid over the cube without these two vertices, which is an octahedron; and the pyramid over the octahedron has no section (@p2-ex-pyr).

  _The bipyramid over the tetrahedron, $j >= 3$._ It is cut along its section with $m = 0$ into two simplices. Its polar is the prism over the tetrahedron. The neighbours of a vertex of the prism form a section with $m = 3$, since one of its triangles is a $2$-face of a tetrahedral facet and the three others contain a diagonal of a square. It cuts off a simplex and leaves the pyramid over the triangular prism. This is not a simplex and has a section with $m = 3$ (@p2-ex-pyr), so it is cut at least once more in every continuation. So
  this process ends with at least three pieces. (In fact it ends with four simplices.) The case $i >= 3$ follows by polarity.
]

#proposition(name: [cuts with $m = 0$ in $P$ and in $P^*$])[
  + Cut $P$ or $P^*$ along sections with $m = 0$, where pieces may be simplices, in any order until this is impossible. The final multiset of types is unique, for every $4$-polytope.
  + There are elementary $4$-polytopes $P$ such that both $P$ and $P^*$ are connected sums, along a tetrahedron, of two polytopes that are not simplices.
] <p3-prop-sums-both>

#proof[
  (1) is @p3-prop-sharp (2) for $i = j = 0$. (2) Let $Q$ be an elementary polytope with a simple vertex $p$, not a simplex, and $Q_2$ an elementary polytope with a tetrahedral facet, not a simplex. Let $Q_1$ be the polytope that we get when we truncate $Q$ at $p$. In the polar this is a connected sum of $Q^*$ and a simplex. So $Q_1$ is elementary, and it has a new tetrahedral facet $T$. Let $P$ be a connected sum of $Q_1$ and $Q_2$ along $T$, with $M = emptyset$. Let $F_1, ..., F_4$ be the facets of $Q_1$ adjacent to $T$. They are facets of $P$.
  Every three of them have a common edge of $Q_1$, which leaves $T$ at a vertex. This edge is not in $T$, so the facets of $P$ that contain it are the same three; and the four have no common vertex. So ${F_1, ..., F_4}$ is a section of $P^*$ with $m = 0$. One side is the set of the facets of $P$ that come from $Q_2$, and the other side is the rest. The polytopes of the polar cut are $Q$, where the four facets are extended to the old vertex $p$, and a connected sum of a simplex and $Q_2$. Both are not simplices.
]

The smallest instance of (2) is $Q = Q_2 =$ 6-1, the $2$-fold pyramid over a square; it has $f_0 = f_3 = 11$ and level $12$. No instance has smaller level: let $Sigma$ and $Sigma^*$ have $m = 0$ and no simplex piece. By @p3-lem-incompatible they are compatible, and by @p3-lem-compatible the two cuts give $Q_2$, $Q_B$ and a third polytope $Q_0$, each time with $m = 0$. So
$lev(P) = lev(Q_2) + lev(Q_B) + lev(Q_0) + 8 >= 2 + 2 + 0 + 8$ by @p2-eq-level, since a polytope that is not a simplex has level at least $2$.

#corollary(name: [additive invariants])[
  Let $cal(E)$ be the set of the types of $4$-polytopes without a section with $m <= 3$, and $bb(N)^((cal(E)))$ the free commutative monoid on $cal(E)$, so that $End(P) in bb(N)^((cal(E)))$. For every gluing $Gamma = Gamma(Q_1, T_1, Q_2, T_2, beta, M)$ with the vertex condition and $abs(M) <= 3$ we have
  $ End(Gamma) = End(Q_1) + End(Q_2) . $
  Every function $phi$ on the types of $4$-polytopes with values in an abelian group that satisfies $phi(Gamma) = phi(Q_1) + phi(Q_2)$ for all these gluings has the form $phi = hat(phi) compose End$ for a unique homomorphism $hat(phi)$ on $bb(N)^((cal(E)))$, and every choice of the values on $cal(E)$ occurs.
] <p3-cor-additive>

#proof[
  The section $vert T$ of $Gamma$ has $m = abs(M)$ (@p2-thm-gluing). Take it as the first cut in @p3-thm-unique-three. For the second statement, $phi(P)$ is the sum of the values of $phi$ on the final pieces.
]

For example, the number of the final pieces that are not simplices is additive. Two simple additive functions are $g_2$ and $f_0 - 4$.

#computation(name: [uniqueness; `uniqueness.cpp`])[
  All sequences of cuts along sections with $m <= i$ in $P$ and $m <= j$ in $P^*$ were computed, where $j = -1$ means that $P^*$ is not cut. @p3-tab-uniqueness gives the number of the types with more than one final multiset. The first column of numbers is for all $4$-polytopes with at most eight vertices, elementary or not, and for their polars; a type is counted twice if it and its polar both have at most eight vertices.
  The second one is for the $2176$ elementary types of level at most $9$. For $(i, j) = (0, 3)$ the smallest example is 6-3, of level $4$, the bipyramid over the tetrahedron, with two or four simplices; for $(1, 3)$ it is 6-2, of level $3$; for $(4, -1)$ the lowest level is $6$, and one of the examples is the pyramid over the cube.

  The program also checks the statements of @p3-lem-cases, @p3-lem-case-equal, @p3-lem-case-edge with the explicit map $y |-> v$, @p3-lem-compatible, @p3-lem-incompatible and @p3-lem-refine-incompatible, for all pairs of sections of the types in both columns and for $2000$ random gluings with at most $14$ vertices, $537$ of them with $g_2 > 0$. There was no violation.
] <p3-comp-uniqueness>

#figure(
  table(
    columns: 3,
    align: (center, center, center),
    table.header[$(i, j)$][at most eight vertices, any $g_2$][elementary, level at most $9$],
    [$(3, -1)$], [$0$ of $2660$], [$0$ of $2176$],
    [$(1, 1)$], [$0$ of $2660$], [$0$ of $2176$],
    [$(1, 2)$], [$0$ of $2660$], [$0$ of $2176$],
    [$(2, 2)$], [$0$ of $2660$], [$0$ of $2176$],
    [$(0, 3)$], [$118$ of $2660$], [$40$ of $2176$],
    [$(1, 3)$], [$399$ of $2660$], [$501$ of $2176$],
    [$(3, 3)$], [$1532$ of $2660$], [$2167$ of $2176$],
    [$(4, -1)$], [not run], [$74$ of $2176$],
  ),
  caption: [The number of types for which the final multiset is not unique, for cuts with $m <= i$ in $P$ and $m <= j$ in $P^*$. The rows with $0$ are cases of @p3-thm-unique-three and @p3-thm-unique-two.],
) <p3-tab-uniqueness>

#remark(name: [proper sections])[
  The uniqueness needs the simplices as pieces. If one cuts only along proper sections, that is, never splits off a simplex, the result is not unique, even for $m = 0$. Let $A$ and $C$ be $4$-polytopes of different types, not simplices, without a section with $m = 0$ and with a tetrahedral facet, and let $S$ be a simplex.
  Let $P$ be a connected sum of $A$, $S$ and $C$ along two different facets of $S$. The only sections of $P$ with $m = 0$ are the two seams (@p2-lem-sections-of-pieces), and both are proper. If we cut along the first one, the pieces are $A$ and a connected sum of $S$ and $C$, and no proper section with $m = 0$ is left; if we cut along the second one, they are a connected sum of $A$ and $S$, and $C$.
  The two multisets are different, because $A$ and $C$ have different types and $A$ has fewer vertices than its connected sum with $S$. For $A$ and $C$ one can take the pyramids over the square pyramid and over the triangular prism; then $lev(P) = 2 + 3 + 8 = 13$.

  For proper sections with any $m$ the failure begins earlier. By `uniqueness.cpp`, $2064$ of the $2176$ elementary types of level at most $9$ have more than one final multiset, the smallest at level $5$; with $m = 0$ there is none at these levels.
] <p3-rem-proper>

== Realization spaces for a family of sections <p3-sec-real-family>

@p2-thm-real can be applied to all members of a family of non-crossing sections. For $m = 0$, and for $m <= 1$, the result is a description of $RR(cal(P))$ that depends on no choice.

#proposition(name: [realization spaces for a non-crossing family])[
  Let $cal(P)$ be the type of an elementary $4$-polytope and $FF$ a set of $k - 1$ pairwise non-crossing sections, with the pieces $cal(Q)_1, ..., cal(Q)_k$ (@p2-lem-tree). Let $Z_FF$ be the set of the families $(Q_1, ..., Q_k)$ in $product_i RR(cal(Q)_i)$ that agree at the four points of $Sigma$ for every $Sigma in FF$.
  + $Z_FF$ is a smooth manifold of dimension $sum_i (lev(cal(Q)_i) + 20) - 16 (k - 1)$, and $RR(cal(P)) subset Z_FF$ is a submanifold of codimension $sum_i lev(cal(Q)_i) + 4 (k - 1) - lev(cal(P))$. This is the sum of the numbers $m$ at the successive cuts, each taken in the current polytope.
  + If all members of $FF$ have $m = 0$, then $RR(cal(P))$ is an open subset of $Z_FF$.
  + The map $RR(cal(P)) -> product_i Rpr(cal(Q)_i)$ is surjective.
  + If $FF$ is invariant under the automorphisms of $cal(P)$, then the automorphism group of $cal(P)$ acts on the tree of pieces, and the inclusion in (1) and the map in (3) are equivariant. This holds for the set of all sections with $m = 0$, for the set of all sections with $m <= 1$, and for the set $FF_0$ of @p3-thm-canonical.
] <p3-prop-real-family>

#proof[
  (1) We argue by induction along the tree from a leaf. The projection $RR(cal(Q)_i) -> (bb(R)^4)^Sigma$ is a submersion, because the affine group acts transitively on the affinely independent quadruples (proof of @p2-thm-real (3)). The projection of a fibre product to the coordinates of a further section is again equivariant, so it is a submersion. This gives the statement on $Z_FF$. $RR(cal(P))$ is a manifold of dimension $lev(cal(P)) + 20$ (@p2-thm-rs (1)). By @p2-thm-real (3) it is a submanifold of the fibre product of the realization spaces of the two
  pieces at the first section, and so on; so it is a submanifold of $Z_FF$. The codimension follows from @p2-eq-level.

  (2) is @p2-thm-real (2) with $M = emptyset$, applied successively: for open subsets of the factors the fibre product is an open subset.

  (3) Let classes in $Rpr(cal(Q)_i)$ be given. Cut along one $Sigma in FF$ into two pieces. By induction these have realizations whose pieces have the given classes. By @p2-thm-real (4) there is a realization of $cal(P)$ whose two pieces are projectively equivalent to these realizations, and a projective transformation that is admissible for a polytope is admissible for its pieces.

  (4) An automorphism permutes the members of $FF$ and the components of the complement. The three sets are defined by the type alone.
]

For the set of all sections with $m = 0$ the description of $RR(cal(P))$ as an open subset of the iterated fibre product is canonical: the factors, the tree and the common coordinates are determined by $cal(P)$. If $cal(P)$ is not a pyramid, then $dim Rpr(cal(P)) = lev(cal(P)) - 4 = sum_i lev(cal(Q)_i) + 4 (k - 2)$ in this case. For the final pieces of
@p3-thm-unique-three with $m = 2, 3$ the types of the factors are determined by $cal(P)$, but the maps $RR(cal(P)) -> Rpr(cal(Q)_i)$ are not: in @p3-lem-case-edge the pieces $B_1$ and $B_2$ are isomorphic but different subsets of $P$. So in general there are several maps of $RR(cal(P))$ onto the same product. The fibres of such a map are described in Part V (@p5-thm-product).
