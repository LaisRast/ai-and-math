#import "notation.typ": *

= Symmetric realizations <p5-sec-symmetric>

Let $Aut(P)$ be the group of the automorphisms of the face lattice of $P$, and let $G$ be a subgroup of it. A realization of $P$ is _$G$-symmetric_ if every $g in G$ is induced by an isometry that maps the realization to itself. We often use that _an automorphism that fixes all faces of a complete flag is the identity_, since the graph of flags is connected.

== Fixed points in the projective realization space <p5-sec-fixed>

The group $Aut(P)$ acts on $Rpr(P)$ by permutation of the labels.

#lemma[
  $P$ has a $G$-symmetric realization if and only if $G$ has a fixed point in $Rpr(P)$. In this case there are a cone $(V, H)$ over $P$ and a homomorphism $G -> GL_(d + 1)(bb(R))$, $g |-> D_g$, with
  $ D_g vb(V)_x = vb(V)_(g x) quad "and" quad H_F compose D_g^(-1) = H_(g F) $ <p5-eq-equivariant>
  for all $g in G$, all vertices $x$ and all facets $F$.
] <p5-lem-fixed>

#proof[
  An isometry that permutes the vertices of a realization according to $g$ shows that its class is fixed by $g$. Conversely let the class of the cone $(V, H)$ be fixed by $G$. Let $hat(G)$ be the group of the pairs $(D, g)$ of a linear map $D$ and an element $g in G$ such that $D$ maps the ray of $vb(V)_x$ to the ray of $vb(V)_(g x)$ for all $x$. By assumption $hat(G) -> G$ is surjective. The kernel consists of the linear maps for which all $vb(V)_x$ are eigenvectors with positive eigenvalues. Such a map $D$ also multiplies every form $H_F$ by a positive factor; so the factors form an element of $C_P$, and as we saw after @p5-lem-joins, $D$ is a positive scalar on each
  $W_a$. So the kernel is isomorphic to $bb(R)^(j(P))$, as a module over $G$. An extension of a finite group by a real vector space splits, because $H^2 (G, bb(R)^j) = 0$. So there is a homomorphism $g |-> D_g$ with $D_g vb(V)_x in pos vb(V)_(g x)$. If $g x = x$, then $vb(V)_x$ is an eigenvector of $D_g$ with a positive eigenvalue, and $D_g$ has finite order; so the eigenvalue is $1$. Therefore the $vb(V)_x$ can be rescaled along the orbits of $G$ such that $D_g vb(V)_x = vb(V)_(g x)$. The same argument applies to the forms.

  Let $ell_0$ be a linear form that is positive at all $vb(V)_x$. The sum of the $ell_0 compose D_g$, $g in G$, is an invariant form $ell$ with this property. Take also an invariant scalar product on $bb(R)^(d + 1)$. In the affine hyperplane $ell = 1$ the points $vb(V)_x \/ ell(vb(V)_x)$ are the vertices of a $G$-symmetric realization.
]

== Equivariant gluing <p5-sec-equivariant>

The following theorem holds for all polytopes. Let $Orb$ be an orbit of $G$ on the set of the sections of $P$, and suppose that no two members of $Orb$ cross. Then $G$ acts on the tree of the pieces of $P$ at $Orb$ (@p4-lem-tree). For $Sigma in Orb$ let $G_Sigma$ be its stabilizer.

#lemma[
  One of the following two cases occurs.
  + All members of $Orb$ are seams of one piece $B_0$, which is mapped to itself by $G$. The other pieces $B_Sigma$, $Sigma in Orb$, are leaves, with $B_Sigma$ on the other side of $Sigma$.
  + $Orb = {Sigma}$, and some elements of $G$ exchange the two pieces of $P$ at $Sigma$.
] <p5-lem-star>

#proof[
  A finite group that acts on a finite tree fixes a node, or it maps an edge to itself and exchanges its ends. Here $G$ is transitive on the edges. If a node $B_0$ is fixed, then all edges are at $B_0$, and this is case (1). Otherwise some edge is mapped to itself and its ends are exchanged. By transitivity it is the only edge, and this is case (2).
]

In case (1) an element of $G_Sigma$ maps $B_Sigma$ to itself. For a piece $B$ and a group that maps it to itself we say that $B$ has a symmetric realization for this group if it has one for its image in $Aut(B)$. (The map to $Aut(B)$ is injective by the next lemma, applied to a seam of $B$.)

#lemma[
  Let $Sigma$ be a section of $P$, and let $g in Aut(P)$ fix every element of $Sigma$ and map each side of $Sigma$ to itself. Then $g$ is the identity.
] <p5-lem-rigid-section>

#proof[
  $g$ induces an automorphism of each of the two pieces at $Sigma$. It fixes the facet $conv Sigma$ of the piece and all faces of this simplex, so a complete flag of the piece. So it is the identity on both pieces, and hence on $vert P$.
]

#theorem(name: "equivariant gluing")[
  Let $P$ be a $d$-polytope, $d >= 3$, $G <= Aut(P)$, and $Orb$ an orbit of $G$ on the sections of $P$ whose members do not cross.
  + In case (1) of @p5-lem-star, $P$ has a $G$-symmetric realization if and only if $B_0$ has a $G$-symmetric realization and, for one $Sigma in Orb$, the leaf $B_Sigma$ has a $G_Sigma$-symmetric one. (One $Sigma$ is enough, because $G$ permutes the leaves transitively.)
  + In case (2) let $G' <= G$ be the subgroup of index $2$ that maps the pieces to themselves. Then $P$ has a $G$-symmetric realization if and only if one piece has a $G'$-symmetric realization.
] <p5-thm-equivariant>

"Only if" is clear in both cases, because a symmetric realization of $P$ is cut into symmetric realizations of the pieces. We prove the converse.

#proof(title: "Proof of (1)")[
  Take a cone $(V, H)$ over $B_0$ with an action $g |-> D_g$ of $G$ as in @p5-lem-fixed. For $Sigma in Orb$ let $T_Sigma = conv Sigma$, and let $H_Sigma$ be its form. For a ridge $rho$ of $T_Sigma$ let $N_rho$ be the other facet of $B_0$ that contains $rho$. It can be one of the seams; if $rho$ is a ridge of two seams, $N_rho$ depends on the seam from which we look, and we say so. We define the form
  $ B_rho = cases(H_(N_rho) &"if" N_rho "is not a seam,", H_Sigma + H_(Sigma') &"if" N_rho = T_(Sigma') "with" Sigma' in Orb.) $
  It is non-negative on $B_0$ and vanishes on $rho$. Its zeros among the vertices of $B_0$ are those of $N_rho$ in the first case and those of $rho$ in the second. The definition is symmetric in $Sigma$ and $Sigma'$, and by @p5-eq-equivariant the family of the $B_rho$ is invariant under $G$. For a pair $(Sigma, rho)$ let $overline(B)_rho$ be $B_rho$ divided by its value at the vertex of $T_Sigma$ opposite to $rho$. Let $c_rho = 0$ if $rho$ is not a face of $P$, that is, if $rho in M(Sigma)$, and $c_rho = 1$
  otherwise. This does not depend on $Sigma$ if $rho$ is a ridge of two seams.

  _The position of $B_Sigma$._ Fix $Sigma in Orb$ for which $B_Sigma$ has a $G_Sigma$-symmetric realization, and take a cone $K$ over $B_Sigma$ with an action $D'$ of $G_Sigma$ as in @p5-lem-fixed. For the ridges $rho$ of $T_Sigma$ let $A'_rho$ be the form of the facet of $B_Sigma$ adjacent to $T_Sigma$ at $rho$, with the value $1$ at the vector of the vertex opposite to $rho$. Together with the form of $T_Sigma$ these $d$ forms are a basis. So there is a unique linear isomorphism $theta$ that transforms the form of $T_Sigma$ in $K$ into $-H_Sigma$ and
  $A'_rho$ into
  $ A_rho = overline(B)_rho + c_rho H_Sigma $ <p5-eq-A-rho>
  for every $rho$. It maps the vectors of the vertices in $Sigma$ to those in $V$, since on $ker H_Sigma$ the $A_rho$ are the coordinates with respect to these vectors. For $g in G_Sigma$ the map $D_g theta D'^(-1)_g$ has the same properties, because the $overline(B)_rho$, $c_rho$, $H_Sigma$ and the $A'_rho$ are permuted by $G_Sigma$. So it is equal to $theta$, and $theta(K)$ is invariant under the $D_g$, $g in G_Sigma$. For the other members of $Orb$ take the images of $theta(K)$ under $G$; this is well defined. So we have a vector $vb(V)_x$
  for every vertex $x$ of $P$, and $D_g vb(V)_x = vb(V)_(g x)$ for all $g in G$.

  _Signs._ Let $Sigma in Orb$, and let $y$ be a vertex of $B_Sigma$ outside $Sigma$.

  (i) _For the ridges $rho$ of $T_Sigma$ we have $B_rho (vb(V)_y) >= 0$, with equality if and only if $rho in M(Sigma)$ and $y$ lies in the facet of $B_Sigma$ at $rho$._ Indeed $H_Sigma (vb(V)_y) < 0$ and $A_rho (vb(V)_y) >= 0$, and $overline(B)_rho = A_rho - c_rho H_Sigma$.

  (ii) _If $F != T_Sigma$ is a facet of $B_0$ that is not adjacent to $T_Sigma$, then $H_F (vb(V)_y) > 0$._ Let $vb(z)$ be the vector with $H_Sigma (vb(z)) = -1$ and $B_rho (vb(z)) = 0$ for all $rho$. The cone $C = {H_Sigma >= 0, B_rho >= 0 "for all" rho}$ is simplicial with the generators $-vb(z)$ and $vb(V)_n$, $n in Sigma$, and it contains the cone over $B_0$. Suppose that $H_F (-vb(z)) >= 0$. Then $H_F >= 0$ on $C$. So ${H_F = 0}$ meets $C$ in a face that contains the cone over $F$, so in a facet of $C$. So $F$ lies in
  the kernel of $H_Sigma$ or of some $B_rho$, and then $F = T_Sigma$ or $F = N_rho$, a contradiction; if $N_rho$ is a seam, the second case is impossible anyway, because then the zeros of $B_rho$ in $B_0$ are only those in $rho$. So $H_F (vb(z)) > 0$. By (i) $vb(V)_y$ is the sum of a positive multiple of $vb(z)$ and a non-negative combination of the $vb(V)_n$, $n in Sigma$. So $H_F (vb(V)_y) > 0$.

  (iii) _If $Sigma' != Sigma$ is another member of $Orb$, then $H_(Sigma')(vb(V)_y) > 0$._ If $T_(Sigma')$ is not adjacent to $T_Sigma$, this is (ii). Otherwise let $rho$ be the common ridge. Then $H_(Sigma')(vb(V)_y) = B_rho (vb(V)_y) - H_Sigma (vb(V)_y) > 0$ by (i).

  (iv) _If $rho$ is a ridge of a seam $T_(Sigma'')$ with $Sigma'' != Sigma$, then $B_rho (vb(V)_y) >= 0$._ If $N_rho$ (with respect to $Sigma''$) is not a seam, then $B_rho$ is the form of this facet, and we use (ii), or (i) if the facet is adjacent to $T_Sigma$. If $N_rho = T_Sigma$, we use (i). If $N_rho$ is a third seam, then $B_rho$ is a sum of two numbers that are positive by (iii).

  _The facets of $P$._ We show that for every facet $F$ of $P$ there is a linear form that vanishes at the vectors of the vertices of $F$ and is positive at all other $vb(V)_x$. Then the vectors $vb(V)_x$ and these forms are a cone over $P$ whose class is fixed by $G$, and @p5-lem-fixed proves the theorem. Recall that $F$ has vertices on both sides of $Sigma$ if and only if $F inter T_Sigma$ is a ridge of $T_Sigma$ in $M(Sigma)$, and that $F$ has a $(d - 1)$-dimensional part in some piece.

  - _$F_0 = F inter B_0$ is a facet of $B_0$._ It is not a seam. Then $F$ consists of $F_0$ and of the facets of the $B_Sigma$ at $rho$ for those $Sigma$ and $rho in M(Sigma)$ with $N_rho = F_0$. The form $H_(F_0)$ has the right signs by (i) and (ii).
  - _$F$ has $(d - 1)$-dimensional parts in two leaves $B_Sigma$, $B_(Sigma')$ and none in $B_0$._ This happens if $T_Sigma$ and $T_(Sigma')$ share a ridge $rho$ that is not a face of $P$: then $F$ passes at $rho$ from $B_Sigma$ to $B_(Sigma')$. As every leaf has only one seam and $rho$ lies in only two facets of $B_0$, there are no other parts. The form is $B_rho$. As $c_rho = 0$, it vanishes on both parts by @p5-eq-A-rho. It is positive at the other vertices of $B_0$, at the other vertices of $B_Sigma$ and $B_(Sigma')$ by (i), and at the vertices of the other
    leaves, as a sum of two positive numbers, by (iii).
  - _$F$ is a facet of one leaf $B_Sigma$, adjacent to $T_Sigma$ at a ridge $rho in.not M(Sigma)$._ The form is $A_rho = overline(B)_rho + H_Sigma$. On $B_Sigma$ it has the right signs. On $B_0$ both summands are non-negative, and they vanish together only on $rho$. On the other leaves the first summand is non-negative by (iv) and the second is positive by (iii).
  - _$F$ is a facet of one leaf $B_Sigma$, not adjacent to $T_Sigma$._ Let $H_F$ be its form in $theta(K)$. Let $vb(z)'$ be the vector with $H_Sigma (vb(z)') = 1$ and $A_rho (vb(z)') = 0$ for all $rho$. The argument in (ii), applied to $B_Sigma$, its facet $T_Sigma$ with the form $-H_Sigma$ and the adjacent facets with the forms $A_rho$, shows $H_F (vb(z)') > 0$. Let $x$ be a vertex of $P$ that is not in $B_Sigma$. Then $H_Sigma (vb(V)_x) > 0$, for vertices of leaves by (iii). Moreover
    $A_rho (vb(V)_x) = overline(B)_rho (vb(V)_x) + c_rho H_Sigma (vb(V)_x) >= 0$, for vertices of leaves by (iv). So $vb(V)_x$ is the sum of a positive multiple of $vb(z)'$ and a non-negative combination of the $vb(V)_n$, $n in Sigma$, and $H_F (vb(V)_x) > 0$.

  These are all facets of $P$: if $F$ has no $(d - 1)$-dimensional part in $B_0$, it has one in a leaf $B_Sigma$. If this part is adjacent to $T_Sigma$ at a ridge $rho in M(Sigma)$, then $F$ continues beyond $rho$, and since $N_rho$ is not a part of it, $N_rho$ is a seam and $F$ continues in the leaf behind it.
]

#proof(title: "Proof of (2)")[
  Let $Sigma = {n_1, ..., n_d}$ and $M = M(Sigma)$, regarded as a set of indices. The group $G$ acts on the indices, and $M$ is invariant. Let $vb(e)_0, ..., vb(e)_d$ be the standard basis of $bb(R)^(d + 1)$. Define $D_g vb(e)_i = vb(e)_(g(i))$ for $i >= 1$ and $D_g vb(e)_0 = vb(e)_0$ if $g in G'$, $D_g vb(e)_0 = -vb(e)_0$ otherwise. This is a homomorphism. Let $H = vb(e)_0^*$, $c_i = 0$ for $i in M$ and $c_i = 1$ for $i in.not M$.

  Let $B$ be a piece with a $G'$-symmetric realization, and take a cone over it with an action of $G'$ as in @p5-lem-fixed. As in the proof of (1) there is a unique linear map that transforms its form of $conv Sigma$ into $H$ and its normalized forms of the facets adjacent to $conv Sigma$ into the $vb(e)_i^* - (c_i \/ 2) H$. Let $K_1$ be the image. By uniqueness it is invariant under the $D_g$ with $g in G'$, and $vb(V)_(n_i) = vb(e)_i$. Let $K_2 = D_g K_1$ for an element $g in G without G'$. This does not depend on $g$. It is a cone over the other
  piece. Its form of $conv Sigma$ is $-H$, and its normalized forms of the adjacent facets are the $vb(e)_i^* + (c_i \/ 2) H$. The difference is $c_i H$. So $K_1$ and $K_2$ satisfy @p5-eq-N and @p5-eq-signs, and by @p5-thm-normal-form they form a cone over $P$. It is invariant under $G$, up to positive factors of the forms. So its class is a fixed point.
]

#remark[
  The theorem starts from a given polytope $P$, and the sets $M(Sigma)$ are read off from $P$. If one wants to _construct_ polytopes from $B_0$ and the leaves in this way, one has to check the vertex condition for the successive gluings. Otherwise the vectors still have the signs found in the proof, but some of them do not generate extreme rays.
] <p5-rem-construct>

#corollary[
  Let $G <= Aut(P)$, and let $FF$ be a $G$-invariant set of pairwise non-crossing sections of $P$. Then $P$ has a $G$-symmetric realization if and only if every piece $B$ of $P$ at $FF$ has a $G_B$-symmetric realization, where $G_B$ is the stabilizer of $B$.
] <p5-cor-tree>

#proof[
  We use induction on $abs(FF)$. Cut along one orbit $Orb subset FF$. The other members of $FF$ are sections of the pieces at $Orb$ and do not cross there. In case (1) of @p5-lem-star the members of $FF$ in $B_0$ form a $G$-invariant set, and those in $B_Sigma$ a $G_Sigma$-invariant set. An element of $G$ that maps a piece at $FF$ inside $B_Sigma$ to itself maps $B_Sigma$ to itself; so the stabilizers are the same. In case (2) the same holds for $G'$ and the two pieces. Use @p5-thm-equivariant and the induction hypothesis.
]

One can take for $FF$ the set of all sections of $P$ that are not crossed by another section.

#corollary[
  Let $Orb$ be an orbit of $G$ on the simple vertices of $P$ whose elements are pairwise not adjacent, and suppose that $f_0 (P) - abs(Orb) >= d + 1$. Then $P$ has a $G$-symmetric realization if and only if $conv(vert P without Orb)$ has one. The polar statement holds for facets that are simplices and pairwise share no ridge.
] <p5-cor-orbit-simple>

The condition on $f_0 (P)$ excludes only the simplex and the unions of two simplices with $Orb = {v, v'}$.

#proof[
  $P$ is not a simplex, since otherwise $abs(Orb) >= 1$ gives $f_0 (P) - abs(Orb) <= d$. So the sets $N(v)$, $v in Orb$, are sections. They are different: if $N(v) = N(v') = Sigma$ with $v != v'$, then ${v}$ and ${v'}$ are the two components of the graph of $P$ without $Sigma$ (@p4-prop-cut (2)), so $f_0 (P) = d + 2$, and $abs(Orb) >= 2$ contradicts the hypothesis. They do not cross, because $v$ is the only vertex on its side of $N(v)$, and $v in.not N(v')$. The leaves at $N(v)$ are simplices, which have realizations with all symmetries. If $abs(Orb) = 1$, then $G$ fixes the vertex $v$ and does not exchange the pieces. So in all cases @p5-lem-star (1) applies, with the leaves $conv N[v]$, $v in Orb$, and with
  $B_0 = conv(vert P without Orb)$. Use @p5-thm-equivariant (1).
]

== Splitting of vertices <p5-sec-splitting>

If an orbit of simple vertices contains two adjacent vertices $y$, $v$, then $N(y)$ and $N(v)$ cross, and @p5-cor-orbit-simple does not apply. In the following case one can replace each such pair by one vertex. This step works for all polytopes.

#proposition[
  Let $P$ be a $d$-polytope, $d >= 3$, $G <= Aut(P)$, and let $cal(E)$ be a $G$-orbit of edges $e = y v$ of $P$ such that
  - $y$ and $v$ are simple, exactly one facet $Phi_y$ at $y$ and exactly one facet $Phi_v$ at $v$ is a simplex, $v in.not Phi_y$ and $y in.not Phi_v$;
  - ends of different members of $cal(E)$ are different and not adjacent.
  Let $Z$ be obtained from $P$ by cutting off one end of every $e in cal(E)$ along its neighbours, and let $z_e$ be the other end. Up to isomorphism $Z$ does not depend on the choice of the ends, and $G$ acts faithfully on it. If $Z$ has a $G$-symmetric realization, then $P$ has one. If $P$ is elementary, then so is $Z$, and $lambda(Z) = lambda(P) - abs(cal(E))$.
] <p5-prop-splitting>

#proof[
  $P$ is not a simplex, because $y$ lies in facets that are not simplices. So $N(y)$ is a section (@p4-cor-no-section (2)).

  _The type of $Z$._ Let $rho_y = N(y) without {v}$ and $rho_v = N(v) without {y}$. So $Phi_y = rho_y union {y}$ and $Phi_v = rho_v union {v}$. The other facets $G_1, ..., G_(d - 1)$ at $y$ contain $v$; they are the facets at $v$ other than $Phi_v$, and they are not simplices. Cut off $y$. A facet of $P$ gives a facet of the remaining polytope if and only if it has a vertex outside $N[y]$, and a facet at $y$ with all its vertices in $N[y]$ is a simplex. So the facets of the remaining polytope are the $G_i without {y}$, the set $rho_y union {v}$, the set $rho_v union {v}$, and the facets of $P$
  that do not contain $y$, other than $Phi_v$. With $z_e$ in place of $v$ this list is symmetric in $y$ and $v$.

  _The other edges._ Let $e' = y' v'$ be another member of $cal(E)$. We show that $e'$ has the same properties in the new polytope. The vertices $y'$, $v'$ are not in $N(y) union N(v)$. So they are not in $rho_y union rho_v$, their facets correspond to those in $P$, and they are still simple. The simplices $Phi_(y')$, $Phi_(v')$ contain neither $y$ nor $v$ and do not change. No other facet at $y'$ becomes a simplex: suppose that $G_i without {y}$ is a simplex with $y' in G_i$. Then $v$ and $y'$ are adjacent after the cut, but not in $P$. New edges arise only between elements of $N(y)$, and $y' in.not N(y)$, a contradiction. New edges at an end of a member of $cal(E)$ other than $e$ do not arise for the same reason, so the ends of different members are still not adjacent. Hence the edges can be treated one after the other, in any order.
  This shows that the choice of the ends does not matter, and gives the action of $G$.

  _It is faithful._ If $g != 1$ acts trivially on $Z$, then $g$ fixes all vertices of $P$ except some ends, and it exchanges $y$ and $v$ for some $e$. Then $rho_y = g(rho_y) = rho_v$, and these $d - 1$ vertices separate ${y, v}$ from the other vertices in the graph of $P$. This graph is $d$-connected by Balinski's theorem [Zie95, Thm 3.14], so there are no other vertices, and $P$ is a simplex, a contradiction.

  _The number $lambda$._ We have $m(N(y)) = d - 1$, because exactly one facet at $y$ is a simplex. So $lambda$ drops by $1$ @p5-eq-lambda-additive, and the same holds for each of the other edges. If $P$ is elementary, then so are its pieces.

  _The facets of $P$._ A facet of $P$ other than $Phi_y$, $Phi_v$ contains both ends of $e$ or none of them. So the facets of $Z$ are the facets of $P$ other than the $Phi_y$, $Phi_v$, with $y$ and $v$ replaced by $z_e$, and the simplices $rho_y union {z_e}$, $rho_v union {z_e}$ for $e in cal(E)$. The sets $rho_y$, $rho_v$ contain no end of a member of $cal(E)$.

  _A line at $z_e$._ Take a $G$-symmetric realization of $Z$. For a facet $F$ of $Z$ let $h_F$ be the affine function that vanishes on $F$, is positive on the rest of $Z$ and has a gradient of length $1$. Fix $e = y v$, and let $vb(z)$ be the point of $z_e$. Write $h_y$, $h_v$ for the functions of $rho_y union {z_e}$ and $rho_v union {z_e}$. The $d - 1$ ridges of the simplex $rho_y union {z_e}$ that contain $z_e$ lie in the facets $G_i$, one in each. So the hyperplanes $aff G_i$ meet ${h_y = 0}$ in the $d - 1$ facet hyperplanes at the vertex $vb(z)$ of this simplex. Hence $ell = aff G_1 inter dots.c inter aff G_(d - 1)$ meets ${h_y = 0}$ only in $vb(z)$. As $dim ell >= 1$, it is a line, and for the same reason it meets
  ${h_v = 0}$ only in $vb(z)$. Let $vb(t)$ be a unit vector in the direction of $ell$. Then $h_y$ and $h_v$ are strictly monotone along $ell$. _They are monotone in different directions._ Otherwise we may assume that both increase in the direction $vb(t)$. The only facets of $Z$ at $z_e$ are the $G_i$ and these two, so $vb(z) + epsilon vb(t) in Z$ for small $epsilon > 0$. So the face $G_1 inter dots.c inter G_(d - 1)$ of $Z$ has a vertex other than $z_e$, and $P$ has a vertex other than $y$, $v$ in $G_1 inter dots.c inter G_(d - 1)$. But in $P$ this face is the
  edge $y v$, a contradiction. So we may assume that $h_y$ decreases and $h_v$ increases in the direction $vb(t)$.

  _The new points._ For every $e in cal(E)$ replace $z_e$ by the two points $vb(y) = vb(z) + epsilon vb(t)$ and $vb(v) = vb(z) - epsilon vb(t)$, with the same small $epsilon$ for all $e$. If $g in G$ maps $e$ to $e'$, then the isometry of $g$ maps $ell$ to the line of $e'$ and permutes the functions $h_y$, $h_v$ accordingly. So it maps the points of $y$, $v$ to those of $g(y)$, $g(v)$, and the new set of points is invariant under $G$ with the right labels.

  _It is a realization of $P$._ For every facet $F$ of $P$ we give an affine function that vanishes on the points of $F$ and is positive at the others. If $F$ is none of the $Phi_y$, $Phi_v$, take $h_F$. If $F$ contains $e$, then it is one of the $G_i$ and $h_F$ vanishes on $ell$; if it does not meet $e$, then $h_F (vb(z)) > 0$, and $h_F$ is positive at $vb(y)$ and $vb(v)$ for small $epsilon$. For $Phi_y$ let $h'$ be the function near $h_y$ that vanishes on $rho_y$ and at $vb(y)$. For small $epsilon$ it is positive at all vertices of $Z$ outside
  $rho_y union {z_e}$ and at the new points of the other edges. On $ell$ it decreases in the direction $vb(t)$ and has its zero at $vb(y)$. So it is positive at $vb(v)$. The same argument works for $Phi_v$.
]

The proposition is new only if some element of $G$ exchanges $y$ and $v$; otherwise @p5-cor-orbit-simple applies to the orbit of $y$. The polar statement is on pairs of adjacent facets that are simplices, each with exactly one simple vertex, which is not in the other facet.

#example[
  Let $m >= 5$, and let $cal(M) != emptyset$ be a set of pairwise disjoint pairs ${i, j} subset {1, ..., m}$. Its stabilizer $G$ in $S_m$ permutes the pairs transitively. Replace the vertex $vb(e)_i + vb(e)_j$ of $hyp(m)$ by the two points $vb(e)_i + vb(e)_j plus.minus epsilon (vb(e)_i - vb(e)_j)$ for all ${i, j} in cal(M)$. For $0 < epsilon < 1$ this gives an elementary $(m - 1)$-polytope with $lambda = lambda(hyp(m)) + abs(cal(M))$, and $G$ acts on it by isometries. The transposition of $i$ and $j$ exchanges the two new points.

  To see this, choose one element $i$ of every pair ${i, j} in cal(M)$, and glue a simplex to the facet $T_i$, with $d = m - 1$ and $M = {T_i inter O_k : k != i, j}$. The vertex condition holds: the ridge $T_i inter O_j$ is not in $M$ and contains all vertices of $T_i$ except $i j$, and $i j$ lies in the $m = d + 1$ facets $T_i$, $T_j$ and $O_k$, $k != i, j$, so it is not simple. As the pairs are disjoint, one can do this for one pair after the other. Since $abs(M) = d - 1$, every gluing raises $lambda$ by $1$. Let $y$ be the new vertex, and write $v$ for $i j$.
  The facets of the result are: the $O_k$, together with both ends $y$, $v$ of every pair that does not contain $k$; the $T_k$ with $k$ in no pair; and for every pair the simplices ${i l : l != i, j} union {y}$ and ${j l : l != i, j} union {v}$. In the coordinates above, with $vb(y) = vb(e)_i + vb(e)_j + epsilon (vb(e)_i - vb(e)_j)$, the functions $x_k$ and $1 - x_k$ define the facets of the first two kinds. For ${i l : l != i, j} union {y}$ take
  $ -x_i + (1 + epsilon) / (1 - epsilon) x_j + sum_(k != i, j) x_k . $
  It vanishes at the $vb(e)_i + vb(e)_l$ and at $vb(y)$, and it is positive at all other vertices; at $vb(v)$ its value is $4 epsilon \/ (1 - epsilon)$. For the last kind exchange $i$ and $j$. So the points are the vertices of a realization of this polytope.
] <p5-ex-splitting>
