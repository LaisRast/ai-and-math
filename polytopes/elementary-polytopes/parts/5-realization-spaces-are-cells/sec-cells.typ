#import "notation.typ": *

= Realization spaces of elementary polytopes are cells <p5-sec-cells>

== From projective to affine classes <p5-sec-affine>

The realization space $RR(P) subset (bb(R)^d)^(f_0)$ is the set of the families $(vb(w)_x)_x$ of the vertices of the realizations of $P$.

#proposition[
  For every $d$-polytope $P$ there is a semialgebraic homeomorphism
  $ RR(P) tilde.equiv Aff(d) times Rpr(P) times bb(R)^(d + 1 - j(P)) . $
  If $P$ is regular, then $RR(P)$ is a smooth submanifold of $(bb(R)^d)^(f_0)$, and there is a diffeomorphism.
] <p5-prop-affine>

#proof[
  _The affine group._ Let $Phi_0 subset dots.c subset Phi_d = P$ be a complete flag of faces, and $v_k in Phi_k without Phi_(k - 1)$ with $Phi_(-1) = emptyset$. Then $v_0, ..., v_d$ are affinely independent in every realization. Let $RR_"b" (P)$ be the set of the realizations in which they are the points $0, vb(e)_1, ..., vb(e)_d$. Then $RR(P) tilde.equiv Aff(d) times RR_"b" (P)$, by rational maps.

  _The smooth structure._ Let $P$ be regular, so that $XX(P)$ is a submanifold by @p5-lem-slack (2). For every facet $F$ choose $d$ vertices along a complete flag of $F$. For $w in RR(P)$ let $H_F (w)$ be the form that is, up to the sign, the determinant with the vectors $(vb(w)_x, 1)$ of these $d$ vertices. It depends smoothly on $w$, also on a neighbourhood of $RR(P)$ in $(bb(R)^d)^(f_0)$. The cones over $P$ whose vectors all have a positive last coordinate form an open subset of $XX(P)$. On this set we consider the map to $Tor_P$ given by the last coordinates of the $vb(V)_x$ and
  the factors of the $H_F$ relative to the form $H_F (w)$ of the rescaled vectors. It is equivariant for the action of $Tor_P$ on itself by translations, so it is a submersion, and its fibre over $1$ is a submanifold. The projection $(V, H) |-> w$ maps this fibre onto $RR(P)$ and has the smooth inverse $w |-> ((w, 1), H(w))$. So $RR(P)$ is a submanifold of $(bb(R)^d)^(f_0)$.

  _Realizations and linear forms._ Let $Y$ be the set of the triples $(V, H, ell)$ of a cone over $P$ and a linear form $ell$ with $ell(vb(V)_x) > 0$ for all vertices $x$. The group $GL_(d + 1)(bb(R)) times Tor_P$ acts on $Y$, where the positive factors do not change $ell$. A realization modulo affine maps is the same as an element of $Y$ modulo this group: rescale the $vb(V)_x$ such that $ell(vb(V)_x) = 1$, and take $ell$ as last coordinate. The maps in both directions are induced
  by smooth maps, so for regular $P$ the smooth structures agree.

  By @p5-lem-slack (2) and @p5-lem-slice we can normalize $(V, H)$ to $sigma(psi)$ with $psi in Sl(P)$. What remains of the group is, for every $psi$, the group of the pairs $(g, (mu, kappa))$ with $(mu, kappa) in C_P$ and $g$ the linear map with $g vb(V)_x = mu_x^(-1) vb(V)_x$. So
  $ RR_"b" (P) tilde.equiv {(psi, ell) : psi in Sl(P), ell > 0 "on all vectors of" sigma(psi)} \/ C_P . $ <p5-eq-forms>
  Let $bb(R)^(d + 1) = W_1 plus.o dots.c plus.o W_j$ be the decomposition of @p5-lem-joins, and $ell_a$ the restriction of $ell$ to $W_a$. The group $C_P tilde.equiv pos^j$ multiplies $ell_1, ..., ell_j$ by independent positive factors. Put $vb(p)_a = sum_(x in I_a) vb(V)_x$. We normalize $ell_a (vb(p)_a) = 1$ for all $a$. So $RR_"b" (P)$ is the set of the $(psi, ell_1, ..., ell_j)$ with
  $ ell_a (vb(V)_x) > 0 "for" x in I_a quad "and" quad ell_a (vb(p)_a) = 1 . $

  _Coordinates for $ell_a$._ Let $r = dim W_a$. For $r = 1$ the factor is a point, $ell_a$ is determined by $ell_a (vb(p)_a) = 1$, and there is nothing to do. Let $r >= 2$. Choose a complete flag of faces of the $a$-th join factor and vertices $x_1, ..., x_(r - 1)$ of its facet along this flag, as above. Their vectors are linearly independent for every $psi$, and they span the hyperplane of this facet. The vector $vb(p)_a$ is in the interior of the cone of this factor in $W_a$. So $vb(V)_(x_1), ..., vb(V)_(x_(r - 1)), vb(p)_a$ is a basis of $W_a$. All these bases for $a = 1, ..., j$ together form a basis of $bb(R)^(d + 1)$. We replace the map $sigma$ by a multiple with a linear map that depends rationally on $psi$, such that this basis is constant.
  Then $xi = (ell_a (vb(V)_(x_1)), ..., ell_a (vb(V)_(x_(r - 1)))) in bb(R)^(r - 1)$ is a coordinate for $ell_a$, and for $y in I_a$
  $ ell_a (vb(V)_y) = alpha_y (xi) = vb(a)_y dot xi + b_y , $
  where $vb(a)_y$ and $b_y$ are rational functions of $psi$. Let $U_psi = {xi : alpha_y (xi) > 0 "for all" y in I_a}$. This is a non-empty open convex set, because the cone is pointed, and $sum_y alpha_y (xi) = ell_a (vb(p)_a) = 1$. So $0 < alpha_y < 1$ on $U_psi$; since the coordinates of $xi$ are among the $alpha_y$, the set $U_psi$ is a bounded open polytope.

  _The gradient map._ Consider on $U_psi$ the function $Phi(xi) = -sum_y log alpha_y (xi)$. Its gradient is $-sum_y vb(a)_y \/ alpha_y (xi)$ and its Hessian is $sum_y vb(a)_y vb(a)_y^top \/ alpha_y (xi)^2$. The $vb(a)_y$ span $bb(R)^(r - 1)$, since the coordinates of $xi$ are among the $alpha_y$. So the Hessian is positive definite, $Phi$ is strictly convex, and the gradient map is injective with invertible derivative. It is onto $bb(R)^(r - 1)$: for $eta in bb(R)^(r - 1)$ the function $Phi(xi) - eta dot xi$
  tends to infinity at the boundary of the bounded set $U_psi$, because all $alpha_y$ are smaller than $1$; so it has a minimum in $U_psi$, and there the gradient of $Phi$ is $eta$. So
  $ (psi, xi) |-> (psi, sum_y vb(a)_y (psi) \/ alpha_y (psi, xi)) $
  is a bijection from the set of the $(psi, xi)$ with $xi in U_psi$ to $Sl(P) times bb(R)^(r - 1)$. It is semialgebraic, and it is a homeomorphism, and a diffeomorphism if $Sl(P)$ is a manifold, by the implicit function theorem: the $vb(a)_y$ and $b_y$ depend rationally on $psi$, so the map is as smooth in $psi$ as in $xi$, and its derivative with respect to $xi$ is invertible. (If $Sl(P)$ is not a manifold, one uses that these functions extend to a neighbourhood of $Sl(P)$ in the space of matrices.) We do this for $a = 1, ..., j$ and obtain $sum_a (dim W_a - 1) = d + 1 - j$ further coordinates.
]

== The main theorem <p5-sec-main>

#lemma[
  Let $Q$ be a polytope and $e$ a new point. Then $Rpr(e * Q) tilde.equiv Rpr(Q)$, and this is a diffeomorphism if $Q$ is regular. Moreover $lambda(e * Q) = lambda(Q)$ and $j(e * Q) = j(Q) + 1$.
] <p5-lem-pyramid-space>

#proof[
  A slack matrix of $e * Q$ is a slack matrix of $Q$ with one more row and one more column, for the apex and the base, which have their only non-zero entry in common. This edge of the graph $NI$ is a component of it and belongs to every spanning forest. So $Sl(e * Q) tilde.equiv Sl(Q)$. The numbers of vertices, of facets and the dimension grow by $1$.
]

#theorem(name: [for $d = 3$ known, see [RG96, Thm 13.3.3]])[
  Let $P$ be an elementary $d$-polytope, $d >= 3$. Then $Rpr(P)$ is diffeomorphic to $bb(R)^N$ with $N = lambda(P) - d - 1 + j(P)$, and $RR(P)$ is diffeomorphic to $Aff(d) times bb(R)^(lambda(P))$.
] <p5-thm-cells>

#proof[
  The second statement follows from the first one and @p5-prop-affine, because $N + d + 1 - j(P) = lambda(P)$. For the first statement we show that $Rpr(P)$ is diffeomorphic to $bb(R)^n$ for some $n$, and then determine $n$.

  _$d = 3$._ By @p5-sec-steps removal moves lead from $P$ to the tetrahedron, for which $Rpr$ is a point. Use @p5-cor-move for each of them.

  _$d >= 4$._ By @p4-thm-decomposition $P$ is obtained from elements of $BB_d$ by gluing, and all intermediate polytopes are elementary. By @p5-thm-product it is enough to consider the elements of $BB_d$, and by @p5-lem-pyramid-space it is enough to consider the $3$-polytopes $K$, for which the statement is proved, and the hypersimplices $hyp(m)$, $m >= 5$. By @p5-lem-moves-hyp removal moves lead from $hyp(m)$ to the simplex, and we use @p5-cor-move again.

  _The number $n$._ Let $N(P) = lambda(P) - d - 1 + j(P)$. For the simplex $n = 0 = N(P)$. We show that the equality $n = N$ is inherited by gluings and by the operations that were used. For a section with the pieces $Q_1$, $Q_2$ the count of vertices and facets gives $lambda(P) = lambda(Q_1) + lambda(Q_2) + d - m$, which is @p5-eq-lambda-additive. So
  $ N(Q_1) + N(Q_2) + e &= lambda(Q_1) + lambda(Q_2) - 2 d - 2 + j(Q_1) + j(Q_2) + e \ &= lambda(Q_1) + lambda(Q_2) - 1 - m + j(P) = N(P) . $
  In particular the equality passes from $P'$ to $P$ for a removal move of type I. The numbers $lambda$ and $j$ are invariant under polarity, so it also does for type II. For pyramids use @p5-lem-pyramid-space.
]

A second proof uses only @p5-thm-reduction below and @p5-cor-move. The theorem does not characterize the elementary polytopes: other polytopes can also have a cell as realization space modulo affine maps.

#example(name: "the product of two triangles")[
  Let $P$ be the product of two triangles. It has $9$ vertices $i k$, $1 <= i, k <= 3$, and $6$ facets $A_1, A_2, A_3, B_1, B_2, B_3$, where $i k in.not A_l$ if and only if $l = i$, and $i k in.not B_l$ if and only if $l = k$. It is not elementary: $g_2(P) = 1$. _It is projectively unique._ Let $psi$ be a slack matrix. Its rank is $5$, so there is a relation $sum_l s_l psi_(x, A_l) + sum_l t_l psi_(x, B_l) = 0$ with constants that are not all zero. In the row of $i k$ it says $s_i psi_(i k, A_i) + t_k psi_(i k, B_k) = 0$. Both entries are positive.
  So all $s_i$ have one sign and all $t_k$ have the other one, and none is zero. Rescale the columns by the $abs(s_l)$ and the $abs(t_l)$. Then the two non-zero entries of every row are equal, and after rescaling the rows they are $1$. So $Rpr(P)$ is a point. The graph $NI$ is connected, so $j(P) = 1$, and @p5-prop-affine gives $RR(P) tilde.equiv Aff(4) times bb(R)^4$, while $lambda(P) = 5$.
] <p5-ex-two-triangles>

#remark[
  _Comparison with Part I._ By @p5-thm-cells $dim RR(P) = d (d + 1) + lambda(P) = f_0 + f_(d - 1) + (d + 1)(d - 2)$. By @p1-thm-elem this dimension is $d (f_0 + f_(d - 1)) - f_(0, d - 1)$, where $f_(0, d - 1)$ is the number of the incident pairs of a vertex and a facet. So every elementary $d$-polytope, $d >= 3$, satisfies
  $ f_(0, d - 1) = (d - 1)(f_0 + f_(d - 1)) - (d + 1)(d - 2) , $
  which is @p4-eq-incidences.
  For $d = 4$ the dimension of $RR(P)$ is $f_0 + f_3 + 10$, and for $P$ not a pyramid $N = f_0 + f_3 - 14$, as in @p1-cor-intro-proj. For the hypersimplex $hyp(m)$, $d = m - 1 >= 4$, we have $lambda = binom(m, 2)$ and $N = binom(m, 2) - m + 1 = binom(m - 1, 2)$, as in @p1-ex-hypersimplex.
] <p5-rem-comparison>

== Isotopy, centered realizations, and realizations without labels <p5-sec-isotopy>

#corollary[
  Let $P$ be an elementary $d$-polytope, $d >= 3$.
  + $RR(P)$ has exactly two components, which are exchanged by reflections, and it is homotopy equivalent to the orthogonal group $O(d)$. Two realizations of $P$ with the same orientation are joined by a smooth path in $RR(P)$, that is, by an isotopy through realizations of $P$.
  + The centered realization space of [RSZ20], the set of the realizations with the origin in the interior, is diffeomorphic to $GL_d (bb(R)) times bb(R)^(lambda(P) + d)$.
  + The space $RR(P) \/ Aut(P)$ of the realizations of $P$ without labels is connected if and only if some automorphism of the face lattice of $P$ reverses the orientation of the boundary sphere. Otherwise it has two components.
] <p5-cor-isotopy>

#proof[
  (1) follows from @p5-thm-cells, since $Aff(d)$ has two components and is homotopy equivalent to $O(d)$.

  (2) Let $RR_"b" (P) tilde.equiv bb(R)^lambda$ be as in the proof of @p5-prop-affine. A realization is a pair $(alpha, vb(y)) in Aff(d) times RR_"b" (P)$; let $P_(vb(y))$ be the polytope of $vb(y)$. The origin is in the interior of $alpha(P_(vb(y)))$ if and only if $alpha(vb(o)) = 0$ for a point $vb(o)$ in the interior of $P_(vb(y))$, and $vb(o)$ is unique. For given $vb(o)$ the affine maps with $alpha(vb(o)) = 0$ correspond to $GL_d (bb(R))$. So the space is diffeomorphic to
  $GL_d (bb(R)) times {(vb(y), vb(o)) : vb(o) in "int" P_(vb(y))}$. The set $"int" P_(vb(y))$ is a bounded open polytope, given by one affine function for each facet, and these functions depend smoothly on $vb(y)$. The gradient map in the proof of @p5-prop-affine applies to them, because that argument used only that the open polytope is bounded, so that the functions are bounded on it. So the second factor is
  diffeomorphic to $bb(R)^lambda times bb(R)^d$.

  (3) The sign of the orientation of $(v_0, ..., v_d)$ distinguishes the two components of $RR(P)$. Fix an orientation of the boundary sphere of $P$, regarded as an abstract cell complex. Every realization gives a homeomorphism of this sphere to the boundary of a polytope in $bb(R)^d$, which preserves or reverses the orientation; this sign is constant on the components, and reflections change it, so it distinguishes them. Relabelling by the automorphism $g$ composes this homeomorphism with $g$. So $g$ exchanges the two components if and only if it reverses the orientation of the boundary sphere.
]
