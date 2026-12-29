#import "notation.typ": *

= Gluing along simplex facets <p4-sec-gluing>

== The gluing theorem <p4-sec-gluing-theorem>

We describe the inverse of the cut. For $d = 4$ this is @p2-thm-gluing. The proof given here is written for all $d >= 3$.

#definition(name: [gluing; for $d = 4$ @p2-def-gluing])[
  Let $d >= 3$, and let $Q_1$, $Q_2$ be $d$-polytopes with simplex facets $T_1$, $T_2$. Let $beta : vert T_1 -> vert T_2$ be a bijection and $M$ a set of ridges of $Q_1$ in $T_1$. For a facet $tau$ of the simplex $T_1$ let $G_1^tau$ be the facet of $Q_1$ other than $T_1$ that contains $tau$, and $G_2^tau$ the
  facet of $Q_2$ other than $T_2$ that contains $beta(tau)$. Identify the vertices of $T_1$ and $T_2$ by $beta$. The _gluing_
  $ Gamma(Q_1, T_1, Q_2, T_2, beta, M) $
  is the following set of vertex sets, called facets, on $vert Q_1 union vert Q_2$: the facets of $Q_1$ and $Q_2$ other than $T_1$, $T_2$ and the $G_k^tau$ with $tau in M$, and the unions $G_1^tau union G_2^tau$ for $tau in M$.

  The _vertex condition_ is: there is no vertex $p$ of $T_1$ such that all $d - 1$ facets of $T_1$ that contain $p$ are in $M$, $p$ is simple in $Q_1$, and $beta(p)$ is simple in $Q_2$.
] <p4-def-gluing>

The vertex condition always holds for $abs(M) <= d - 2$. If it fails at $p$, then the incidence structure has a "vertex" $p$ in only $d - 1$ facets. For example, let $Q_1$, $Q_2$ be simplices and let $M$ consist of the $d - 1$ ridges at $p$. The $d - 1$ unions and the two other facets are $d + 1$ sets, as in a simplex, in which $p$ is not a vertex but a point of the edge that joins the two remaining vertices.

#theorem(name: "gluing theorem")[
  Let $d >= 3$.
  + Let $Sigma$ be a section of a $d$-polytope $P$ with the pieces $Q_1$, $Q_2$ and the set $M$ of @p4-prop-cut. Then the facets of $P$ form the gluing $Gamma(Q_1, conv Sigma, Q_2, conv Sigma, op("id"), M)$, and the vertex condition holds.
  + Let $Q_1$, $T_1$, $Q_2$, $T_2$, $beta$, $M$ be as in @p4-def-gluing, and let the vertex condition hold. Then there is a $d$-polytope $P$ whose facets form the gluing. In it the set $Sigma$ of the $d$ identified vertices is a section, its set of ridges that are not faces of $P$ is $M$, and the pieces are projective images of the given realizations of $Q_1$ and $Q_2$.
  + A gluing of $Q_1$ and $Q_2$ with the vertex condition is elementary if and only if $Q_1$ and $Q_2$ are elementary.
] <p4-thm-gluing>

By (1) and (2) the sentences "$P$ has a section with the pieces $Q_1$, $Q_2$" and "$P$ is a gluing of $Q_1$ and $Q_2$ with the vertex condition" mean the same.

#proof(title: [Proof of (1) and (3)])[
  Let $Sigma$ be a section. By @p4-prop-cut (1) the facets of $Q_k$ other than $conv Sigma$ are the sets $G inter Q_k$ for the facets $G$ of $P$ with a vertex on side $k$. No facet of $P$ lies in $aff Sigma$. If $G$ is not cut, then it is a facet of one piece. If $G$ is the cut facet of $tau in M$, then $G inter Q_1$ and $G inter Q_2$ are the facets
  $G_1^tau$ and $G_2^tau$, because they contain $tau$ and are not $conv Sigma$. This is the gluing. Suppose that the vertex condition fails at $p$. Let $G$ be a facet of $P$ that contains $p$. It has a vertex on a side $k$, and $G inter Q_k$ is a facet of $Q_k$ that contains $p$ and is not $conv Sigma$. Since $p$ is simple in $Q_k$, the facets of $Q_k$ at $p$ are
  $conv Sigma$ and the $d - 1$ facets $G_k^tau$ with $p in tau$. So $G inter Q_k = G_k^tau$ with $tau in M$, and $G$ is the cut facet of $tau$. So $p$ lies in at most $d - 1$ facets of $P$, which is impossible for a vertex.

  Statement (3) follows from (2) and @p4-prop-additive; projective transformations do not change the type.
]

#example[
  Let $P$ be the prism over a $(d-1)$-simplex, with the vertices $a_i$, $b_i$ and the edges $a_i b_i$, $1 <= i <= d$. For $1 <= i <= d - 1$ the set $Sigma_i = {a_1, ..., a_i, b_(i + 1), ..., b_d}$ is a section: if one omits $a_j$ or $b_j$, the other elements lie in the facet of $P$ that does not contain $a_j$ and $b_j$, and no facet contains $Sigma_i$. Here some elements of $Sigma_i$ are related but not adjacent. Cutting along $Sigma_1, ..., Sigma_(d-1)$ gives the $d$ simplices
  $conv{a_1, ..., a_i, b_i, ..., b_d}$. So the prism is an iterated gluing of $d$ simplices, and its quadrilaterals arise from triangles of the pieces.
] <p4-ex-prism>

The proof of (2) takes the rest of this subsection. We first put a polytope with a simplex facet into a standard position. Let $Delta = {xi in bb(R)^d : xi_i >= 0, sum_i xi_i = 1}$ be the standard $(d-1)$-simplex. We work in the $d$-dimensional affine space
$ A = {(xi, t) in bb(R)^d times bb(R) : sum_i xi_i = 1} $
and call the direction $(vb(0), 1)$ _vertical_. The sets ${xi_i = 0} subset A$ are the _walls_. We write $Delta$ also for $Delta times {0}$, and $W_p$ for the cone spanned by $Delta - p$, $p in vert Delta$; it is pointed.

*Tent form.* _Let $Q$ be a $d$-polytope with a simplex facet $T$ that is not a simplex. Then a projective transformation maps $Q$ to a polytope in $A$ of the form ${(xi, t) : xi in Delta, 0 <= t <= t^+ (xi)}$ with a concave function $t^+ >= 0$ on $Delta$ that is positive in the relative interior of $Delta$. It maps $T$
to $Delta$, with any prescribed order of the vertices, and the facets of $Q$ that share a ridge with $T$ into the walls._

Let $H_T$ be a linear form on $bb(R)^(d+1)$ that defines the facet $T$ of $Q$, and let $H_1, ..., H_d$ be the forms of the $d$ facets of $Q$ that share a ridge with $T$, all non-negative on $Q$. On the points of $T$ the form $H_i$ vanishes exactly on one facet $tau_i$ of the simplex $T$. So on the $d$-dimensional span of $T$ the forms $H_i$ are positive multiples of the barycentric coordinates of $T$, and they are linearly independent there. We claim that
$ell = H_1 + ... + H_d$ is positive on $Q$. If $ell(vb(q)) = 0$ for a point $vb(q)$ of $Q$, then all $H_i (vb(q))$ vanish, so $vb(q) in.not T$ and $H_T (vb(q)) > 0$. The set ${H_T >= 0, H_1 >= 0, ..., H_d >= 0}$ is then the cone over the simplex $conv(T union {vb(q)})$. So $Q = conv(T union {vb(q)})$ is a simplex, against the assumption.
The common kernel of $H_1, ..., H_d$ is a line on which $H_T$ is not zero, since $H_1, ..., H_d$ are independent on ${H_T = 0}$. So $(H_1, ..., H_d, H_T)$ is a linear isomorphism, and $(xi, t) = (H_1, ..., H_d, H_T) \/ ell$ is a projective transformation that is defined on $Q$. The image lies in ${xi in Delta, t >= 0}$; it is convex and contains $Delta$, so it has the form given above. A point in the relative interior of $T$ lies in no other facet of $Q$;
so $t^+ > 0$ in the relative interior of $Delta$. This proves the claim. The reflection $t |-> -t$ gives a _tent form below_ $Delta$. 

*Simple vertices in tent form.* _Let $Q$ be in tent form and $p in vert Delta$. Then $p$ is simple in $Q$ if and only if $(p, epsilon) in Q$ for some $epsilon > 0$._ If $p$ is simple, then its facets are $T$ and the $d - 1$ facets in the walls through $p$. So near $p$ the polytope $Q$ is given by $t >= 0$ and $xi_i >= 0$ for these walls, and it
contains $(p, epsilon)$. Conversely the cone spanned by $Q - p$ is contained in $W_p times [0, infinity)$ and contains $W_p times {0}$. If it contains the vertical direction, it is equal to $W_p times [0, infinity)$, which has $d$ facets; so $p$ is simple.

*Union of tents.* _Let $Q$ be a set of the form ${xi in Delta, 0 <= t <= t^+ (xi)}$ with $t^+ >= 0$ concave, and $Omega$ a compact convex set with $Delta subset Omega subset Delta times (-infinity, 0]$. Then $Q union Omega$ is convex._ Indeed $Omega = {xi in Delta, -t^- (xi) <= t <= 0}$ with a concave function $t^- >= 0$, and the union is ${-t^- <= t <= t^+}$.

*Choice of a point.* Suppose that $m = abs(M) <= d - 1$. We regard $M$ as a set of facets $tau_i = Delta inter {xi_i = 0}$ of $Delta$. The intersection $T_M$ of the facets in $M$ is a non-empty face of $Delta$, with $T_emptyset = Delta$, and the facets of $Delta$ that contain $T_M$ are those in $M$. We choose a point $xi^0$ in the relative interior of $T_M$. So
$ xi^0_i = 0 "if" tau_i in M, quad quad xi^0_i > 0 "if" tau_i in.not M . $ <p4-eq-choice>
We also use the projective transformation
$ psi(xi, t) = 1/(1 - t) thin (xi - t xi^0, t) = lambda (xi, 0) + (1 - lambda)(xi^0, -1), quad lambda = 1/(1 - t), $ <p4-eq-psi>
of the points of $A$ with $t <= 0$. The second form shows that the image of $Delta times (-infinity, 0]$ is contained in the simplex $conv(Delta union {o'})$ with $o' = (xi^0, -1)$. The map $psi$ fixes the points with $t = 0$. The points $(xi, t)$ of the wall ${xi_i = 0}$ are mapped into the hyperplane
$ xi_i + xi^0_i t = 0 , $ <p4-eq-tilted>
the hyperplane spanned by $tau_i$ and $o'$; and the points with $xi_i >= 0$ are mapped to points where the left hand side is non-negative. For $tau_i in M$ this is the wall itself.

#proof(title: [Proof of @p4-thm-gluing (2)])[
  The case distinction has the following reason. A simplex has no tent form, because its facets at $T$ other than $T$ meet in a point. The position of this point, $(xi^0, plus.minus 1)$, is a free parameter. For $m = d$ there is no admissible position in $A$, and the point is moved to infinity in the vertical direction (case 3).

  In each case we construct a polytope $P$ that is cut by the hyperplane $t = 0$ into projective images of $Q_1$ and $Q_2$ with the common facet $Delta$, such that corresponding vertices of $T_1$ and $T_2$ are mapped to the same vertex of $Delta$, and we show:

  #block(inset: (left: 1em))[
    (a) for $tau_i in M$ the images of $G_1^(tau_i)$ and $G_2^(tau_i)$ lie in a common supporting hyperplane of $P$; \
    (b) for $tau_i in.not M$ the image of $G_1^(tau_i)$ and the image of $G_2^(tau_i)$ are facets of $P$; \
    (c) the points of $vert Delta$ are vertices of $P$.
  ]

  This is enough. The relative interior of $Delta$ lies in the interior of $P$, because $P$ contains on both sides a $d$-polytope with the facet $Delta$. So no facet of $P$ contains $vert Delta$, and by (a) and (b) every $d - 1$ elements of $vert Delta$ lie in a facet. So $vert Delta$ is a section of $P$ by (c), and its pieces are the images of $Q_1$ and $Q_2$. For $tau_i in M$ the supporting hyperplane of (a) contains
  $(d-1)$-polytopes on both sides of $tau_i$; so $tau_i$ meets the relative interior of a facet and is not a face of $P$. For $tau_i in.not M$ the two facets in (b) are different, since the first is not contained in ${t <= 0}$ and the second is, and their intersection contains $tau_i$ and lies in ${t = 0}$; so $tau_i$ is a face. So the set of ridges of $Delta$ that are not faces of $P$ is $M$, and by (1) the facets of $P$ form the gluing.

  _Case 1: neither $Q_1$ nor $Q_2$ is a simplex._ Take $Q_1$ in tent form above $Delta$ and $Q_2$ in tent form below $Delta$. If $m = d$, let $Omega = Q_2$. If $m <= d - 1$, let $Omega = psi(Q_2)$ with $xi^0$ as in @p4-eq-choice. In both cases $Delta subset Omega subset Delta times (-infinity, 0]$, so $P = Q_1 union Omega$ is convex, hence a polytope.

  (a) For $tau_i in M$ both images lie in the wall ${xi_i = 0}$, by @p4-eq-tilted and @p4-eq-choice, and $P subset Delta times bb(R)$.

  (b) Let $tau_i in.not M$, so $m <= d - 1$ and $xi^0_i > 0$. The left hand side of @p4-eq-tilted is non-negative on $Omega$ and vanishes on $psi(G_2^(tau_i))$. On $Q_1$ it is non-negative too, since $xi_i >= 0$ and $t >= 0$, and because of $xi^0_i > 0$ it vanishes there only where $xi_i = t = 0$, that is, on $tau_i$. So $psi(G_2^(tau_i))$ is a facet of $P$. The wall ${xi_i = 0}$ supports $P$ and contains $G_1^(tau_i)$. It meets $Omega$ only in points with $t = 0$, because
  $Omega subset conv(Delta union {o'})$ and $xi^0_i > 0$. So $G_1^(tau_i)$ is a facet of $P$.

  (c) Suppose that $p in vert Delta$ is not a vertex of $P$. Then $p$ is a relative interior point of a segment in $P$. Since $P subset Delta times bb(R)$ and $W_p$ is pointed, the segment is vertical, so $(p, epsilon) in Q_1$ and $(p, -epsilon) in Omega$ for some $epsilon > 0$. By the first, $p$ is simple in $Q_1$. If $m = d$, then $(p, -epsilon) in Q_2$, so $p$ is simple in $Q_2$, and all facets of $Delta$ are in $M$: the vertex condition fails. If
  $m <= d - 1$, then $(p, -epsilon)$ is a convex combination of the points of $vert Delta$ and of $o'$ in which $o'$ has the coefficient $epsilon > 0$. So the vertex $p$ of $Delta$ is a convex combination of points of $Delta$ in which $xi^0$ has a positive coefficient. Hence $xi^0 = p$, that is, $T_M = {p}$, and $M$ is the set of the $d - 1$ facets of $Delta$ that contain $p$. For $xi^0 = p$ we have
  $psi(p, t) = (p, t \/ (1 - t))$. So $Q_2$ contains a point $(p, -epsilon')$ with $epsilon' > 0$, and $p$ is simple in $Q_2$: the vertex condition fails.

  _Case 2: exactly one of $Q_1$, $Q_2$ is a simplex, and $m <= d - 1$._ By symmetry let $Q_1$ be the simplex. Take $Q_2$ in tent form below $Delta$. Any two $d$-simplices are affinely equivalent, with any prescribed bijection of the vertices; so $Q_1$ has the projective image $Q'_1 = conv(Delta union {(xi^0, 1)})$ with any prescribed order of the vertices of $T_1$. The set $P = Q'_1 union Q_2$ is convex. The facet of $Q'_1$ at $tau_i$ lies in the hyperplane $xi_i - xi^0_i t = 0$.
  For $tau_i in M$ this is the wall, and (a) holds. For $tau_i in.not M$ the function $xi_i - xi^0_i t$ is non-negative on $Q'_1$ and on $Q_2$, where $t <= 0$, and the wall ${xi_i = 0}$ meets $Q'_1$ only in $tau_i$. This gives (b). For (c) suppose again that $(p, -epsilon) in Q_2$ and $(p, epsilon) in Q'_1$. Then $p$ is simple in $Q_2$, and as in case 1 the second gives
  $xi^0 = p$. So $M$ is the set of the facets of $Delta$ that contain $p$. Every vertex of a simplex is simple; so the vertex condition fails.

  _Case 3: $Q_1$ is a simplex, $Q_2$ is not, and $m = d$._ Take $Q_2$ in tent form below $Delta$, $Q_2 = {xi in Delta, -t^- (xi) <= t <= 0}$, and a number $t_0 > max t^-$. Let $o'' = (vb(0), 1) in bb(R)^d times bb(R)$ and let $C$ be the convex cone generated by $Q_2$ and $o''$. The linear form $zeta(xi, t) = t + t_0 sum_i xi_i$ is positive on $Q_2$ and at $o''$. So
  $P = C inter {zeta = 1}$ is a polytope of dimension $d$, the convex hull of $o''$ and of the projective image $phi(Q_2)$, $phi(xi, t) = (xi, t) \/ (t + t_0)$. We identify $Delta$ with $phi(Delta)$. An element of $C$ has the form $c dot (xi, t) + s o'' = (c xi, c t + s)$ with $(xi, t) in Q_2$ and $c, s >= 0$. If $c t + s <= 0$, then it is a multiple of an element of $Q_2$ or zero, because $t <= t + s\/c <= 0$ for $c > 0$; if
  $c t + s >= 0$, then it is in the cone generated by $Delta$ and $o''$. So the hyperplane $t = 0$ cuts $P$ into $phi(Q_2)$ and the simplex $conv(phi(Delta) union {o''})$. The forms $xi_i$ are non-negative on $C$ and vanish at $o''$ and on $G_2^(tau_i)$. This gives (a), and (b) is empty. For (c) suppose that $phi(p)$, $p in vert Delta$, is a relative interior point of a segment in $P$. The $d - 1$ forms $xi_i$ with $p in tau_i$ are non-negative on the
  segment and vanish at $phi(p)$, so they vanish on the segment. So the segment lies in the plane spanned by $(p, 0)$ and $o''$, and it contains a point with $t < 0$. This point is in $phi(Q_2)$ and a positive multiple of a point $(p, -epsilon) in Q_2$ with $epsilon > 0$. So $p$ is simple in $Q_2$, and it is simple in the simplex $Q_1$. Since all facets of $Delta$ are in $M$, the vertex condition fails.

  _Case 4: $Q_1$ and $Q_2$ are simplices._ All vertices are simple, and any $d - 1$ facets of $Delta$ are the facets that contain a certain vertex. So the vertex condition says that $m <= d - 2$, and $T_M$ is not a vertex. Let $P = conv(Delta union {(xi^0, 1), (xi^0, -1)})$. It is the union of the two simplices. For (a) and (b) argue as in case 2 on both sides, with the hyperplanes $xi_i minus.plus xi^0_i t = 0$. For (c), if
  $(p, epsilon) in P$ with $epsilon > 0$, then $xi^0 = p$ as in case 1, which is excluded.
]

== Pyramids and joins <p4-sec-pyramids>

#lemma[
  Let $Q$ be a polytope of dimension $n >= 3$ and $e$ a new point.
  + $g_2(e * Q) = g_2(Q)$. So $e * Q$ is elementary if and only if $Q$ is.
  + The sections of $e * Q$ are the sets ${e} union Sigma$ for the sections $Sigma$ of $Q$. So $e * Q$ has a section if and only if $Q$ has one.
] <p4-lem-pyramid>

#proof[
  (1) The $2$-faces of $e * Q$ are those of $Q$ and triangles $e * k$ over the edges $k$ of $Q$. So $bars(e * Q) = bars(Q) + f_0 (Q)$, and
  $ g_2(e * Q) &= bars(Q) + f_0(Q) - (n + 1)(f_0(Q) + 1) + binom(n + 2, 2) \
    &= bars(Q) - n f_0(Q) + binom(n + 1, 2) = g_2(Q) . $

  (2) We use @p4-prop-separators. Let $S$ be a set of $n + 1$ vertices of $e * Q$. Since $e$ is adjacent to all other vertices, the graph of $e * Q$ without $S$ is connected if $e in.not S$. If $e in S$, then this graph is the graph of $Q$ without the $n$ vertices of $S without {e}$.
]

#remark[
  More generally, let $P * Q$ be the join of two polytopes, of dimension $dim P + dim Q + 1$. Its $2$-faces are those of $P$ and $Q$ and triangles, and every vertex of $P$ is adjacent to every vertex of $Q$. So $bars(P * Q) = bars(P) + bars(Q) + f_0(P) f_0(Q)$, and with @p4-eq-g2 one obtains
  $ g_2(P * Q) = g_2(P) + g_1(P) g_1(Q) + g_2(Q) . $
  So a join $P * Q$ is elementary if and only if $P$ and $Q$ are elementary and one of them is a simplex. An elementary join is therefore a simplex or an iterated pyramid.
] <p4-rem-joins>
