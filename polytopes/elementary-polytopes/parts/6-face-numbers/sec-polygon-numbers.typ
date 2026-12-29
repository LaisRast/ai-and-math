#import "notation.typ": *
#import "fig-polygons.typ": fig-polygons

= Gluings and polygon numbers in all dimensions <p6-sec-polygon-numbers>

From now on $P$ is a $d$-polytope, $d >= 3$. It is elementary if $g_2 (P) = f_1 + sum_R (f_0 (R) - 3) - d f_0 + binom(d + 1, 2)$ is zero, where the sum is over the $2$-faces $R$. Every $3$-polytope is elementary. We call polytopes of dimension at most $2$ elementary, too. A vertex of $P$ is _simple_ if it lies in exactly $d$ facets. The faces of an elementary polytope are elementary, and so is its polar (@p4-cor-faces, @p4-thm-polar). We write $cl(X)$ for the smallest face of $P$ that contains the set $X$ of vertices; it is $P$ if $X$ lies in no facet. We identify a face with the set of its vertices where this is convenient.

== Sections in dimension $d$ <p6-sec-sections-d>

Sections, pieces and gluings for all $d$ are defined in Part IV (@p4-def-section, @p4-prop-cut, @p4-def-gluing). A section $Sigma$ of $P$ has $d$ elements. The hyperplane $aff Sigma$ meets $P$ in the simplex $conv Sigma$ and cuts $P$ into two pieces $Q_1$, $Q_2$ with the common facet $conv Sigma$. A ridge of $conv Sigma$ that is not a face of $P$ is called _merged_, because the two facets of $Q_1$ and $Q_2$ that contain it, other than $conv Sigma$, are the two parts of one facet of $P$. The polytope $P$ is elementary if and only if both pieces are (@p4-thm-gluing).

By the decomposition theorem @p4-thm-decomposition the elementary $d$-polytopes, $d >= 4$, are the polytopes that can be obtained by repeated gluing from the following _blocks_ (@p4-def-blocks): the simplex, the iterated pyramids $pyr^(d - 3)(K)$ over the $3$-polytopes $K$ without triangular section other than the tetrahedron, and the iterated pyramids $pyr^(d - m + 1)(hs(m))$, $5 <= m <= d + 1$. A $3$-polytope $K$ that is not a tetrahedron has no triangular section if and only if its graph is $4$-connected (@p4-cor-no-section (1)); then all its vertices have degree at least $4$. We write $i j$ for the vertex $vb(e)_i + vb(e)_j$ of the hypersimplex $hs(m)$, a polytope of dimension $m - 1$. For $m >= 5$ its facets are the simplices $T_i = {i j : j != i}$ and the copies $O_i = {j k : j, k != i}$ of $hs(m - 1)$; $hs(4)$ is the octahedron.

If $P$ is cut along sections until all pieces are blocks, all sections that are used are sections of $P$. We call them _seams_. The blocks and the seams are the nodes and the edges of a tree, in which a seam joins the two blocks that contain it as a facet, and the cuts can be made in any order (@p4-lem-sections-of-pieces, @p4-lem-tree).

*Lost faces.* Let $Sigma$ be a section of $P$ with the pieces $Q_1$, $Q_2$. We call a non-empty set $sigma subset Sigma$ _lost_ if $conv sigma$ is not a face of $P$. So $Sigma$ is lost, and one-element sets are not. The other subsets, and the empty set, are _retained_. Let
$ Lambda(Sigma) = {D subset Sigma : Sigma without D "is lost"} , $
and let $lambda_j (Sigma)$ be the number of the elements of $Lambda(Sigma)$ with $j$ elements. For example $lambda_0 (Sigma) = 1$, and $lambda_1 (Sigma)$ is the number $m(Sigma)$ of the ridges of $conv Sigma$ that are not faces of $P$, that is, of the merged ridges.

#lemma[
  + $Lambda(Sigma)$ is a simplicial complex, and its elements have at most $d - 2$ elements.
  + If $sigma != Sigma$ is lost, then $hat(sigma) = cl(sigma)$ is a face of dimension $abs(sigma)$ with vertices strictly on both sides of $aff Sigma$, and $hat(sigma) inter aff Sigma = conv sigma$. Every proper face of $P$ with vertices strictly on both sides is $hat(sigma)$ for exactly one lost set $sigma$. The sets $hat(sigma) inter Q_i$, $i = 1, 2$, are faces of $Q_i$ of dimension $abs(sigma)$.
  + If $sigma != Sigma$ is lost, then $P \/ hat(sigma)$, $Q_1 \/ conv sigma$ and $Q_2 \/ conv sigma$ are simplices.
] <p6-lem-lost>

#proof[
  (1) If $conv sigma$ is a face of $P$, then so is $conv sigma'$ for every $sigma' subset sigma$, because $conv sigma$ is a simplex. The one-element subsets of $Sigma$ are not lost, so $Sigma without D$ has at least two elements for $D in Lambda(Sigma)$.

  (2) The first statement is @p4-lem-section (3). Let $Theta$ be a proper face with vertices strictly on both sides. Then $Theta inter aff Sigma = conv sigma$ for a non-empty $sigma subset Sigma$, and the relative interior of $conv sigma$ lies in that of $Theta$ @p4-lem-section (2), (4). So $Theta = cl(sigma)$, and $sigma$ is lost. The last statement is @p4-prop-cut (1).

  (3) Let $vb(z)$ be a point in the relative interior of $conv sigma$, and let $L$ be the direction space of $aff hat(sigma)$. By (2) $vb(z)$ is in the relative interior of $hat(sigma)$. So near $vb(z)$ the polytope $P$ is the preimage of a pointed cone $Gamma$ in $bb(R)^d \/ L$, and $Gamma$ is a cone over $P \/ hat(sigma)$. The intersection of $L$ with the direction space of $aff Sigma$ is that of $aff sigma$, and its dimension is smaller by one than $dim L$. So $aff Sigma$ is mapped onto $bb(R)^d \/ L$. Hence, near $vb(z)$, the simplex $conv Sigma = P inter aff Sigma$ is the
  preimage of $Gamma$ in $aff Sigma$, and $Gamma$ is also a cone over $conv Sigma \/ conv sigma$. So $P \/ hat(sigma)$ is a simplex, of dimension $d - 1 - abs(sigma)$, and exactly $d - abs(sigma)$ facets of $P$ contain $hat(sigma)$. These are the facets of $P$ that contain $sigma$. By @p4-prop-cut (1) the facets of $Q_i$ that contain $sigma$ are $conv Sigma$ and the parts of these facets. Their number is $d - abs(sigma) + 1$, and $dim(Q_i \/ conv sigma) = d - abs(sigma)$. So $Q_i \/ conv sigma$ is a simplex.
]

== The $f$-vector of a gluing <p6-sec-f-vector-gluing>

Let $g'_k (P) = f_k (P) - binom(d + 1, k + 1)$, the difference to the simplex, and $lambda_(d - 1)(Sigma) = lambda_d (Sigma) = 0$.

#proposition[
  Let $Sigma$ be a section of a $d$-polytope $P$ with the pieces $Q_1$, $Q_2$. For $0 <= k <= d - 1$,
  $ g'_k (P) = g'_k (Q_1) + g'_k (Q_2) + binom(d, k) lambda_0 (Sigma) - lambda_(d - 1 - k)(Sigma) - lambda_(d - k)(Sigma) . $
] <p6-prop-f-gluing>

#proof[
  By @p4-prop-cut (1) a $k$-face of $P$ that does not lie in $aff Sigma$ gives a $k$-face of one piece, or of both if it has vertices strictly on both sides. By @p6-lem-lost (2) there are $lambda_(d - k)(Sigma)$ faces of the second kind, those with $abs(sigma) = k$. The $binom(d, k + 1)$ faces of $conv Sigma$ of dimension $k$ are faces of both pieces, and all but $lambda_(d - 1 - k)(Sigma)$ of them are faces of $P$; for $k = d - 1$ this is the facet $conv Sigma$ itself. So
  $ f_k (P) = f_k (Q_1) + f_k (Q_2) - binom(d, k + 1) - lambda_(d - 1 - k)(Sigma) - lambda_(d - k)(Sigma) , $
  and $binom(d + 1, k + 1) - binom(d, k + 1) = binom(d, k)$.
]

For every $d$-polytope $P$ we now define numbers $lambda_0 (P), ..., lambda_(d - 2)(P)$ by $lambda_(d - 1)(P) = lambda_d (P) = 0$ and
$ g'_k (P) = binom(d, k) lambda_0 (P) - lambda_(d - 1 - k)(P) - lambda_(d - k)(P) quad quad (0 <= k <= d - 1) . $ <p6-eq-lambda>
Indeed, for $k = 0$ this says $lambda_0 = f_0 - d - 1$, and for $k = d - 1, d - 2, ..., 2$ it gives $lambda_1, ..., lambda_(d - 2)$ one after the other. The equation for $k = 1$ follows from the others, because the alternating sum over $k$ of each side is zero: for the left hand side this is Euler's formula for $P$ and for the simplex, and on the right hand side the sums are $-(-1)^d lambda_0 + (-1)^d lambda_0$. So the numbers $lambda_j (P)$ and the $f$-vector determine each other by affine functions.
By @p6-prop-f-gluing
$ lambda_j (P) = lambda_j (Q_1) + lambda_j (Q_2) + lambda_j (Sigma) quad quad (0 <= j <= d - 2) . $ <p6-eq-lambda-additive>
We write $lambda(P; t) = sum_j lambda_j (P) t^j$. For a pyramid $f_k (pyr(Q)) = f_k (Q) + f_(k - 1)(Q)$, and with $binom(d - 1, k) + binom(d - 1, k - 1) = binom(d, k)$ we get
$ lambda(pyr(Q); t) = (1 + t) lambda(Q; t) . $ <p6-eq-lambda-pyramid>

== The polygon numbers <p6-sec-polygons>

For faces $Theta subset Psi$ of $P$ with $dim Psi = dim Theta + 3$ the quotient $Psi \/ Theta$ is a polygon. Here $Theta = emptyset$, with $dim emptyset = -1$, and $Psi = P$ are allowed. Let $n(Theta, Psi)$ be the number of its vertices, and for $0 <= j <= d - 2$ let
$ p_j (P) = sum_(dim Theta = d - 3 - j, thin dim Psi = d - j) (n(Theta, Psi) - 3) . $ <p6-eq-polygon-numbers>
We call these the _polygon numbers_ of $P$, and $p(P; t) = sum_j p_j (P) t^j$. So $p_(d - 2) = sum_R (f_0 (R) - 3)$ over the $2$-faces, and $p_0$ is the sum of the numbers $r(Theta) - 3$, where $Theta$ is a $(d-3)$-face and $r(Theta)$ the number of the facets that contain it. For $d = 4$ we have $(x, y, z) = (p_2, p_0, p_1)$, by @p6-eq-meaning.

The inequalities $p_j >= 0$ are clear from the definition, they hold for all polytopes, and they are of a known type: $p_j$ is a convolution, in the sense of Kalai [Kal88], of the functional $f_0 - 3$ for polygons with the constant $1$ on both sides. We quote this notion from [Wer09, §1.4], where more general inequalities of this kind are studied; see also [Ehr05]. We did not find in the literature that for elementary polytopes these numbers determine the $f$-vector.

A $d$-polytope is _$k$-simplicial_ if all its $k$-faces are simplices, and _$h$-simple_ if its polar is $h$-simplicial, that is, if every $(d - 1 - h)$-face lies in exactly $h + 1$ facets.

#lemma[
  Let $P$ be a $d$-polytope, $d >= 3$.
  + $p_j (P^*) = p_(d - 2 - j)(P)$.
  + For $1 <= k <= d - 1$, $P$ is $k$-simplicial if and only if $p_j (P) = 0$ for $j >= d - k$, and $k$-simple if and only if $p_j (P) = 0$ for $j <= k - 2$.
  + Let $0 <= j <= d - 2$. The number $p_j (P)$ is the only one of the polygon numbers that is not zero, if and only if $P$ is $(d - 1 - j)$-simplicial and $(j + 1)$-simple and not a simplex.
] <p6-lem-polygon-numbers>

#proof[
  (1) follows from $dim Theta^* = d - 1 - dim Theta$. (2) _A polytope $F$ of dimension at least $2$ is a simplex if all its polygons $Psi \/ Theta$ are triangles._ For dimension $e >= 3$ the facets and the vertex figures have the same property. So by induction $F$ is simplicial and simple, and since $e >= 3$, it is a simplex. Now $p_j = 0$ for all $j >= d - k$ says that all polygons $Psi \/ Theta$ with $dim Psi <= k$ are triangles. This gives the first statement, and the second one is polar. (3) follows from (2), since a polytope is a simplex if all $p_j$ are zero.
]

#theorem[
  Let $d >= 3$.
  + For every section $Sigma$ of a $d$-polytope $P$ with the pieces $Q_1$, $Q_2$ and for $0 <= j <= d - 2$,
    $ p_j (P) = p_j (Q_1) + p_j (Q_2) + binom(d - j, 2) lambda_j (Sigma) - (d - j - 1)(j + 1) lambda_(j + 1)(Sigma) + binom(j + 2, 2) lambda_(j + 2)(Sigma) . $
  + $p(pyr(Q); t) = (1 + t) p(Q; t)$ for every polytope $Q$ of dimension at least $3$. For a $3$-polytope $K$ we have $p(K; t) = alpha + beta t$ with $alpha = 2 f_2 - f_0 - 4$ and $beta = 2 f_0 - f_2 - 4$, and $p(hs(m); t) = 6 binom(m, 4) t^(m - 4)$ for $m >= 4$.
  + For every elementary $d$-polytope $P$ and $0 <= j <= d - 2$,
    $ p_j (P) = binom(d - j, 2) lambda_j (P) - (d - j - 1)(j + 1) lambda_(j + 1)(P) + binom(j + 2, 2) lambda_(j + 2)(P) . $
    So the polygon numbers and the $f$-vector of $P$ determine each other by affine functions that depend only on $d$.
] <p6-thm-polygon-numbers>

#proof[
  (1) Let $[D] = 1$ if $D in Lambda(Sigma)$ and $[D] = 0$ otherwise. The last three terms on the right hand side are the sum of
  $ [D] - [D union {a}] - [D union {b}] + [D union {a, b}] $ <p6-eq-link>
  over all $D subset Sigma$ with $j$ elements and all pairs ${a, b} subset Sigma without D$. Indeed, there are $binom(d - j, 2)$ pairs for every $D$, a set with $j + 1$ elements arises as $D union {a}$ in $j + 1$ ways, each with $d - j - 1$ choices of $b$, and a set with $j + 2$ elements arises in $binom(j + 2, 2)$ ways. We now compare the pairs $(Theta, Psi)$ in @p6-eq-polygon-numbers for $P$ with those for $Q_1$ and $Q_2$. We say that a proper face of $P$ is _cut_ if it has vertices strictly on both sides of $aff Sigma$, and also that $P$ is cut; we put $hat(Sigma) = P$. By @p6-lem-lost (2) the
  cut faces are the $hat(sigma)$ for the lost sets $sigma$.

  _(a) $Theta$ is not cut and does not lie in $aff Sigma$._ Then it lies in one piece $Q_i$ and has a vertex $v$ strictly on side $i$. Near $v$ the polytopes $P$ and $Q_i$ agree. So $Psi |-> Psi inter Q_i$ is a bijection from the faces of $P$ that contain $Theta$ to those of $Q_i$, and it preserves the polygons. All pairs of the pieces whose first face does not lie in $aff Sigma$ and is not a part of a cut face are obtained in this way.

  _(b) $Theta$ is cut, or it is a part of a cut face._ Then the polygon is a quotient of a face of one of the simplices in @p6-lem-lost (3), so it is a triangle. (A part of $hat(sigma)$ contains $conv sigma$.)

  _(c) $Theta = conv rho$ with a lost set $rho$._ This is possible only for the pieces, and the polygon is a triangle by @p6-lem-lost (3).

  _(d) $Theta = conv rho$ with a retained set $rho$, possibly empty, and $Psi$ is not cut and not a part of a cut face._ If $Psi subset aff Sigma$, it is a simplex, and the polygon is a triangle. Otherwise $Psi$ is a face of $P$ and of exactly one piece. Its faces are the same in both, and so is the polygon.

  _(e) $Theta = conv rho$ with a retained set $rho$, and $Psi = hat(tau)$ is cut._ Here $abs(tau) = dim Psi = dim Theta + 3$ and $rho subset tau$. So $tau = Sigma without D$ with $abs(D) = j$ and $rho = tau without {a, b}$. We have $[D] = 1$ and $[D union {a, b}] = 0$. Let $Psi_i = Psi inter Q_i$, and let $n_i$ be the number of the vertices of the polygon $Psi_i \/ Theta$. It has the edge $conv tau \/ Theta$, with the ends $rho union {a}$ and $rho union {b}$. The vertices of $Psi \/ Theta$ are the faces of $Psi$ of dimension $dim Theta + 1$ that contain $Theta$. No such face is cut, because it would be
  $hat(rho)$, and $rho$ is retained. (For $Theta = emptyset$ these faces are vertices, and a vertex is never cut.) So they are the vertices of $Psi_1 \/ Theta$ and of $Psi_2 \/ Theta$ other than the two ends, and those ends that are retained (@p6-fig-polygons). The set $rho union {b} = Sigma without (D union {a})$ is lost if and only if $[D union {a}] = 1$. Hence
  $ n(Theta, Psi) - 3 = (n_1 - 3) + (n_2 - 3) + 1 - [D union {a}] - [D union {b}] , $
  and the last three terms are @p6-eq-link.

  Every $D in Lambda(Sigma)$ and ${a, b}$ with $D union {a, b} in.not Lambda(Sigma)$ occur in (e). If $D union {a, b} in Lambda(Sigma)$, then all four sets are in $Lambda(Sigma)$ and @p6-eq-link is zero, and if $D in.not Lambda(Sigma)$, all four terms are zero. This proves (1).

  (2) Let $o$ be the apex of $pyr(Q)$, $dim Q = d - 1$. If $o in Theta$, the pair $(Theta, Psi)$ corresponds to a pair of faces of $Q$ whose dimensions are smaller by one, and these pairs give $p_j (Q)$. The pairs with $Psi subset Q$ give $p_(j - 1)(Q)$. If $Theta subset Q$ and $o in Psi$, then $Psi \/ Theta$ is a pyramid over a segment, a triangle. For $K$ we have $p_0 = 2 f_1 - 3 f_0$ and $p_1 = 2 f_1 - 3 f_2$, and Euler's formula gives the statement.

  Let $m >= 5$. All $2$-faces of $hs(m)$ are triangles, and its $3$-faces are tetrahedra and the $binom(m, 4)$ octahedra on four of the $m$ indices. The edge between $i j$ and $i k$ lies exactly in the facets $T_i$ and $O_l$, $l != i, j, k$. These are $m - 2$ facets, and the edge figure has dimension $m - 3$, so it is a simplex. So $Psi \/ Theta$ is a triangle if $Theta = emptyset$ or $dim Theta >= 1$. If $Theta$ is a vertex and $Psi$ an octahedron, it is a quadrilateral. This happens $6 binom(m, 4)$ times, and here $j = d - 3 = m - 4$. For $m = 4$ use the formula for $K$.

  (3) Let $q_j (P)$ be the difference of the two sides and $q(P; t) = sum_j q_j (P) t^j$. By (1) and @p6-eq-lambda-additive $q$ is additive: $q(P) = q(Q_1) + q(Q_2)$ for every section. We show that $q = 0$ for all elementary polytopes. For simplices this is clear. For a $3$-polytope $K$ we have $lambda_0 = f_0 - 4$ and $lambda_1 = 2 f_0 - f_2 - 4$ by @p6-eq-lambda, so $3 lambda_0 - 2 lambda_1 = alpha$ and $lambda_1 = beta$. This is the case $d = 3$.

  _Pyramids._ The right hand side in (3) is the coefficient of $t^j$ in $1/2 (u^2 lambda'' - 2 (d - 1) u lambda' + d (d - 1) lambda)$, where $u = 1 + t$ and the derivatives of $lambda = lambda(P; t)$ are with respect to $t$. This linear map sends $u^r$ to
  $ 1/2 (r (r - 1) - 2 (d - 1) r + d (d - 1)) u^r = binom(d - r, 2) u^r . $
  If $d$ and $r$ are increased by one, the factor does not change. So by @p6-eq-lambda-pyramid and (2) $q(pyr(Q); t) = (1 + t) q(Q; t)$. In particular $q$ vanishes on the blocks $pyr^(d - 3)(K)$.

  _Hypersimplices._ We show $q(hs(d + 1)) = 0$ by induction on $d$. For $d = 3$ this is a $3$-polytope. Let $d >= 4$. By @p4-prop-exchange there is a $d$-polytope that can be cut into $hs(d + 1)$ and one simplex, and also into $pyr(hs(d))$ and $d$ simplices. Since $q$ is additive and vanishes on simplices, $q(hs(d + 1); t) = q(pyr(hs(d)); t) = (1 + t) q(hs(d); t) = 0$. So $q$ vanishes on all blocks, and by @p4-thm-decomposition on all elementary polytopes.

  The linear map from the $lambda_j$ to the $p_j$ is triangular with the diagonal entries $binom(d - j, 2) != 0$, so it is invertible.
]

#fig-polygons() <p6-fig-polygons>

That the polygon numbers of elementary polytopes are affine functions of the $f$-vector follows also from @p4-prop-flag-vectors, where this is shown for all flag numbers. For $d = 4$ the formulas (1) for $lambda_1 (Sigma) = m$, $lambda_2 (Sigma) = k$ are @p6-lem-gluing.
