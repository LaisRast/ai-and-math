#import "../preamble.typ": *
#import "../figures/octahedron.typ": octahedron

= Hypersimplices and the matrix model <sec-hyp>

== Hypersimplices <sec-hyp-def>

For $1 <= k <= n - 1$ the _hypersimplex_ is

$ Delta(n,k) = conv {vb(e)_I : I subset {1, ..., n}, abs(I) = k} subset bb(R)^n, quad vb(e)_I = sum_(i in I) vb(e)_i, $

where $vb(e)_1, ..., vb(e)_n$ is the standard basis. We write $z_1, ..., z_n$ for the coordinates
of $vb(z) in bb(R)^n$. The hypersimplex lies in the hyperplane $sum_i z_i = k$ and has dimension
$d = n - 1$. For example $Delta(n,1)$ is a simplex and $Delta(4,2)$ is the octahedron
(@fig-hyp-octa). For $2 <= k <= n - 2$ it has $binom(n,k)$ vertices and $2n$ facets,
$F^0_i = {z_i = 0}$, a copy of $Delta(n-1, k)$, and $F^1_i = {z_i = 1}$, a copy of
$Delta(n-1, k-1)$ [Zie95, Ex. 0.11], [RSZ20, Prop. 4.12]. The vertex $vb(e)_I$ lies on $F^0_i$ for $i in.not I$ and
on $F^1_j$ for $j in I$, so every vertex lies on exactly $n$ facets and
$mu = n binom(n,k)$. Hence
$ NG(Delta(n,k)) = (n-1)(binom(n,k) + 2n) - n binom(n,k) = 2n(n-1) - binom(n,k), $
and with $d(d+2) = n^2 - 1$

$ NG(Delta(n,k)) - d(d+2) = (n-1)^2 - binom(n,k). $ <eq-hyp-ng>

#lemma[
  For $2 <= k <= n - 2$ the hypersimplex $Delta(n,k)$ is not a join.
] <lem-hyp-join>

#proof[
  If it were a join, its vertex set would be the union of two disjoint non-empty sets
  $I_1, I_2$ such that every facet contains $I_1$ or $I_2$ (@sec-faces). For every $i$ the
  facets $F^0_i$ and $F^1_i$ are disjoint, so one of them contains $I_1$ and the other one
  $I_2$. Then all vertices in $I_1$ have the same coordinates, and so have all vertices in
  $I_2$. But $Delta(n,k)$ has more than two vertices.
]

So @lem-orbit-pre and @eq-maxwell apply to hypersimplices. The right hand side of @eq-hyp-ng
is negative for $3 <= k <= n - 3$ and $n >= 8$: we have $binom(n,k) >= binom(n,3)$, and for $k = 3$
the right hand side is $-(n-1)(n^2 - 8n + 6) \/ 6$. In this case every realization has at least
$binom(n,k) - (n-1)^2$ independent stresses.

#figure(
  placement: auto,
  octahedron,
  caption: [The hypersimplex $Delta(4,2)$, an octahedron, with vertices $vb(e)_I$, $abs(I) = 2$.
    Two vertices are adjacent iff the sets share one element, and $vb(e)_I$, $vb(e)_(I^c)$ are
    opposite. The shaded facets are $F^1_1 = {z_1 = 1}$ (blue; vertices $vb(e)_(12), vb(e)_(13), vb(e)_(14)$)
    and $F^1_4 = {z_4 = 1}$ (orange; vertices $vb(e)_(14), vb(e)_(24), vb(e)_(34)$); the opposite
    facets are $F^0_1 = {z_1 = 0}$ and $F^0_4 = {z_4 = 0}$. Here
    $NG - d(d+2) = (n-1)^2 - binom(n,k) = 9 - 6 = 3$, the dimension of the realization space modulo projective
    transformations (the case $k = 2$ of @thm-gps).],
) <fig-hyp-octa>

== Known results <sec-hyp-known>

Grande, Padrol and Sanyal study the quotient $cal(R)_(n,k)$ of the realization space of
$Delta(n,k)$ by the projective group directly.

#known("Theorem", "Grande, Padrol, Sanyal [GPS18, Thm 1.4, Thm 4.4]")[
  For $n >= 4$ the space $cal(R)_(n,2)$ is homeomorphic to an open ball of dimension
  $binom(n-1,2)$. For $2 <= k <= n - 2$ the dimension of $cal(R)_(n,k)$ is at most
  $binom(n-1,2)$.
] <thm-gps>

For $k = 2$ the dimension $binom(n-1,2)$ equals the number in @eq-hyp-ng, and
$R0(Delta(n,2))$ is a smooth manifold [RSZ20, Thm 4.13]. The authors of [GPS18] relate
$cal(R)_(n,k)$ to the variety of $n times n$ matrices with vanishing principal $k$-minors
(@sec-hyp-model). Varieties of matrices with vanishing principal minors of a fixed
size were studied by Wheeler [Whe15], [Whe17].

== The matrix model <sec-hyp-model>

The following model is due to Grande, Padrol and Sanyal [GPS18, §4.1]. We derive what we need
of it from @sec-rs, including a comparison of the Jacobians, which is not in [GPS18]. For
$G in bb(R)^(n times n)$ let
$ C(G) = {vb(z) in bb(R)^n : vb(z) >= vb(0), thick vb(z)^top G >= vb(0)}. $
Let $f_I (G) = det G_(I I)$ be the principal minor of a $k$-subset $I$, let
$f = (f_I)_I : bb(C)^(n times n) -> bb(C)^binom(n,k)$, and let $V_(n,k)$ be the affine scheme
defined by the $binom(n,k)$ polynomials $f_I$, with real points $V_(n,k)(bb(R))$.

#definition[
  (1) $G in bb(R)^(n times n)$ is a _hypersimplex matrix_ if for every $k$-subset $I$ there is
  $vb(z)^I in bb(R)^n$ with

  $ z^I_i > 0 " for " i in I, quad z^I_i = 0 " for " i in.not I, \
    (vb(z)^I)^top G vb(e)_j = 0 " for " j in I, quad (vb(z)^I)^top G vb(e)_j > 0 " for " j in.not I. $ <eq-hyp-matrix>

  We write $M_(n,k)$ for the set of hypersimplex matrices.

  (2) $G$ is a _matrix of_ a realization $P$ of $Delta(n,k)$ if there is a linear isomorphism from
  the cone over $P$ to $C(G)$ that maps the cone over the facet $F^0_i$ into ${z_i = 0}$ and the
  cone over the facet $F^1_j$ into ${(vb(z)^top G)_j = 0}$, for all $i, j$.

  (3) A _scaling_ of $G$ is a matrix $T G T'$ with diagonal matrices $T, T'$ with positive
  entries.
] <def-hyp-matrix>

For example
$G_0 = vb(1) vb(1)^top - k dot "Id"$ is a hypersimplex matrix with $vb(z)^I = vb(e)_I$, since
$vb(e)_I^top G_0 vb(e)_j$ is $0$ for $j in I$ and $k$ for $j in.not I$. Its cone
$C(G_0) = {vb(z) >= vb(0), thick sum_i z_i >= k z_j "for all" j}$ is the cone over the standard
hypersimplex, so $G_0$ is a matrix of the standard hypersimplex. The scalings form a group of
dimension $2n - 1$ (the pair $(r dot "Id", r^(-1) dot "Id")$
acts trivially). It acts freely on the matrices without zero entries and multiplies every
$f_I$ by a positive number.

#lemma(name: "matrix model, after [GPS18, §4.1]")[
  Let $2 <= k <= n - 2$.

  (1) $M_(n,k)$ is an open subset of $V_(n,k)(bb(R))$, invariant under scalings, and
  $rk G_(I I) = k - 1$ for all $G in M_(n,k)$ and all $I$.

  (2) The hypersimplex matrices are exactly the matrices of realizations of $Delta(n,k)$. If
  $G in M_(n,k)$ and $ell$ is a linear form that is positive on $C(G) without {vb(0)}$, then
  $C(G) inter {ell = 1}$ is a realization with the matrix $G$, and its vertex with the label
  $I$ lies on the ray of $vb(z)^I$.

  (3) A realization has a matrix iff the linear forms that define its facets
  $F^0_1, ..., F^0_n$ are linearly independent. This is an open condition. The matrix is then
  unique up to scalings, and projectively equivalent realizations have the same matrices.
] <lem-hyp-model>

#proof[
  (1) and (2). Let $G in M_(n,k)$, $phi_i (vb(z)) = z_i$ and $psi_j (vb(z)) = (vb(z)^top G)_j$. By @eq-hyp-matrix all $2n$
  forms are non-negative on $vb(z)^I$, and they vanish on $vb(z)^I$ exactly for the facets
  through $vb(e)_I$. No vertex lies on all facets, so $ell_0 = sum_i phi_i + sum_j psi_j$ is
  positive on all $vb(z)^I$; we scale them to $ell_0 (vb(z)^I) = 1$. Let $overline(vb(z))$ be the mean
  of the $vb(z)^I$. Every facet misses some vertex, so every form is positive at
  $overline(vb(z))$. Identify the hyperplane ${ell_0 = 1}$ with $bb(R)^(n-1)$ by an affine map that
  takes $overline(vb(z))$ to $vb(0)$, let $vb(w)_I$ be the image of $vb(z)^I$, and for each of the $2n$
  forms $chi$ let $vb(b)_chi$ be the vector with $1 - vb(b)_chi dot vb(y) = chi(vb(z)) \/ chi(overline(vb(z)))$
  if $vb(y)$ is the image of $vb(z)$. Then
  $vb(w)_I dot vb(b)_chi = 1 - chi(vb(z)^I) \/ chi(overline(vb(z)))$, which is $1$ on incidences and
  smaller than $1$ otherwise. By @prop-rzero-pre, $(vb(w), vb(b)) in R0(Delta(n,k))$. Since a
  polytope is the intersection of its facet half-spaces, this realization is the image of
  $C(G) inter {ell_0 = 1}$. The cone over it is $C(G)$, up to the linear isomorphism that extends
  the identification of the hyperplanes, so $G$ is a matrix of it. If $ell$ is another form as
  in (2), then $C(G) inter {ell = 1}$ has the same cone, so it is a projective image of the first
  realization, with the same matrix.

  Conversely, let $G$ be a matrix of a realization $P$ and let $vb(z)^I$ be the image in $C(G)$ of
  the vector $vb(V)_I$ of the vertex $I$. The pull-backs of $phi_i$ and $psi_j$ are non-negative
  on the cone over $P$ and vanish on a facet of it. They are not zero: $phi_i$ is not, and if
  $psi_j$ were zero, then $C(G)$ would be defined by $2n - 1$ inequalities, but it has $2n$ facets.
  So they are positive multiples of the forms that define the facets, and
  $vb(z)^I$ satisfies @eq-hyp-matrix.

  In the realization $C(G) inter {ell_0 = 1}$ the vertex $vb(z)^I$ lies on exactly $n$ facets, and their forms span
  the annihilator of $vb(z)^I$, of dimension $n - 1$, as at every vertex of a
  polytope. The forms $phi_i$,
  $i in.not I$, and $psi_j$, $j in I$, span a space of dimension $(n - k) + rk G_(I I)$.
  Hence $rk G_(I I) = k - 1$ and $M_(n,k) subset V_(n,k)(bb(R))$. If $G' in V_(n,k)(bb(R))$ is
  close to $G$, then $rk G'_(I I) = k - 1$, the left kernel of $G'_(I I)$ is a line close to
  that of $G_(I I)$, and the strict inequalities in @eq-hyp-matrix persist. So $M_(n,k)$ is
  open in $V_(n,k)(bb(R))$. Scalings preserve @eq-hyp-matrix.

  (3) Let $B^0$ and $B^1$ be the $n times n$ matrices whose rows are linear forms that define
  the facets $F^0_1, ..., F^0_n$ and $F^1_1, ..., F^1_n$, non-negative on the cone over the
  realization $P$. An isomorphism as in @def-hyp-matrix (2) is of the form $T B^0$ with a positive
  diagonal matrix $T$, as we have just seen; so $B^0$ is invertible if there is a matrix. If $B^0$
  is invertible, let $G = (B^1 (B^0)^(-1))^top$. Then for $vb(z) = B^0 vb(V)$ we have
  $vb(z)^top G = (B^1 vb(V))^top$, so $B^0$ takes the cone over $P$ to $C(G)$, and $G$ is a matrix of
  $P$. For any matrix $G'$ of $P$, with isomorphism $T B^0$, the rows of $G'^top T B^0$ are positive multiples of those
  of $B^1$, so $G'^top T B^0 = T' B^1$ and $G' = T^(-1) G T'$. Finally, an admissible projective
  transformation is a linear isomorphism of the cones over the two polytopes.
]

By (3), near a realization that has a matrix the realizations are described by the single matrix
$G$, up to projective transformations and scalings. The next proposition makes this precise:
the dimension $n^2 - 1$ of the projective group is replaced by the dimension $2n - 1$ of the
group of scalings. It applies in particular to the standard hypersimplex, translated so that
$vb(0)$ is an interior point, with the matrix $G_0$.

#proposition(name: "comparison with the realization space")[
  Let $2 <= k <= n - 2$ and let $(vb(w), vb(b)) in R0(Delta(n,k))$ be a realization that has a
  matrix $G$. Then
  $ dim_((vb(w), vb(b))) R0(Delta(n,k)) - (n^2 - 1) &= dim_G V_(n,k)(bb(R)) - (2n - 1), \
    corank J_((vb(w), vb(b))) &= binom(n,k) - rk dd f (G). $
  If $V_(n,k)(bb(R))$ is a smooth submanifold of $bb(R)^(n times n)$ near $G$, then
  $R0(Delta(n,k))$ is a smooth manifold near $(vb(w), vb(b))$.
] <prop-hyp-compare>

#proof[
  Both right hand sides are invariant under scalings of $G$, so we may choose the matrix. Let the rows of $B^0$ and $B^1$ be the
  forms $H_j$ of @sec-proj, that is, the vectors $(-vb(b)_j, 1)$ for the
  facet vectors $vb(b)_j$ of $F^0_1, ..., F^0_n$ and of $F^1_1, ..., F^1_n$, and let
  $G = (B^1 (B^0)^(-1))^top$ as in the proof of @lem-hyp-model (3). The
  last columns of $B^0$ and $B^1$ are $vb(1)$, so $G$ lies in
  $M^1 = {G in M_(n,k) : vb(1)^top G = vb(1)^top}$. Put $vb(V)_I = (vb(w)_I, 1)$ and
  $vb(z)^I = B^0 vb(V)_I$.

  _Dimension._ The map $beta: (vb(w), vb(b)) |-> (B^0, G)$ is rational, defined near the given
  point, and injective on $R0$: $B^1 = G^top B^0$, and the vertices are determined by the
  facets. Conversely, let $B^0$ be an invertible matrix with last column $vb(1)$ and
  $G' in M^1$, both close to the given ones. Fix for every $I$ a non-zero row of the
  adjugate of $G_(I I)$. The same row of the adjugate of $G'_(I I)$ spans the left kernel of
  $G'_(I I)$; let $vb(z)^I$ be its multiple, extended by zeros, for which $(B^0)^(-1) vb(z)^I$ has
  last coordinate $1$. Then $vb(V)_I = (B^0)^(-1) vb(z)^I$ and $B^1 = G'^top B^0$ define a point of
  $R0(Delta(n,k))$ by @prop-rzero-pre. This defines a rational map $gamma$ on a neighbourhood of $(B^0, G)$ in
  the affine space of all pairs $(B^0, G')$ in which $B^0$ has last column $vb(1)$ and
  $vb(1)^top G' = vb(1)^top$, and $beta$ is a homeomorphism from a neighbourhood of
  $(vb(w), vb(b))$ in $R0$ onto an open subset of $bb(R)^(n(n-1)) times M^1$, with inverse
  $gamma$. Since $M_(n,k)$ is invariant under scalings of the columns, it is near $G$
  homeomorphic to an open subset of $M^1 times bb(R)^n$, by
  $G' |-> (G' diag(vb(1)^top G')^(-1), vb(1)^top G')$. Hence
  $dim_((vb(w), vb(b))) R0 = n(n-1) + dim_G M_(n,k) - n$, which is the first formula. If
  $V_(n,k)(bb(R))$ is a submanifold near $G$, then so is $M^1$, because the column sums are a
  submersion on $M_(n,k)$; and then $R0$ is near $(vb(w), vb(b))$ the image of a manifold under the
  smooth map $gamma$, which has the smooth left inverse $beta$.

  _Jacobians._ Let $D = bb(R)[eta] \/ (eta^2)$. An element $(dot(vb(w)), dot(vb(b)))$ of
  $ker J_((vb(w), vb(b)))$ is the same as a point $(vb(w) + eta dot(vb(w)), vb(b) + eta dot(vb(b)))$ over $D$
  that satisfies the incidence equations, and an element $X$ of $ker dd f (G)$ is the same as
  a matrix $G + eta X$ over $D$ with $f(G + eta X) = 0$. The maps $beta$ and $gamma$ are
  defined at such points, because their denominators are units of $D$. Let $B^0$, $G$,
  $vb(z)^I$ be obtained from a point over $D$ that satisfies the incidence equations. The
  equations say that $z^I_i = 0$ for $i in.not I$ and $(vb(z)^I_I)^top G_(I I) = 0$. Multiplying
  by the adjugate gives $(det G_(I I)) vb(z)^I_I = 0$, and the entries of $vb(z)^I_I$ are units; so
  $f(G) = 0$ over $D$, and $vb(1)^top G = vb(1)^top$ as before. Conversely, let $G$ be a matrix
  over $D$ with $f(G) = 0$ that reduces to the given one modulo $eta$. A minor of size
  $k - 1$ of $G_(I I)$ is a unit, so row and column operations over $D$ turn $G_(I I)$ into a
  diagonal matrix with entries $1, ..., 1, a$, and $a = det G_(I I)$ up to a unit, so $a = 0$. Hence the
  solutions of $vb(z)^top G_(I I) = vb(0)$ over $D$ are the multiples of one solution that is not
  zero modulo $eta$, and exactly one of them has the normalization used for $gamma$. So
  $beta$ and $gamma$ are inverse bijections between $ker J_((vb(w), vb(b)))$ and the set of pairs
  $(dot(B)^0, X)$ with $X in ker dd f (G)$ and $vb(1)^top X = vb(0)^top$, where $dot(B)^0$ has
  last column $vb(0)$; the bijection is the derivative of $beta$, hence linear. The matrices
  $G diag(vb(v))$, $vb(v) in bb(R)^n$, lie in $ker dd f (G)$, and $vb(1)^top G diag(vb(v)) = vb(v)^top$; so
  the condition $vb(1)^top X = vb(0)^top$ lowers the dimension by $n$. Therefore
  $ dim ker J_((vb(w), vb(b))) = n(n-1) + (n^2 - rk dd f (G)) - n, $
  and with @eq-kernel-pre and
  $NG = 2n(n-1) - binom(n,k)$ we get $corank J_((vb(w), vb(b))) = binom(n,k) - rk dd f (G)$.
]

*The case $k = 2$.* Here the model gives again the dimension in @thm-gps. Each equation $G_(i i) G_(j j) = G_(i j) G_(j i)$ contains its own variable
$G_(i j)$, so $V_(n,2)$ is smooth of dimension $n^2 - binom(n,2)$ at matrices without zero
entries. A matrix in $M_(n,2)$ has no zero entry: if $G_(j j) = 0$, then the kernel equations
$z_i G_(i j) + z_j G_(j j) = 0$ for $I = {i, j}$ give $G_(i j) = 0$ for all $i$, against
$(vb(z)^I)^top G vb(e)_j > 0$ for $j in.not I$; and then $z_i G_(i i) + z_j G_(j i) = 0$ gives
$G_(j i) != 0$. So the dimension modulo projective transformations is
$n^2 - binom(n,2) - (2n - 1) = binom(n-1,2)$ at every realization that has a matrix. By
[GPS18, Lemma 4.2] every realization of $Delta(n,k)$ has a matrix if $2k < n + 2$; we only
use the local statement.

== Closed $2$-cochains and inclusion matrices <sec-hyp-cochain>

The directions of the family at $G_0$ (@sec-hyp-family) and the tangent space at $G_0$
(@sec-hyp-first) are described by cochains.

#definition[
  A _$2$-cochain_ on $n$ points is an alternating function $c$ on triples of elements of
  ${1, ..., n}$, $c_(i j l) = c_(j l i) = -c_(j i l)$, with complex values. It is _closed_ if
  $c_(j l m) - c_(i l m) + c_(i j m) - c_(i j l) = 0$ for all $i, j, l, m$. The space of closed
  $2$-cochains is $Z^2_n$. For an antisymmetric matrix $A$ let $delta A$ be the closed cochain
  $(delta A)_(i j l) = A_(i j) + A_(j l) + A_(l i)$.
] <def-hyp-cochain>

Every closed cochain is of the form $delta A$ (take $A_(i j) = c_(1 i j)$), and $delta A = 0$ iff
$A_(i j) = v_i - v_j$ for some $vb(v)$ (take $v_i = A_(i 1)$). So $Z^2_n$ has dimension
$binom(n,2) - (n-1) = binom(n-1,2)$. For $t <= k$ let $W_(t,k)$ be the
$binom(n,k) times binom(n,t)$ inclusion matrix of the $t$-subsets in the $k$-subsets of
${1, ..., n}$. By Gottlieb's theorem [Got66, Cor. 2], $W_(t,k)$ has rank $binom(n,t)$ if
$t <= k <= n - t$. An _edge sum_ is a function on triples of the form
$(W_(2,3) s)_(i j l) = s_(i j) + s_(j l) + s_(i l)$, where $s$ is a function on pairs.
