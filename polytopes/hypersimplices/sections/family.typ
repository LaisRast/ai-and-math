#import "../preamble.typ": *
#import "../figures/parameters.typ": parameters

= The elliptic family <sec-hyp-family>

== The family and its properties

For $g = (g_2, g_3) in bb(C)^2$ let $sigma(u) = sigma(u; g)$ be the Weierstrass
$sigma$-function with invariants $g_2, g_3$, and $zeta = sigma' \/ sigma$, $℘ = -zeta'$, so
that $℘'^2 = 4 ℘^3 - g_2 ℘ - g_3$ [WW27, Ch. XX]. We use the following classical facts. The
function $sigma$ is entire in $(u, g_2, g_3)$, odd in $u$, with $sigma(u) = u + O(u^5)$, and
$sigma(r u; r^(-4) g_2, r^(-6) g_3) = r sigma(u; g)$. If $g_2^3 != 27 g_3^2$, then the zeros of
$sigma$ are simple and form the period lattice $Lambda$ of $℘$. The degenerate cases
are $sigma(u; 0, 0) = u$ and
$sigma(u) = omega^(-1) sin(omega u) thin e^(omega^2 u^2 \/ 6)$ for
$g = (4 omega^4 \/ 3, 8 omega^6 \/ 27)$, $omega in bb(C)^*$. For $vb(x) in bb(C)^n$, $epsilon in bb(C)$ and $g in bb(C)^2$ let

$ Gamma(vb(x), epsilon, g)_(i j) = sigma(x_i - x_j + (k-1) epsilon) / sigma(x_i - x_j - epsilon), wide 1 <= i, j <= n, $ <eq-hyp-family>

defined where the denominators do not vanish. Let $Pi_n$ be the set of all
$p = (vb(t), vb(t)', vb(x), epsilon, g) in (bb(C)^*)^n times (bb(C)^*)^n times bb(C)^n times bb(C) times bb(C)^2$
with $sigma(x_i - x_j - epsilon; g) != 0$ for all $i, j$, a connected complex manifold of
dimension $3n + 3$. We use the same letter for the map with scalings,
$ Gamma: Pi_n -> bb(C)^(n times n), wide Gamma(p) = diag(vb(t)) thin Gamma(vb(x), epsilon, g) thin diag(vb(t)'). $
Its differential vanishes on the three vector fields

$ xi_1 = sum_i (t_i partial_(t_i) - t'_i partial_(t'_i)), quad xi_2 = sum_i partial_(x_i), quad
  xi_3 = sum_i x_i partial_(x_i) + epsilon partial_epsilon - 4 g_2 partial_(g_2) - 6 g_3 partial_(g_3), $ <eq-hyp-xi>

the last one by the homogeneity of $sigma$. These fields are linearly independent at every
point of $Pi_n$: we have $t_i != 0$, and $epsilon != 0$ because $sigma(-epsilon) != 0$.
So the family has at most $3n$ parameters:
$2n - 1$ for the scalings and $n + 1$ for $vb(x)$ modulo translation, $epsilon$ and $g$ modulo
homogeneity.

#proposition(name: "the elliptic family")[
  Let $2 <= k <= n - 1$.

  (1) All principal $k$-minors of $Gamma(p)$ vanish for all $p in Pi_n$. For generic parameters
  all principal minors of other sizes are non-zero.

  (2) If $sigma(x_i - x_j) != 0$ for $i != j$, then $Gamma(vb(x), epsilon, g) -> G_0$ as
  $epsilon -> 0$. If moreover $vb(x)$ and $g$ are real and $k <= n - 2$, then for all sufficiently small real
  $epsilon != 0$ the matrix $Gamma(vb(x), epsilon, g)$ is a real hypersimplex matrix, and the
  realizations $C(Gamma(vb(x), epsilon, g)) inter {sum_i z_i = k}$ converge to $Delta(n,k)$ as
  $epsilon -> 0$.

  (3) Let $n >= 5$. Outside a proper closed analytic subset of $Pi_n$ the differential of
  $Gamma$ has rank $3n$, and its kernel is spanned by $xi_1, xi_2, xi_3$. There is a real
  $(vb(x)^circle.small, g^circle.small)$ with $sigma(x^circle.small_i - x^circle.small_j) != 0$ for
  $i != j$ such that this holds at $(vb(1), vb(1), vb(x)^circle.small, epsilon, g^circle.small)$ for all
  sufficiently small real $epsilon != 0$.
] <prop-hyp-family>

Part (1) is an application of a determinant formula of Frobenius; (3) rests on a first-order
expansion at $epsilon = 0$ (@lem-hyp-dir).

#known("Lemma", "Frobenius [Fro82, (12)]; [KN03, Thm 1.1]")[
  Let $phi_theta (u) = sigma(u + theta) \/ sigma(u)$. For $vb(x), vb(y) in bb(C)^m$ and
  $theta in bb(C)$, with $e = sum_i (x_i - y_i)$,
  $ det [ phi_theta (x_i - y_j) ]_(i,j = 1)^m
    = sigma(theta)^(m-1) thin sigma(theta + e) thin
      (product_(i<j) sigma(x_i - x_j) thin sigma(y_j - y_i)) / (product_(i,j) sigma(x_i - y_j)), $ <eq-hyp-frob>
  as an identity of meromorphic functions of $vb(x), vb(y), theta$, for every $g in bb(C)^2$.
] <lem-hyp-frob>

The directions of the family at $G_0$ are closed $2$-cochains (@def-hyp-cochain). For a
matrix $G$ with non-zero entries outside the diagonal let
$ rho_(i j l)(G) = (G_(i j) G_(j l) G_(l i)) / (G_(j i) G_(l j) G_(i l)); $
these functions are invariant under scalings.

#definition[
  For $vb(x) in bb(C)^n$ and $g in bb(C)^2$ with $sigma(x_i - x_j; g) != 0$ for $i != j$ let
  $c^zeta (vb(x), g) = delta A$ for $A_(i j) = zeta(x_i - x_j; g)$, that is,
  $ c^zeta_(i j l)(vb(x), g) = zeta(x_i - x_j) + zeta(x_j - x_l) + zeta(x_l - x_i). $
] <def-hyp-czeta>

#lemma(name: "directions of the family")[
  (1) For $vb(x), g$ as in @def-hyp-czeta,
  $ rho_(i j l)(Gamma(vb(x), epsilon, g)) = 1 + 2 k epsilon thin c^zeta_(i j l)(vb(x), g) + O(epsilon^2) $ <eq-hyp-czeta>
  as $epsilon -> 0$, where the remainder is $epsilon^2$ times an analytic function of $(vb(x), epsilon, g)$.

  (2) Let $n >= 5$. There is a real $vb(x)^circle.small$ with distinct entries such that the map
  $(vb(x) "modulo translation", g) |-> c^zeta (vb(x), g)$ has rank $n + 1$ at
  $(vb(x)^circle.small, 0)$.
] <lem-hyp-dir>

#proof[
  (1) Since $sigma' \/ sigma = zeta$, we have
  $Gamma_(i j) = 1 + k epsilon thin zeta(x_i - x_j) + O(epsilon^2)$ for $i != j$, and $zeta$ is odd.

  (2) We label the points by $0, ..., n - 1$ and fix $x_0 = 0$. Let first $n = 5$ and
  $vb(x)^circle.small = (0, 1, -1, 2, -2)$. A closed cochain on five points is determined by the six
  numbers $c_(0 j l)$, $1 <= j < l <= 4$. From
  $zeta(u) = u^(-1) - g_2 u^3 \/ 60 - g_3 u^5 \/ 140 + O(abs(g)^2)$ we get at $g = 0$, with
  $a = x_j$, $b = x_l$, $q = a b (a - b)$ and $r = a^2 - a b + b^2$,
  $ c^zeta_(0 j l) = r / q, quad 20 thin partial_(g_2) c^zeta_(0 j l) = q, quad
    28 thin partial_(g_3) c^zeta_(0 j l) = q r, quad
    partial_(x_j) c^zeta_(0 j l) = 1/a^2 - 1/(a-b)^2, quad
    partial_(x_l) c^zeta_(0 j l) = 1/(a-b)^2 - 1/b^2. $
  So the derivatives at $(vb(x)^circle.small, 0)$ are the columns of the matrix in @tab-rank.
  Let $(v_1, v_2, v_3, v_4, alpha, beta)$ be in its kernel, and let
  $lambda = 2 alpha + 6 beta$. The first three rows give
  $v_1 - v_2 = v_3 = -v_4 = 4/3 lambda$. So $v_3 - v_4 = 8/3 lambda$, and the fourth row says
  $lambda \/ 2 = 16 alpha + 192 beta$, that is, $alpha = -63/5 beta$ and $lambda = -96/5 beta$.
  The sum of the last two rows gives $v_1 + v_2 = 0$, hence $v_1 = 2/3 lambda$. Now the fifth row
  says $7/9 lambda = 6 alpha + 42 beta$, that is, $-224/15 beta = -168/5 beta$. So
  $beta = 0$, all coefficients vanish, and the rank is $6$.

  Now let the rank be $n + 1$ at a real point $(vb(x)^circle.small, 0)$ for the points $0, ..., n - 1$, and add a real point $x_n$.
  On the old coordinates $c_(i j l)$, $i, j, l < n$, the old columns have rank $n + 1$ and the new
  column $partial_(x_n)$ vanishes. On $c_(0 1 n)$ the new column equals
  $℘(x_1 - x_n) - ℘(x_n - x_0) = (x_1 - x_n)^(-2) - (x_n - x_0)^(-2)$, which is not zero for generic
  real $x_n$. So the rank is $n + 2$.
]

#figure(
  placement: auto,
  table(
    columns: 8, align: center + horizon, inset: 5pt,
    table.header([$(j,l)$], [$(a,b)$], [$partial_(x_1)$], [$partial_(x_2)$], [$partial_(x_3)$], [$partial_(x_4)$], [$20 thin partial_(g_2)$], [$28 thin partial_(g_3)$]),
    [$(1,2)$], [$(1,-1)$], [$3\/4$], [$-3\/4$], [$0$], [$0$], [$-2$], [$-6$],
    [$(1,3)$], [$(1,2)$], [$0$], [$0$], [$3\/4$], [$0$], [$-2$], [$-6$],
    [$(2,4)$], [$(-1,-2)$], [$0$], [$0$], [$0$], [$3\/4$], [$2$], [$6$],
    [$(3,4)$], [$(2,-2)$], [$0$], [$0$], [$3\/16$], [$-3\/16$], [$-16$], [$-192$],
    [$(1,4)$], [$(1,-2)$], [$8\/9$], [$0$], [$0$], [$-5\/36$], [$-6$], [$-42$],
    [$(2,3)$], [$(-1,2)$], [$0$], [$8\/9$], [$-5\/36$], [$0$], [$6$], [$42$],
  ),
  caption: [The derivatives of $c^zeta_(0 j l)$ at $vb(x)^circle.small = (0, 1, -1, 2, -2)$, $g = 0$, in the
    proof of @lem-hyp-dir.],
) <tab-rank>

#proof(title: [Proof of @prop-hyp-family])[
  (1) Let $y_j = x_j + epsilon$ and $theta = k epsilon$. Then
  $Gamma(vb(x), epsilon, g)_(i j) = phi_theta (x_i - y_j)$. For a subset $I$ of size $m$,
  @eq-hyp-frob gives $det Gamma_(I I)$ with $e = -m epsilon$, so with the factor
  $sigma((k - m) epsilon)$. It vanishes for $m = k$, and for $m != k$ no factor vanishes
  identically. Scalings multiply the minors by non-zero numbers.

  (2) The diagonal entries are $sigma((k-1) epsilon) \/ sigma(-epsilon) -> -(k-1)$, and the
  others tend to $sigma(x_i - x_j) \/ sigma(x_i - x_j) = 1$. For real $g$ the Taylor coefficients
  of $sigma(u; g)$ are real, so $Gamma(vb(x), epsilon, g)$ is real for real parameters. By (1) it lies in
  $V_(n,k)(bb(R))$, and $M_(n,k)$ is a neighbourhood of $G_0$ in
  $V_(n,k)(bb(R))$ by @lem-hyp-model (1). The ray of $vb(z)^I$ is spanned by the left kernel of
  $Gamma_(I I)$, which converges to the left kernel of $(G_0)_(I I)$. So the vertices of the
  realization converge to the points $vb(e)_I$.

  (3) By @lem-hyp-dir (2) the map $(vb(x) "modulo translation", g) |-> c^zeta (vb(x), g)$,
  which has $n + 1$ parameters, has rank $n + 1$ at a real point
  $(vb(x)^circle.small, g^circle.small)$ with $g^circle.small = 0$. By @lem-hyp-dir (1), for all
  sufficiently small $epsilon != 0$ the map
  $(vb(x), g) |-> (rho_(i j l)(Gamma(vb(x), epsilon, g)))$ has rank $n + 1$ at this point as well.
  The functions $rho_(i j l)$ are invariant under scalings, so their differentials
  vanish on the tangent space of the orbit of $Gamma(vb(x)^circle.small, epsilon, g^circle.small)$ under the
  scalings, which has
  dimension $2n - 1$, since the entries are not zero. So $dd Gamma$ has rank at least $(2n - 1) + (n + 1) = 3n$ there. The rank
  is at most $3n$ everywhere, since the kernel contains $xi_1, xi_2, xi_3$, and it is maximal outside a proper closed analytic subset.
]

With the results of @sec-hyp-model the proposition gives the first part of the main theorem.

#proof(title: [Proof of @thm-hyp (a)])[
  The first sentence is @prop-hyp-family (2) with @lem-hyp-model (2). For the second one we show
  that the set $E$ of the points of $R0(Delta(n,k))$ that have a matrix of the family with real parameters contains a submanifold of dimension
  $(n^2 - 1) + (n + 1) = n(n-1) + 2n$ and has at most this Hausdorff dimension. We use the maps $beta$, $gamma$ and the set
  $M^1$ of the matrices in $M_(n,k)$ with column sums $1$ from the proof of @prop-hyp-compare.

  _Lower bound._ By (2) and (3) of @prop-hyp-family there is a real $p in Pi_n$
  with $Gamma(p) in M_(n,k)$, near $G_0$, at which the real map $Gamma$ has rank $3n$, its maximal
  rank. So the image of a neighbourhood of $p$ is a manifold of dimension $3n$ in $M_(n,k)$. The
  scalings of the columns act on the family, so the matrices of the family with column sums $1$
  contain a manifold of dimension $3n - n = 2n$. With an open set of matrices $B^0$ and the map $gamma$, which has the
  smooth left inverse $beta$, we get a submanifold of $R0$ of dimension $n(n-1) + 2n$ in $E$.

  _Upper bound._ The map $Gamma$ is constant along the three group
  actions that integrate @eq-hyp-xi: $(vb(t), vb(t)') |-> (r vb(t), r^(-1) vb(t)')$, the translations of $vb(x)$, and
  $(vb(x), epsilon, g_2, g_3) |-> (r vb(x), r epsilon, r^(-4) g_2, r^(-6) g_3)$, with real $r > 0$. Since
  $epsilon != 0$ on $Pi_n$, every matrix of the family with real parameters and column sums $1$ is $Gamma(p)$ for a real $p$ with
  $t_1 = 1$, $x_1 = 0$, $epsilon = plus.minus 1$, and $vb(t)'$ is determined by the other
  parameters and the column sums. These $p$ form a manifold of dimension $(n - 1) + (n - 1) + 2 = 2n$. So
  the pairs $(B^0, G)$, where $G$ is a matrix of the family with real parameters and column sums $1$, lie in the image
  of a manifold of dimension $n(n-1) + 2n$ under a smooth map. The set $E$ is covered by countably many
  sets on each of which the inverse of $beta$ is given by one of the smooth maps $gamma$. A smooth map
  is locally Lipschitz and does not raise the Hausdorff dimension. So the Hausdorff dimension of $E$
  is at most $n(n-1) + 2n$.
]

== Special cases and related work

@fig-hyp-param shows the real parameters. At $g = 0$ the family is rational,
$ Gamma_(i j) = (x_i - x_j + (k-1) epsilon) / (x_i - x_j - epsilon) = 1 + (k epsilon) / (x_i - x_j - epsilon), $ <eq-hyp-rational>
with $n - 1$ parameters modulo scalings.

#example[
  For $(n,k) = (6,3)$, $x_i = 7i$, $epsilon = 1$, $g = 0$ the matrix is
  $ Gamma = mat(
      -2, 5\/8, 4\/5, 19\/22, 26\/29, 11\/12;
      3\/2, -2, 5\/8, 4\/5, 19\/22, 26\/29;
      16\/13, 3\/2, -2, 5\/8, 4\/5, 19\/22;
      23\/20, 16\/13, 3\/2, -2, 5\/8, 4\/5;
      10\/9, 23\/20, 16\/13, 3\/2, -2, 5\/8;
      37\/34, 10\/9, 23\/20, 16\/13, 3\/2, -2) . $
  All its principal $3$-minors vanish, for example
  $ det mat(-2, 5\/8, 4\/5; 3\/2, -2, 5\/8; 16\/13, 3\/2, -2) = -8 + 25/52 + 9/5 + 128/65 + 15/8 + 15/8 = 0 . $
  It is a matrix of a realization of $Delta(6,3)$, and we use it in the proof of
  @thm-hyp-smooth (see also @rem-rational).
] <ex-matrix>

#figure(
  parameters,
  caption: [The parameters of the family @eq-hyp-family. (a) The real $(g_2, g_3)$-plane. Inside
    the curve $g_2^3 = 27 g_3^2$ (shaded) the cubic $4 X^3 - g_2 X - g_3$ has three real roots, outside it has
    one. On the curve the entries of the matrices are, up to scalings, quotients of sines ($g_3 > 0$) or hyperbolic sines ($g_3 < 0$); at the
    origin they are rational. (b) Schematic. For fixed $(vb(x), g)$ the curve
    $epsilon |-> Gamma(vb(x), epsilon, g)$ ends at $G_0$. Modulo scalings its direction there is the
    cochain $c^zeta (vb(x), g)$ of @eq-hyp-czeta; these directions sweep out the cone $Ell_n$ of
    @thm-hyp-cone, of dimension $n + 1$, which is not a linear space for $n >= 6$.],
) <fig-hyp-param>

#remark(name: "integrable systems")[
  The matrix $[sigma(x_i - x_j + theta) \/ sigma(x_i - x_j - eta)]$ is, up to multiplication by
  diagonal matrices on both sides and a scalar, the Lax matrix of the elliptic Ruijsenaars–Schneider system [RS86], [Rui87]
  in the form of Krichever and Zabrodin [KZ95, (3.9)], and by [KZ95, Thm 3.1, (3.5)] the sum
  of its principal $k$-minors has the factor $sigma(theta - (k-1) eta)$. That every single
  principal $k$-minor vanishes at $theta = (k-1) eta$ follows from @eq-hyp-frob, and also from
  [KZ95, Thm 3.1], since the velocities there are arbitrary. In the literature that we looked at we
  did not find a connection to hypersimplices or to the varieties of [Whe15].
] <rem-hyp-is>
