#import "../preamble.typ": *
#import "../figures/triangle.typ": triangle
#import "../figures/fibre.typ": fibre

= The cone $cal(Q)_n$ <sec-hyp-cone>

== The dimension of the cone

The elliptic family gives points of $cal(Q)_n$: by @lem-hyp-dir (1) its directions at $G_0$ are the
cochains $c^zeta (vb(x), g)$ of @def-hyp-czeta, and these satisfy the conditions by a classical identity.

#lemma(name: "Frobenius–Stickelberger [FS80, §2, (9.)]; [WW27, §20.41, Ex. 1]")[
  If $u + v + w = 0$, then $(zeta(u) + zeta(v) + zeta(w))^2 = ℘(u) + ℘(v) + ℘(w)$. So
  $c^zeta (vb(x), g) in cal(Q)_n$, with the edge sum $s_(i j) = ℘(x_i - x_j)$.
] <lem-hyp-fs>

#proof[
  Let $g_2^3 != 27 g_3^2$ and $v in.not Lambda$; the general case follows by continuity. For fixed $v$ the
  difference of the two sides is an elliptic function of $u$, since
  $zeta(u) + zeta(-u-v)$ is one. At $u = 0$ we have
  $zeta(u) + zeta(v) + zeta(-u-v) = u^(-1) + u thin ℘(v) + O(u^2)$, so the left side is
  $u^(-2) + 2 ℘(v) + O(u)$, and so is the right side. Thus the difference is regular and zero
  at $u = 0$, and by symmetry at $u = -v$. It has no other poles, so it is constant, equal to $0$.
]

#remark[
  The condition that defines $cal(Q)_n$ is a discrete version of the functional
  equation $(phi(u) + phi(v) + phi(w))^2 = psi(u) + psi(v) + psi(w)$ for $u + v + w = 0$.
  Its solutions with odd $phi$ are $phi = alpha zeta + beta u$; this is due to Calogero [Cal75], and we quote it from
  [BP96, (4)–(6)].
]

#definition[
  $Ell_n subset cal(Q)_n$ is the Zariski closure of the set of all cochains $c^zeta (vb(x), g)$,
  where $g in bb(C)^2$ with $g_2^3 != 27 g_3^2$ and $vb(x) in bb(C)^n$ has distinct entries modulo
  $Lambda$.
] <def-hyp-ell>

By the homogeneity of $zeta$ the set $Ell_n$ is a cone. Since $zeta$ is continuous in $g$, the
cochains $c^zeta (vb(x), g)$ with $g_2^3 = 27 g_3^2$ and $sigma(x_i - x_j) != 0$ for $i != j$ also
lie in $Ell_n$.

#theorem(name: [the cone $cal(Q)_n$])[
  (a) For every $n >= 4$, every irreducible component of $cal(Q)_n$ has dimension at most
  $n + 1$.

  (b) For $n >= 5$, $Ell_n$ is an irreducible component of $cal(Q)_n$ of dimension $n+1$, and
  it is the only irreducible component of dimension $n + 1$.
] <thm-hyp-cone>

So $dim cal(Q)_n = n + 1$ for all $n >= 5$. Both parts are proved by hand, in the rest of this
section. We first draw the conclusion for the realization space.

#corollary[
  Let $3 <= k <= n-3$. Then $dim_(G_0) V_(n,k)(bb(R)) = dim_(G_0) V_(n,k)(bb(C)) = 3n$, and the
  dimension of the realization space of $Delta(n,k)$ modulo projective transformations at the
  standard hypersimplex is $n + 1$. The tangent cone at $G_0$ of every irreducible component
  of dimension $3n$ of $V_(n,k)(bb(C))$ through $G_0$ is, as a set,
  ${X in ker L : delta A in Ell_n} tilde.equiv Ell_n times bb(C)^(2n-1)$, where $A$ is the
  antisymmetric part of $X$. It is not a linear
  space.
] <cor-hyp-dim>

#proof[
  By @prop-hyp-family (2), (3) there are real parameters $p$ with $Gamma(p)$ arbitrarily close to
  $G_0$ at which the real-analytic map $Gamma$ has rank $3n$. Near such points
  $V_(n,k)(bb(R))$ contains a manifold of dimension $3n$, so $dim_(G_0) V_(n,k)(bb(R)) >= 3n$.
  The upper bound is @lem-hyp2 and @thm-hyp-cone (a). The dimension modulo projective
  transformations is $3n - (2n-1)$ by @prop-hyp-compare. The tangent cone of a component of
  dimension $3n$ has pure dimension $3n$ and lies in the preimage of $cal(Q)_n$ in $ker L$, in which the
  only irreducible closed subset of dimension $3n$ is the preimage of $Ell_n$, by @thm-hyp-cone.

  It remains to show that $Ell_n$ is not a linear space.
  Restriction to six of the points is linear and maps $Ell_n$ onto a dense subset of $Ell_6$,
  so it suffices that $Ell_6$ is not a linear space. We label the points $0, ..., 5$. At $g = 0$ we have $zeta(u) = u^(-1)$, and the cochains
  $c = c^zeta (vb(x), 0)$ and $c' = c^zeta (vb(x)', 0)$ for
  $vb(x) = (0, 1, 2, 3, 4, 5)$ and $vb(x)' = (0, 1, 3, 7, 15, 31)$ lie in $Ell_6$. With the function
  $nu$ of @ex-octa a direct computation gives $sum_T nu_T (c_T + c'_T)^2 = 1 \/ 1260$. By @eq-hyp-octa the sum
  $c + c'$ is not in $cal(Q)_6 supset Ell_6$.
]

This proves @thm-hyp (b). The corollary also shows that the components of dimension $3n$ of
$V_(n,k)(bb(C))$ are singular at $G_0$. We do not know whether $R0(Delta(n,k))$ is a topological manifold near the
standard hypersimplex.

*The idea of the proof of @thm-hyp-cone.* Fix a base vertex $0$. A closed cochain on the points $0, 1, ..., m$ is given by
the antisymmetric matrix $a_(i j) = c_(0 i j)$, and the conditions become equations in the
$a_(i j)$ and one auxiliary number $s_i$ for each vertex. Adding a further point $m + 1$
means choosing $y_i = a_(i, m+1)$ and one number $tau = s_(m+1)$, and for every pair $i, j$
the new equation says that, for fixed $tau$, $y_j$ is a Möbius function of $y_i$. Going
around a triangle we get a Möbius map $y_1 |-> y_2 |-> y_3 |-> y_1$ (@fig-hyp-triangle), which has at most two
fixed points unless it is the identity, and it is the identity for at most one $tau$. So
every fibre of the map that forgets the last point has dimension at most $1$, and (a) follows
by induction. For (b) we show that the two fixed points are given by two points of a cubic curve.

== A base vertex

Let $E_(i j l)(a) = a_(i j) a_(j l) + a_(j l) a_(l i) + a_(l i) a_(i j)$, a symmetric function of
$i, j, l$, and let $Qt_m$ be the set of all pairs $(a, s)$ of an antisymmetric $m times m$
matrix $a$ and a vector $s in bb(C)^m$ with

$ E_(i j l)(a) + s_i + s_j + s_l = 0 quad "for all triples" {i, j, l} subset {1, ..., m}. $ <eq-hyp-base>

#lemma(name: "base vertex")[
  Let $n = m + 1 >= 4$ and let $c$ be a closed cochain on the points $0, ..., m$, with
  $a_(i j) = c_(0 i j)$. Then $c in cal(Q)_n$ iff $(a, s) in Qt_m$ for some $s$. In that case
  $c^2$ is the edge sum of $s_(0 i) = s_i$ and $s_(i j) = a_(i j)^2 - s_i - s_j$. For $m >= 4$
  the vector $s$ is a linear function of the numbers $E_(i j l)(a)$, and $(a, s) |-> c$ is an
  isomorphism of varieties $Qt_m -> cal(Q)_n$.
] <lem-hyp-base>

#proof[
  Closedness on $0, i, j, l$ gives $c_(i j l) = a_(i j) + a_(j l) + a_(l i)$. Let $c^2$ be the
  edge sum of $s$, and $s_i = s_(0 i)$. The triples $0 i j$ say
  $a_(i j)^2 = s_i + s_j + s_(i j)$. The triples $i j l$ say
  $(a_(i j) + a_(j l) + a_(l i))^2 = s_(i j) + s_(j l) + s_(i l)$; the left side is
  $a_(i j)^2 + a_(j l)^2 + a_(l i)^2 + 2 E_(i j l)(a)$ and the right side is
  $a_(i j)^2 + a_(j l)^2 + a_(l i)^2 - 2 (s_i + s_j + s_l)$. This is @eq-hyp-base, and the argument
  can be reversed. For $m >= 4$ the inclusion matrix $W_(1,3)$ of points in triples is injective, so
  $s$ is determined by @eq-hyp-base.
]

Now let $(a, s) in Qt_m$. A point of $Qt_(m+1)$ over it is given by $y_i = a_(i, m+1)$ and
$tau = s_(m+1)$, and @eq-hyp-base for the triple ${i, j, m+1}$ reads
$a_(i j) y_j - y_j y_i - y_i a_(i j) + s_i + s_j + tau = 0$, that is

$ (y_i - a_(i j)) (y_j + a_(i j)) = tau - s_(i j) quad "for all" i != j, wide s_(i j) = a_(i j)^2 - s_i - s_j. $ <eq-hyp-ext>

So the fibre of the projection $pi: Qt_(m+1) -> Qt_m$ over $(a, s)$ is the set of
$(y_1, ..., y_m, tau) in bb(C)^(m+1)$ with @eq-hyp-ext.

== Three points and Möbius maps

#figure(
  triangle,
  caption: [Schematic. The equations of the fibre of $pi$ for three of the points $1, ..., m$ and
    the new point $m + 1$. On the edge $i j$ of the triangle, @eq-hyp-ext relates $y_i$ and $y_j$, and for fixed $tau$ with
    $tau != s_(i j)$ it makes $y_j$ a Möbius function of $y_i$; going around the triangle gives
    the Möbius map $phi_tau = phi_3 phi_2 phi_1$ of the proof of @lem-hyp-triangle, whose fixed
    points determine $(y_1, y_2, y_3)$.],
) <fig-hyp-triangle>

#lemma(name: "triangle")[
  Let $alpha, beta, gamma, h_1, h_2, h_3 in bb(C)$ be arbitrary, $kappa_e = tau - h_e$ for $e = 1, 2, 3$, and
  $ Sigma = {(y_1, y_2, y_3, tau) in bb(C)^4 : (y_1 - alpha)(y_2 + alpha) = kappa_1, thick
    (y_2 - beta)(y_3 + beta) = kappa_2, thick (y_3 - gamma)(y_1 + gamma) = kappa_3}. $
  Let $Sigma_tau$ be the set of points of $Sigma$ with a fixed value of $tau$.

  (1) $dim Sigma_tau <= 1$ for every $tau$, and $dim Sigma <= 1$.

  (2) $Sigma_tau$ has at most two points for all $tau in.not {h_1, h_2, h_3, tau^*}$, where
  $tau^* = h_2 - beta^2 - (alpha beta + beta gamma + gamma alpha)$.

  (3) If exactly one of $kappa_1, kappa_2, kappa_3$ vanishes at $tau$, then $Sigma_tau$ has at
  most two points.

  (4) If $alpha = a_(1 2)$, $beta = a_(2 3)$, $gamma = a_(3 1)$ and
  $h_1 = s_(1 2)$, $h_2 = s_(2 3)$, $h_3 = s_(3 1)$ for a point $(a, s) in Qt_3$, then $Sigma_tau$
  is infinite only if two of $s_(1 2), s_(2 3), s_(3 1)$ are equal to $tau$, or
  $tau = s_1 = s_2 = s_3$.
] <lem-hyp-triangle>

#proof[
  _First part of (1)._ Fix $tau$. Let $C_1$ be the plane curve $(y_1 - alpha)(y_2 + alpha) = kappa_1$. The second
  equation is a non-trivial linear equation for $y_3$ unless $y_2 = beta$, and the third
  unless $y_1 = -gamma$. So the projection $Sigma_tau -> C_1$ has finite fibres except over
  the point $(-gamma, beta)$, over which the fibre is contained in a line. Hence $dim Sigma_tau <= 1$.

  _(2)._ Let $kappa_1 kappa_2 kappa_3 != 0$. Then $y_1 != alpha$ and
  $y_2 = -alpha + kappa_1 \/ (y_1 - alpha) = phi_1 (y_1)$ for the Möbius transformation $phi_1$
  with matrix $M_1$ below; likewise $y_3 = phi_2 (y_2)$ and $y_1 = phi_3 (y_3)$ with $M_2$, $M_3$
  defined in the same way from $(beta, kappa_2)$ and $(gamma, kappa_3)$. We have
  $det M_e = -kappa_e$ and
  $ M_1 = mat(-alpha, alpha^2 + kappa_1; 1, -alpha), quad
    kappa_3 M_3^(-1) = mat(gamma, gamma^2 + kappa_3; 1, gamma), quad
    M_2 M_1 = mat(alpha beta + beta^2 + kappa_2, *; -(alpha + beta), *). $
  (The second column of $M_2 M_1$ is not needed.)
  A point of $Sigma_tau$ is determined by $y_1$, which is a fixed point of
  $phi_tau = phi_3 phi_2 phi_1$. If $phi_tau$ is not the identity, there are at most two fixed
  points. If $phi_tau$ is the identity, then $M_2 M_1$ is a multiple of $kappa_3 M_3^(-1)$. The
  lower left entries show that the factor is $-(alpha + beta)$, and then the upper left
  entries give $alpha beta + beta^2 + kappa_2 = -(alpha + beta) gamma$, which is
  $tau = tau^*$. This proves (2).

  _Second part of (1)._ On an irreducible component of
  $Sigma$ either $tau$ is constant, and the first part applies, or the fibres of $tau$ are finite outside four values.

  _(3)._ By the cyclic symmetry of the equations we may assume $kappa_1 = 0 != kappa_2 kappa_3$. Then $y_1 = alpha$ or $y_2 = -alpha$. As before,
  the second and third equation make $y_3$ a function of $y_2$ and conversely, and $y_1$ a
  function of $y_3$ and conversely. So each of the two alternatives gives at most one point.

  _(4)._ By (3) and the proof of (2), if $Sigma_tau$ is infinite, then two of the $kappa_e$
  vanish, or none vanishes and $phi_tau$ is the identity, so $tau = tau^*$. Here
  $h_2 = beta^2 - s_2 - s_3$ and $alpha beta + beta gamma + gamma alpha = E_(1 2 3)(a) = -(s_1 + s_2 + s_3)$,
  so $tau^* = s_1$. The maps $phi_1 phi_3 phi_2$ and $phi_2 phi_1 phi_3$ are conjugate to
  $phi_tau$, so they are the identity as well, and the same computation for them gives $tau = s_2$ and $tau = s_3$.
]

#lemma(name: "fibres")[
  Let $m >= 3$. Every fibre of $pi: Qt_(m+1) -> Qt_m$ has dimension at most $1$.
] <lem-hyp-fibre>

#proof[
  Suppose that a fibre contains an irreducible closed subset $Z$ of dimension at least $2$. The functions
  $y_1, ..., y_m, tau$ generate the function field of $Z$, so two of them are algebraically
  independent on $Z$. Both are among $y_i, y_j, y_l, tau$ for a suitable triple. The
  projection of $Z$ to these four coordinates then has dimension at least $2$. But by @eq-hyp-ext
  for the pairs $i j$, $j l$, $l i$ it lies in the set $Sigma$ of @lem-hyp-triangle for
  $alpha = a_(i j)$, $beta = a_(j l)$, $gamma = a_(l i)$ and $h_1 = s_(i j)$, $h_2 = s_(j l)$,
  $h_3 = s_(l i)$, which has dimension at most $1$.
]

#proof(title: [Proof of @thm-hyp-cone (a)])[
  We show by induction that every irreducible component of $Qt_m$ has dimension at most
  $m + 2$, for $m >= 3$. By @lem-hyp-base this gives (a), since $cal(Q)_n$ is the image of
  $Qt_(n-1)$. The variety $Qt_3$ is the graph of $s_3 = -E_(1 2 3)(a) - s_1 - s_2$ over
  $bb(C)^5$. Let $cal(X)$ be an irreducible component of $Qt_(m+1)$ and $cal(Y)$ the closure of $pi(cal(X))$,
  an irreducible closed subset of $Qt_m$, which is contained in a component. So
  $dim cal(Y) <= m + 2$. The image $pi(cal(X))$ contains a non-empty open subset $cal(Y)_0$ of $cal(Y)$. By the
  theorem on the dimension of fibres [Sha13, Thm 1.25], applied to the surjective map
  $cal(X) inter pi^(-1)(cal(Y)_0) -> cal(Y)_0$, and @lem-hyp-fibre, $dim cal(X) <= dim cal(Y) + 1 <= (m + 1) + 2$.
]

== The elliptic component

Let $cal(W)_m$ be the variety of all
$(g, P_1, ..., P_m)$ with $g in bb(C)^2$ and $P_i = (X_i, Y_i)$ a point of the cubic
$Y^2 = 4 X^3 - g_2 X - g_3$, and $cal(W)_m^circle.small$ the open subset where $g_2^3 != 27 g_3^2$
and the $X_i$ are distinct. For a point of $cal(W)_m^circle.small$ let

$ a_(i j) = (Y_i + Y_j) / (2 (X_i - X_j)), wide s_i = X_i. $ <eq-hyp-ellpar>

#lemma(name: "elliptic cochains in the coordinates of a base vertex")[
  Let $m >= 3$ and $n = m + 1$. For $X_i = ℘(u_i)$, $Y_i = ℘'(u_i)$ and $u_i = x_i - x_0$ the pair $(a, s)$ of
  @eq-hyp-ellpar belongs to the cochain $c^zeta (vb(x), g)$, and $s_(i j) = ℘(u_i - u_j)$. So
  @eq-hyp-ellpar maps $cal(W)_m^circle.small$ to $Qt_m$, and $Ell_n$ is the closure of the image of
  $cal(W)_m^circle.small$ in $cal(Q)_n$. It is irreducible, of dimension at most $n + 1$, and
  of dimension $n + 1$ for $n >= 5$.
] <lem-hyp-ellpar>

#proof[
  By @lem-hyp-fs, $c^zeta (vb(x), g)^2$ is the edge sum with $s_i = s_(0 i) = ℘(u_i)$ and
  $s_(i j) = ℘(u_i - u_j)$, and
  $ a_(i j) = c^zeta_(0 i j) = zeta(-u_i) + zeta(u_i - u_j) + zeta(u_j) $
  equals @eq-hyp-ellpar by the addition formula
  $zeta(u + v) - zeta(u) - zeta(v) = 1/2 (℘'(u) - ℘'(v)) \/ (℘(u) - ℘(v))$ [WW27, §20.53, Ex. 2] for
  $u = u_i$, $v = -u_j$. By @lem-hyp-base the pair lies in $Qt_m$. For $g_2^3 != 27 g_3^2$ every point of the cubic is of the
  form $(℘(u), ℘'(u))$ with $u in.not Lambda$. So the image of $cal(W)_m^circle.small$ consists of the cochains
  $c^zeta (vb(x), g)$ for which the $℘(x_i - x_0)$ are distinct, and these are dense among all the cochains in
  @def-hyp-ell. The variety $cal(W)_m^circle.small$ is the image of a connected complex manifold,
  the set of all $(g, u_1, ..., u_m)$ with $g_2^3 != 27 g_3^2$, $u_i in.not Lambda$ and distinct $℘(u_i)$. So it is
  irreducible, of dimension $m + 2 = n + 1$, and so $Ell_n$ is irreducible of
  dimension at most $n + 1$. For $n >= 5$ the rank $n + 1$ in @lem-hyp-dir (2) at a point with
  $g = 0$ persists at nearby points with $g_2^3 != 27 g_3^2$, so the dimension is $n + 1$.
]

#proof(title: [Proof of @thm-hyp-cone (b)])[
  By (a) and @lem-hyp-ellpar, $Ell_n$ is a component for $n >= 5$. We show by induction on $n$ that it is the only one of
  dimension $n + 1$. For $n = 5$ we have $cal(Q)_5 = Z^2_5$ of
  dimension $6$, so $Ell_5 = cal(Q)_5$. Let $m = n - 1 >= 4$, assume the claim for $n$, and identify $Qt_m$ with
  $cal(Q)_n$ and $Qt_(m+1)$ with $cal(Q)_(n+1)$ (@lem-hyp-base). Let
  $cal(X)$ be a component of $Qt_(m+1)$ of dimension $m + 3$, let $cal(Y)$ be the closure of $pi(cal(X))$, and let $cal(Y)_0 subset pi(cal(X))$ be open and dense in $cal(Y)$. As in
  the proof of (a), $dim cal(Y) = m + 2$, so $cal(Y) = Ell_n$ by the assumption.
  Every component of a fibre of $cal(X) inter pi^(-1)(cal(Y)_0) -> cal(Y)_0$ has dimension at
  least $dim cal(X) - dim cal(Y) = 1$ [Sha13, Thm 1.25]. So every point of $cal(X)$ over $cal(Y)_0$ lies on an irreducible curve
  $Z subset cal(X)$ in a fibre of $pi$.

  Let $cal(U) subset Ell_n$ be the set of images under @eq-hyp-ellpar of the points of $cal(W)_m^circle.small$
  for which $s_(i j), s_(j l), s_(l i)$ are pairwise distinct for every triple. Since
  $s_(i j) = ℘(u_i - u_j)$, these points form
  a non-empty open subset of $cal(W)_m^circle.small$. So $cal(U)$ contains a dense open subset $cal(U)'$ of
  $Ell_n$, which we choose inside $cal(Y)_0$, and $cal(X) inter pi^(-1)(cal(U)')$ is dense in $cal(X)$. We claim that for $(a, s) in cal(U)$ every
  irreducible curve $Z$ in the fibre over $(a, s)$ lies in $Ell_(n+1)$. Then
  $cal(X) subset Ell_(n+1)$, and $cal(X) = Ell_(n+1)$, as both are irreducible components.

  To prove the claim we show (i) that $tau$ is not constant on $Z$, (ii) that for almost all $tau_0$ the
  fibre has at most two points with $tau = tau_0$, and (iii) that two such points come from the
  cubic (@fig-hyp-fibre).

  (i) Suppose that $tau$ is constant on $Z$. Then some $y_i$ is not constant, and
  for $j, l != i$ the projection of $Z$ to $(y_i, y_j, y_l)$ is an infinite subset of a set
  $Sigma_tau$. This contradicts @lem-hyp-triangle (4), because $s_(i j), s_(j l), s_(l i)$ are distinct and
  $s_i = X_i$, $s_j = X_j$ are distinct.

  (ii) For all but finitely many $tau_0$ the points of the fibre with $tau = tau_0$ have
  at most two values of $(y_1, y_2, y_3)$ by @lem-hyp-triangle (2), and $y_r$ is determined by $y_1$
  through @eq-hyp-ext for the pair $1, r$ if $tau_0 != s_(1 r)$. So there are at most two such points.

  (iii) Let $(a, s)$ be the image of $(g, P_1, ..., P_m)$. For every point $P = (tau_0, Y)$ of
  the same cubic with $tau_0 in.not {X_1, ..., X_m}$, the image of $(g, P_1, ..., P_m, P)$ is a
  point of the fibre with $tau = tau_0$ and $y_1 = (Y_1 + Y) \/ (2 (X_1 - tau_0))$. For generic
  $tau_0$ we have $Y != 0$, and the two points $(tau_0, plus.minus Y)$ give two different points of the fibre, which
  by (ii) are all its points with $tau = tau_0$.

  By (i), $Z$ has points with $tau = tau_0$ for all but finitely many $tau_0$, and by (ii) and
  (iii) almost all of these lie in the image of $cal(W)_(m+1)^circle.small$. So a dense subset of $Z$ lies in the
  closed set $Ell_(n+1)$.
]

#figure(
  placement: auto,
  fibre,
  caption: [The points with $tau = tau_0$ in the fibre of $pi: Qt_4 -> Qt_3$ over the point $(a, s)$
    that @eq-hyp-ellpar gives for $g = (4, 0)$ and three points $P_1, P_2, P_3$. (a) The cubic with $P_1, P_2, P_3$ and
    the two points $(tau_0, plus.minus Y)$. (b) The Möbius map
    $phi_tau$ of @lem-hyp-triangle for the triangle $1, 2, 3$. For $tau = tau_0 = 2.4$ (solid) its two fixed
    points are $y_1 = (Y_1 plus.minus Y) \/ (2 (X_1 - tau_0))$, as in step (iii) of the proof of @thm-hyp-cone (b). For
    $tau = 0.5$ (dashed), where the cubic has no real point, $phi_tau$ has no real fixed point.],
) <fig-hyp-fibre>
