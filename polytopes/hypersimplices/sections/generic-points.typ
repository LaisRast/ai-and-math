#import "../preamble.typ": *
#import "../figures/reduction.typ": reduction

= Generic points of the family <sec-hyp-smooth>

#theorem(name: "generic points")[
  Let $3 <= k <= n-3$. There is a proper closed analytic subset $B$ of $Pi_n$, invariant under the
  scalings, such that for
  $p in Pi_n without B$ the scheme $V_(n,k)$ is smooth of dimension $3n$ at $Gamma(p)$, with tangent
  space $im dd Gamma(p)$. Consequently, for real $p in Pi_n without B$ such that $Gamma(p)$ is a
  hypersimplex matrix, $V_(n,k)(bb(R))$ is a manifold of dimension $3n$ near $Gamma(p)$,
  every hypersimplex matrix near $Gamma(p)$ is $Gamma(p')$ for a real $p'$ near $p$, and
  $rk dd f(Gamma(p)) = n^2 - 3n$.
] <thm-hyp-smooth>

Here a scaling acts on $Pi_n$ by multiplying $vb(t)$ and $vb(t)'$ by vectors with non-zero entries.

#proof(title: [Proof of @thm-hyp (c), given @thm-hyp-smooth])[
  Let $U$ be the set of real $(vb(x), epsilon, g)$ for which $Gamma(vb(x), epsilon, g)$ is a matrix of a realization, that is,
  a hypersimplex matrix. It is open, since $M_(n,k)$ is open in $V_(n,k)(bb(R))$ (@lem-hyp-model (1)) and $Gamma$ is continuous, and not empty by
  @prop-hyp-family (2). Since the set $B$ of @thm-hyp-smooth is invariant under scalings, it is determined by the closed
  set $B'$ of the $(vb(x), epsilon, g)$ with $(vb(1), vb(1), vb(x), epsilon, g) in B$. A proper analytic subset of the
  connected manifold $Pi_n$ contains no open set of real points, so $B' inter U$ is nowhere dense in $U$. For a point of $U without B'$ and a
  realization $P$ with this matrix, @prop-hyp-compare and @thm-hyp-smooth say that the realization space is near $P$
  a manifold of dimension $3n - (2n-1) + (n^2 - 1) = n^2 + n$, that $corank J = binom(n,k) - (n^2 - 3n)$, and that every realization near $P$ has a matrix
  $Gamma(p')$ with a real $p' = (vb(t), vb(t)', vb(x)', epsilon', g')$ and positive $vb(t), vb(t)'$, hence also the matrix $Gamma(vb(x)', epsilon', g')$.
]

The proof of @thm-hyp-smooth reduces all pairs $(n,k)$ to $(6,3)$ by two operations:
inversion of the matrix, which exchanges $k$ and $n - k$, and restriction to principal
submatrices, which are the matrices of the facets $F^0_i$ (@fig-hyp-reduction).

#definition[
  Let $2 <= k <= n - 2$. Let $B_(n,k)$ be the set of $p in Pi_n$ at which the Zariski tangent space of $V_(n,k)$ at
  $Gamma(p)$, the kernel of $dd f (Gamma(p))$, has dimension greater than $3n$. It is a closed analytic subset, invariant under
  scalings. We say that $TT(n,k)$ holds if $B_(n,k) != Pi_n$, that is, if the tangent space
  has dimension at most $3n$ at one point $Gamma(p)$, $p in Pi_n$.
] <def-T>

#lemma[
  Let $n >= 6$ and $3 <= k <= n - 3$. If $TT(n,k)$ holds, then the conclusions of @thm-hyp-smooth hold for $(n,k)$.
] <lem-T>

#proof[
  Let $B$ be the union of $B_(n,k)$ and the set where
  $rk dd Gamma < 3n$. By @prop-hyp-family (3) it is a proper closed analytic subset; it is invariant under scalings. For $p in Pi_n without B$
  the space $im dd Gamma(p)$ is contained in the tangent space, has dimension $3n$, and so is equal to it. The image of a neighbourhood of $p$
  under $Gamma$ is a complex manifold of dimension $3n$ in $V_(n,k)(bb(C))$. So the local ring of $V_(n,k)$ at
  $Gamma(p)$ has dimension at least $3n$ and a tangent space of dimension $3n$; it is regular of dimension $3n$. The rank of $dd f (Gamma(p))$ is $n^2 - 3n$.

  Let $p$ be real. The real map $Gamma$ has the same rank $3n$, so the image of a neighbourhood of $p$
  is a manifold of dimension $3n$ inside $V_(n,k)(bb(R))$. On the other hand $V_(n,k)(bb(R))$ lies near $Gamma(p)$ in a manifold of
  dimension $3n$, defined by $n^2 - 3n$ of the minors with independent differentials. So the two coincide near $Gamma(p)$.
]

#lemma(name: "inversion")[
  Let $2 <= k <= n-2$. For generic $p = (vb(t), vb(t)', vb(x), epsilon, g) in Pi_n$ the matrix $Gamma(p)$
  for the parameter $k$ is invertible, and its inverse is of the form
  $diag(vb(u)) thin Gamma(vb(x), -epsilon, g) thin diag(vb(u)')$ with $vb(u), vb(u)' in (bb(C)^*)^n$, where
  $Gamma(vb(x), -epsilon, g)$ is formed for the parameter $n - k$. Hence $TT(n,k)$ holds iff $TT(n, n-k)$ holds.
] <lem-hyp-inv>

#proof[
  We may assume $vb(t) = vb(t)' = vb(1)$. Then $Gamma(p) = [phi_theta (x_i - y_j)]$ with $y_j = x_j + epsilon$ and $theta = k epsilon$. By
  @eq-hyp-frob with $e = -n epsilon$, its determinant has the factor $sigma(theta + e) = sigma((k - n) epsilon)$ and is
  generically non-zero. The minor of $Gamma(p)$ without row $i$ and column $j$ is given by the same
  formula for $n - 1$ points, with $theta + e$ replaced by $theta + e - x_i + y_j$. In the
  quotient of the two determinants every factor depends on $i$ alone or on $j$ alone, except
  $ sigma(y_j - x_i + theta + e) / sigma(y_j - x_i)
    = sigma(x_j - x_i + (n - k - 1)(-epsilon)) / sigma(x_j - x_i - (-epsilon)) = Gamma(vb(x), -epsilon, g)_(j i), $
  where the last matrix is the one for the parameter $n - k$. (The signs $(-1)^(i+j)$ are also products of a function of $i$ and a function of $j$.)
  So $(Gamma(p)^(-1))_(j i)$ is this number times a function of $i$ times a function of $j$, which is the first claim. In other words, $Gamma(p)^(-1)$ is $Gamma(tilde(p))$ for the
  parameter $n - k$ and $tilde(p) = (vb(u), vb(u)', vb(x), -epsilon, g) in Pi_n$.

  By
  Jacobi's identity $det (G^(-1))_(I I) = det G_(I^c I^c) \/ det G$, inversion is an isomorphism
  of the schemes $V_(n,k)$ and $V_(n,n-k)$ on invertible matrices [Whe15, Thm 3], and both are
  invariant under scalings. So for generic $p$ the tangent spaces at $Gamma(p)$ and at the
  matrix for $(vb(x), -epsilon, g)$ and $n - k$ have the same dimension. Since
  $epsilon |-> -epsilon$ maps $Pi_n$ to itself (as $sigma$ is odd) and the sets $B_(n,k)$, $B_(n,n-k)$ are
  closed analytic and invariant under scalings, one of them is all of $Pi_n$ iff the other is.
]

#lemma(name: "restriction")[
  Let $n >= 7$ and $2 <= k <= n - 3$. Then $TT(n-1, k)$ implies $TT(n,k)$.
] <lem-hyp-glue>

#proof[
  For $S subset {1, ..., n}$ let $Pi_S$ be defined as $Pi_(abs(S))$, with indices in $S$, and let
  $res_S: Pi_n -> Pi_S$ forget the coordinates
  $t_i, t'_i, x_i$ with $i in.not S$, so that the matrix of $res_S p$ is the principal
  submatrix $Gamma(p)_(S S)$. The fields @eq-hyp-xi restrict to the corresponding fields on $Pi_S$, and for $S != emptyset$ the
  restriction is injective on their span $K tilde.equiv bb(C)^3$, as these are also linearly independent. Let
  $S_i = {1, ..., n} without {i}$. Choose $p$ such that for all $i != j$ the tangent space of
  $V_(n-1,k)$ at $Gamma(p)_(S_i S_i)$ is the image of the differential of the family on $S_i$, and the kernel of the differential of the family on $S_i inter S_j$ is
  $K$. The first condition holds outside a proper analytic subset by $TT(n-1,k)$ together with @prop-hyp-family (3) for $n - 1$ points, and the second one by
  @prop-hyp-family (3) for $n - 2 >= 5$ points and $k <= n - 3$. Such $p$ exist, because the maps $res_S$
  are surjective submersions.

  Let $X$ be a tangent vector of $V_(n,k)$ at $Gamma(p)$. The minors $f_I$ with $I subset S_i$
  involve only entries in $S_i times S_i$. So the restriction of $X$ to $S_i times S_i$ is
  tangent to $V_(n-1,k)$, and is the image of a tangent vector $eta_i$ of $Pi_(S_i)$. On
  $S_i inter S_j$ the vectors $eta_i$ and $eta_j$ have the same image, so $eta_i - eta_j$ restricts to the restriction of a unique
  element $theta_(i j)$ of $K$. On triple intersections we get
  $theta_(i j) + theta_(j l) + theta_(l i) = 0$, so $theta_(i j) = theta_i - theta_j$ for some
  $theta_i in K$. After subtracting $theta_i$ from $eta_i$, the vectors $eta_i$ agree on all
  intersections and are the restrictions of one tangent vector $eta$ of $Pi_n$. Every entry of
  an $n times n$ matrix lies in some $S_i times S_i$, so $X = dd Gamma(p)(eta)$. Hence the tangent
  space at $Gamma(p)$ is $im dd Gamma(p)$, of dimension at most $3n$.
]

#proof(title: [Proof of @thm-hyp-smooth])[
  _Computed:_ at the rational point $x_i = 7 i$, $epsilon = 1$, $g = 0$ of @eq-hyp-rational, that is, at the matrix of @ex-matrix, the
  Jacobian of the $20$ principal $3$-minors has rank $18$, exactly
  (`code/family.py 6 3`; and with independent code
  `code/independent_checks.py tan 6 3`, also at a second point). So the tangent space has
  dimension $36 - 18 = 18 = 3n$ there, and $TT(6,3)$ holds. By @lem-hyp-glue, $TT(n,3)$ holds for all $n >= 6$,
  hence $TT(n, n-3)$ by @lem-hyp-inv, in particular $TT(k+3, k)$ for all $k >= 3$, and by @lem-hyp-glue
  again $TT(n,k)$ for all $n >= k + 3$. Now @lem-T gives the theorem.
]

#figure(
  reduction,
  caption: [The proof of @thm-hyp-smooth. A dot $(n, k)$, $3 <= k <= n - 3$, stands for the statement
    $TT(n,k)$. It holds for $(6, 3)$ by computation (red); solid arrows are @lem-hyp-glue
    (restriction, $TT(n-1,k) => TT(n,k)$), and dashed arrows are @lem-hyp-inv (inversion,
    $TT(n,3) => TT(n, n-3)$, the reflection in the dotted line $k = n\/2$).],
) <fig-hyp-reduction>

#remark(name: "explicit rational realizations, computed")[
  For $(n,k) = (6,3)$, $(7,3)$, $(8,3)$, $(8,4)$, $(9,3)$, $(9,4)$, $(10,3)$, $(10,4)$,
  $(10,5)$, $(11,4)$ the rational matrix @eq-hyp-rational with $x_i = 7i$, $epsilon = 1$ is itself
  a hypersimplex matrix with $rk dd f = n^2 - 3n$ (computed exactly,
  `code/family.py n k`; for
  $(6,3)$ and $(7,3)$ the ranks were also computed with independent code). These are explicit rational realizations of $Delta(n,k)$ at which
  $R0$ is a smooth manifold of dimension $n^2 + n$. Indeed, the matrix lies in $Gamma(Pi_n)$,
  whose Zariski closure is irreducible, of dimension at least $3n$ by @prop-hyp-family (3), and contained in $V_(n,k)(bb(C))$. So
  $V_(n,k)(bb(C))$ has dimension at least $3n$ at this matrix, while the Zariski tangent space has
  dimension $3n$. So $V_(n,k)$ is smooth of dimension $3n$ there, its real points form near the matrix the manifold defined by $n^2 - 3n$ of the minors, and
  @prop-hyp-compare applies.
] <rem-rational>
