#import "notation.typ": *

= The toric $g$-polynomial and face numbers <p4-sec-face-numbers>

== The toric $g$-polynomial of an elementary polytope <p4-sec-toric>

We recall the definition of Stanley [Sta87]. For a $d$-polytope $P$, $d >= 0$, and for the empty face, whose dimension is $-1$, the polynomials $g(P, x)$ and $h(P, x)$ are defined by $g(emptyset, x) = 1$ and
$ h(P, x) = sum_(Theta) g(Theta, x) (x - 1)^(d - 1 - dim Theta) , $ <p4-eq-toric-h>
where $Theta$ runs over all proper faces of $P$ including $emptyset$, and $g(P, x)$ is the part of degree at most $d\/2$ of $(1 - x) h(P, x)$. Write $h(P, x) = sum_(i = 0)^d h_i x^i$ and $g(P, x) = sum_i g_i x^i$. So $g_0 = 1$, and $g_i = h_i - h_(i - 1)$ for $1 <= i <= d\/2$. By Stanley's theorem $h_i = h_(d - i)$ [Sta87]. The coefficient $g_1 (P) = f_0 (P) - d - 1$ is the number used in @p4-sec-elementary-faces, and $g_2 (P)$ is the number @p4-eq-g2, for $d >= 4$. The $g$-polynomial of a simplex is $1$, and for a polygon with $r$ vertices it is $1 + (r - 3) x$.

#proposition(name: "cuts")[
  Let $Sigma$ be a section of a $d$-polytope $P$, $d >= 3$, with the pieces $Q_1$, $Q_2$. Then
  $ g(P, x) = g(Q_1, x) + g(Q_2, x) - 1 + x . $
  So $g_k$ is additive for all cuts along sections, for every $k >= 2$.
] <p4-prop-g-cuts>

#proof[
  For $d = 2$ let a section be a pair of vertices that are not adjacent; then the formula holds, because an $r$-gon is divided into an $r_1$-gon and an $r_2$-gon with $r_1 + r_2 = r + 2$. We use induction on $d$. Let $d >= 3$ and $y = x - 1$. We compare the sums @p4-eq-toric-h for $P$, $Q_1$, $Q_2$.

  The faces of $Q_k$ in $aff Sigma$ are the simplices on all subsets $sigma subset Sigma$, including $emptyset$ and $Sigma$. The faces of $P$ in $aff Sigma$ are those $sigma != Sigma$ that are faces of $P$. The faces of $P$ that have a vertex outside $aff Sigma$, but only on one side, are the same faces of one of the pieces, and their terms cancel in $h(Q_1) + h(Q_2) - h(P)$. By @p4-lem-section (2), (3) the faces of $P$ with vertices on both sides are the faces $Theta = cl(sigma)$ for the subsets $sigma != Sigma$ of $Sigma$ that are not faces of $P$, and $dim Theta = abs(sigma) >= 2$. By @p4-prop-cut (1) they correspond to one face in each piece. For such a $Theta$ the set $sigma$ is a section of $Theta$ with the
  pieces $Theta inter Q_1$, $Theta inter Q_2$. Indeed, no proper face of $Theta$ contains $sigma$, and for $a in sigma$ there is a facet $G_a$ of $P$ that contains $Sigma without {a}$ but not $a$, so that $Theta inter G_a$ is a proper face of $Theta$ that contains $sigma without {a}$; for $abs(sigma) = 2$ use @p4-lem-section (4). By induction
  $ g(Theta inter Q_1) + g(Theta inter Q_2) - g(Theta) = 1 - x = -y . $
  So
  $ h(Q_1) + h(Q_2) - h(P) &= 2 sum_(sigma subset Sigma) y^(d - abs(sigma)) - sum_(sigma != Sigma "a face") y^(d - abs(sigma)) - sum_(sigma != Sigma "not a face") y^(d - abs(sigma)) \
    &= sum_(sigma subset Sigma) y^(d - abs(sigma)) + 1 = x^d + 1 , $
  because $sum_(sigma subset Sigma) y^(d - abs(sigma)) = (1 + y)^d$. Multiply $h(P) = h(Q_1) + h(Q_2) - 1 - x^d$ by $1 - x$ and take the part of degree at most $d\/2$. Since $1 <= d\/2 < d$, this gives the formula.
]

#proposition[
  For $m >= 4$, $g(hyp(m), x) = 1 + a_m x$ with $a_m = m (m - 3) \/ 2$.
] <p4-prop-g-hypersimplex>

#proof[
  We use induction on $m$. The polytope $hyp(3)$ is a triangle, and $a_3 = 0$. The non-empty proper faces of $hyp(m)$ are the $C = binom(m, 2)$ vertices, for each $2 <= j <= m - 1$ the $m binom(m - 1, j)$ simplices ${i k : k in J}$ with $abs(J) = j$, $i in.not J$, and for each $3 <= j <= m - 1$ the $binom(m, j)$ copies of $hyp(j)$ on the sets of $j$ nodes; the last two kinds have dimension $j - 1$. This follows from the intersections of facets in @p4-sec-hypersimplex. For $j = 3$ the second kind consists of triangles, and the third too. With $y = x - 1$ and $d = m - 1$ we obtain from @p4-eq-toric-h
  $ y dot h(hyp(m), x) = y^m + C y^(m - 1) + m sum_(j = 2)^(m - 1) binom(m - 1, j) y^(m - j) + sum_(j = 3)^(m - 1) binom(m, j) (1 + a_j x) y^(m - j) . $
  The first sum is $y x^(m - 1) - y^m - (m - 1) y^(m - 1)$. For the second we use $sum_(j = 0)^m binom(m, j) y^(m - j) = x^m$ and, since $a_j = binom(j, 2) - j$,
  $ sum_(j = 0)^m a_j binom(m, j) y^(m - j) = C x^(m - 2) - m x^(m - 1) , $
  and subtract the terms for $j = 0, 1, 2, m$, where $a_0 = 0$ and $a_1 = a_2 = -1$. Together
  $ y dot h = & y^m + C y^(m - 1) + m y x^(m - 1) - m y^m - 2 C y^(m - 1) + x^m - y^m - m y^(m - 1) - C y^(m - 2) - 1 \
    & + C x^(m - 1) - m x^m + x (m y^(m - 1) + C y^(m - 2)) - a_m x . $
  With $x = y + 1$ in the term $x (m y^(m - 1) + C y^(m - 2))$ all powers of $y$ cancel, and $m y x^(m - 1) - m x^m = - m x^(m - 1)$. Since $C - m = a_m$, there remains
  $ y dot h = x^m - 1 + a_m (x^(m - 1) - x) . $
  So $(1 - x) h = 1 + a_m x - a_m x^(m - 1) - x^m$. The part of degree at most $(m - 1)\/2$ is $1 + a_m x$.
]

#theorem(name: [Kalai; see [Bra06, Thm 1.4]])[
  Let $P$ be an elementary $d$-polytope, $d >= 3$. Then $g(P, x) = 1 + g_1 (P) x$, and $h(P, x) = 1 + (1 + g_1 (P)) (x + x^2 + ... + x^(d - 1)) + x^d$.
] <p4-thm-g-elementary>

Kalai proved more generally that $g_k (P) = 0$ implies $g_(k + 1) (P) = 0$; the proof is published in [Bra06] and uses the monotonicity of $g$, for polytopes that are not rational together with a theorem of Karu. For elementary polytopes, the statement follows from the decomposition theorem by counting; the decomposition theorem itself rests on [Bra06], through @p4-cor-faces.

#proof[
  For $d = 3$ the degree of $g$ is at most $1$. Let $d >= 4$. By @p4-thm-decomposition, @p4-prop-additive and @p4-prop-g-cuts it is enough to consider the elements of $BB_d$. The $g$-polynomial of a pyramid is that of its base: this is well known, and follows from @p4-eq-toric-h. Indeed, let $n = dim Q$. The proper faces of $e * Q$ are the faces of $Q$, including $Q$, and the $e * Theta$ for the proper faces $Theta$ of $Q$. So by induction on $n$
  $ h(e * Q, x) = (x - 1) h(Q, x) + g(Q, x) + h(Q, x) = x h(Q, x) + g(Q, x) . $
  The symmetry of $h(Q, x)$ gives $(1 - x) h(Q, x) = g(Q, x) - x^(n + 1) g(Q, 1\/x)$; note that for $n$ odd the coefficient of $x^((n + 1)\/2)$ in $(1 - x) h(Q, x)$ is zero. So $(1 - x) h(e * Q, x) = g(Q, x) - x^(n + 2) g(Q, 1\/x)$, and the part of degree at most $(n + 1)\/2$ is $g(Q, x)$. Therefore the iterated pyramids over $3$-polytopes have a $g$-polynomial of degree at most $1$, and those over hypersimplices too by @p4-prop-g-hypersimplex. The statement on $h$ follows from $g_i = h_i - h_(i - 1)$ and $h_i = h_(d - i)$.
]

So all toric numbers of an elementary polytope $P$ and of its polar are determined by $f_0 (P)$ and $f_(d - 1) (P)$.

== Linear relations between the face numbers <p4-sec-relations>

For $1 <= j <= d - 1$ let
$ g_1^j (P) = sum_(dim Theta = j) g_1 (Theta) = f_(0 j) (P) - (j + 1) f_j (P) , $
where $f_(0 j)$ is the number of incident pairs of a vertex and a $j$-face. So $g_1^j (P) >= 0$, with equality if and only if all $j$-faces are simplices, and $g_1^1 (P) = 0$. Let
$ phi_k (n, d) = binom(d, k) n - k binom(d + 1, k + 1) quad (1 <= k <= d - 2) , quad quad phi_(d - 1) (n, d) = (d - 1) n - (d + 1)(d - 2) . $
These are the numbers of $k$-faces of a stacked $d$-polytope with $n$ vertices.

#theorem[
  Let $P$ be an elementary $d$-polytope, $d >= 3$, with $n$ vertices. Then
  $ f_k (P) + g_1^k (P) + g_1^(k + 1) (P) = phi_k (n, d) quad (1 <= k <= d - 2) , quad quad f_(d - 1) (P) + g_1^(d - 1) (P) = phi_(d - 1) (n, d) . $
  In particular $f_k (P) <= phi_k (n, d)$ for $1 <= k <= d - 1$. For $k <= d - 2$ equality holds if and only if all $k$-faces and all $(k + 1)$-faces are simplices, and for $k = d - 1$ if and only if $P$ is simplicial.
] <p4-thm-face-relations>

#proof[
  All faces of $P$ are elementary (@p4-cor-faces). So by @p4-thm-g-elementary, and directly for faces of dimension at most $2$, $g(Theta, x) = 1 + g_1 (Theta) x = (1 + g_1 (Theta)) + g_1 (Theta) (x - 1)$ for all proper faces, with $g_1 (emptyset) = 0$. We compare the coefficients of $(x - 1)^(d - 1 - k)$, $1 <= k <= d - 1$, in @p4-eq-toric-h. On the right hand side the coefficient is $f_k + g_1^k + g_1^(k + 1)$, where the last term is missing for $k = d - 1$. On the left hand side we use the form of $h$ in @p4-thm-g-elementary. With $j = d - 1 - k$ the coefficient is
  $ sum_(i = 0)^d h_i binom(i, j) = sum_(i = 0)^d binom(i, j) + g_1 (P) sum_(i = 1)^(d - 1) binom(i, j) . $
  For $j >= 1$ this is $binom(d + 1, j + 1) + g_1 (P) binom(d, j + 1) = binom(d + 1, k + 1) + (n - d - 1) binom(d, k)$. Since $(d + 1) binom(d, k) = (k + 1) binom(d + 1, k + 1)$, this is $phi_k (n, d)$. For $j = 0$ it is $d + 1 + (d - 1)(n - d - 1) = phi_(d - 1) (n, d)$.
]

#remark[
  Kalai conjectured that for every $d$-polytope the left hand sides in @p4-thm-face-relations are at least the right hand sides, with equality for the elementary polytopes [Kal94, Conj. 17]. For $k = 1$ the difference of the two sides is $g_2 (P)$, so this case is the theorem of Kalai (@p4-thm-rigid). @p4-thm-face-relations is the equality for elementary polytopes. We do not treat the inequalities here. (The number of the conjecture is that of the author's version of [Kal94].)
]

#proposition[
  Let $d >= 3$.
  + The flag vector of an elementary $d$-polytope is an affine function of its $f$-vector, and this function depends only on $d$.
  + The affine hull of the $f$-vectors of the elementary $d$-polytopes is given by Euler's equation. So its dimension is $d - 1$, and this is also the dimension of the affine hull of the flag vectors.
] <p4-prop-flag-vectors>

#proof[
  (1) "Affine" means here: an affine function of the $f$-vector whose coefficients depend only on $d$ and the indices. Let $P$ be an elementary $d$-polytope and $y_j = g_1^j (P)$. Since $y_1 = 0$, the first equations of @p4-thm-face-relations give $y_2, ..., y_(d - 1)$ one after the other as affine functions of the $f$-vector. So the $f_(0 k) = y_k + (k + 1) f_k$ are affine.

  Let $1 <= j < k <= d - 1$. Every $k$-face $Theta$ is elementary, so $f_j (Theta) = phi_j (f_0 (Theta), k) - g_1^j (Theta) - g_1^(j + 1) (Theta)$, where the last term is missing for $j = k - 1$. For $k = 2$, $j = 1$ this is the equation $f_1 = f_0$ for polygons. We sum over all $k$-faces. If $H$ is an $i$-face of $P$ with $g_1 (H) > 0$, then $P \/ H$ is a simplex by @p4-cor-faces, of dimension $d - i - 1$, so $H$ lies in exactly $binom(d - i, k - i)$ faces of dimension $k$. Hence $sum_Theta g_1^i (Theta) = binom(d - i, k - i) y_i$. So $f_(j k)$ is an affine function of $f_(0 k)$, $f_k$, $y_j$ and $y_(j + 1)$.

  Finally let $S = S' union {k}$ with $k = max S$ and $abs(S) >= 3$. Then $f_S (P) = sum_Theta f_(S') (Theta)$ over the $k$-faces. By induction on $abs(S)$ (for polygons this is $f_(0 1) = 2 f_0$), $f_(S') (Theta)$ is an affine function of the $f$-vector of $Theta$ that depends only on $k$ and $S'$. So $f_S$ is a linear combination of $f_k$ and the $f_(i k)$, $i < k$, which are affine.

  (2) For a $d$-polytope $P$ let $F_P (t) = sum_Theta t^(dim Theta + 1)$, where $Theta$ runs over all faces including $emptyset$ and $P$. Euler's equation is $F_P (-1) = 0$. The coefficients of $t^0$ and of $t^(d + 1)$ are $1$. So the linear hull $V_d$ of the polynomials $F_P$ of the elementary $d$-polytopes has dimension at most $(d + 2) - 2 = d$, and we have to show equality. For $d = 3$ the vectors $(1, f_0, f_2)$ of the tetrahedron, the pyramid over a square and the bipyramid over a triangle are $(1, 4, 4)$, $(1, 5, 5)$ and $(1, 5, 6)$, which are linearly independent. Let $d >= 4$. For a pyramid, $F_(pyr Q) = (1 + t) F_Q$. So by induction the pyramids over elementary $(d-1)$-polytopes give a subspace
  of dimension $d - 1$ of $V_d$, and all its elements are divisible by $(1 + t)^2$. The bipyramid $B$ over a $(d-1)$-simplex is stacked, so elementary, and
  $ F_B (t) = ((1 + t)^d - t^d)(1 + 2 t) + t^(d + 1) . $
  Its derivative at $t = -1$ is $-d (-1)^d - 2 (-1)^d + (d + 1) (-1)^d = -(-1)^d != 0$. So $F_B$ is not in this subspace, and $dim V_d = d$. The dimension of the affine hull is smaller by one. By (1) it is the same for the flag vectors.
]

== The pairs $(f_0, f_(d - 1))$ <p4-sec-pairs>

#theorem[
  Let $d >= 3$. There is an elementary $d$-polytope with $n$ vertices and $f$ facets if and only if $n, f >= d + 1$ and
  $ f <= (d - 1) n - (d + 1)(d - 2) quad "and" quad n <= (d - 1) f - (d + 1)(d - 2) . $
  Equality holds in the first inequality if and only if the polytope is simplicial, and in the second if and only if it is simple.
] <p4-thm-pairs>

For $d >= 4$ the simplicial elementary polytopes are the stacked ones (@p4-thm-stacked).

#proof[
  Since $g_1^(d - 1) = f_(0, d - 1) - d f_(d - 1)$, the last equation of @p4-thm-face-relations is
  $ f_(0, d - 1) = (d - 1)(n + f) - (d + 1)(d - 2) . $ <p4-eq-incidences>
  Every facet has at least $d$ vertices, and every vertex lies in at least $d$ facets. So $f_(0, d - 1) >= d f$ and $f_(0, d - 1) >= d n$, and this gives the two inequalities and the cases of equality.

  Conversely, by @p4-thm-polar we may assume that $f >= n$. We show by induction on $n$ that all pairs with $d + 1 <= n <= f <= (d - 1) n - (d + 1)(d - 2)$ belong to an elementary $d$-polytope with a simplex facet. For $n = d + 1$ the only pair is $(d + 1, d + 1)$, the simplex. Let $P$ be an elementary $d$-polytope with $n$ vertices, $f$ facets and a simplex facet $T$. Glue a simplex onto $T$ with $abs(M) = m <= d - 2$. The vertex condition holds. The new polytope is elementary and has $n + 1$ vertices and $f + d - 1 - m$ facets, and at least $d - m >= 2$ of the facets at the new vertex are simplices. So from $(n, f)$ we get the pairs $(n + 1, f + j)$ for $1 <= j <= d - 1$. Let $(n + 1, f')$ be a pair in the given range, and let $f_max = (d - 1) n - (d + 1)(d - 2)$. Then $f' <= f_max + d - 1$ and $f' >= n + 1$. If $f' <= f_max + 1$, take $f = f' - 1$, which is at least $n$, and $j = 1$. Otherwise take $f = f_max$ and $j = f' - f_max <= d - 1$; here $f_max >= n$, since $f_max - n = (d - 2)(n - d - 1)$. In both cases $(n, f)$ is in the range for $n$.
]

== Dimension $4$ <p4-sec-f-vectors-four>

For $d = 4$ the $f$-vector is determined by $f_0$, $f_1$, $f_3$, because $f_2 = f_1 + f_3 - f_0$. The next theorem is known: Paffenholz and Werner write that the flag vectors of the elementary $4$-polytopes lie in the cone spanned by three rays, which they describe by the same types as below [PW06, §1, Table 1]. They refer to Bayer [Bay87] for the flag vectors of $4$-polytopes in general. We give a short proof.

#theorem(name: [essentially known; see [PW06, §1] and [Bay87]])[
  The $f$-vector of an elementary $4$-polytope satisfies
  $ f_1 <= 4 f_0 - 10 , quad quad f_2 <= 4 f_3 - 10 , quad quad 4 f_1 >= 7 f_0 + 3 f_3 - 10 . $ <p4-eq-four>
  Equality holds in the first inequality if and only if all $2$-faces are triangles, in the second if and only if every edge lies in exactly three facets, and in the third if and only if all facets are simple. The cone defined by @p4-eq-four is the smallest convex cone whose apex is the $f$-vector of the simplex and that contains the $f$-vectors of all elementary $4$-polytopes.
] <p4-thm-four>

#proof[
  By @p4-thm-face-relations for $k = 1$, $f_1 + g_1^2 = 4 f_0 - 10$. This gives the first inequality, and the second is the first for the polar. For the third, $f_(0 3) = 3 f_0 + 3 f_3 - 10$ by @p4-eq-incidences. By Euler's formula for the facets, $f_(1 3) = f_(0 3) + f_(2 3) - 2 f_3 = f_(0 3) + 2 f_2 - 2 f_3$, and $f_(1 3) >= 3/2 f_(0 3)$ with equality if and only if all facets are simple. So $4 f_2 - 4 f_3 >= f_(0 3)$, that is, $4 f_1 - 4 f_0 >= 3 f_0 + 3 f_3 - 10$.

  In the coordinates $a = f_0 - 5$, $b = f_3 - 5$, $c = f_1 - 10$ the simplex is the origin, and the inequalities are $c <= 4 a$, $c <= a + 3 b$ and $4 c >= 7 a + 3 b$. The cone has the three rays spanned by $(1, 3, 4)$, $(1, 1, 4)$ and $(3, 1, 6)$. The bipyramid over a tetrahedron, with $f_0 = 6$, $f_1 = 14$, $f_3 = 8$, has the coordinates $(1, 3, 4)$, its polar, the prism over a tetrahedron, $(3, 1, 6)$, and $hyp(5)$, with $f_0 = f_3 = 10$ and $f_1 = 30$, has $(5, 5, 20)$. So every ray contains an $f$-vector.
]

By the cases of equality, the elementary types on the three rays are the stacked polytopes, their polars, and the elementary polytopes that are $2$-simple and $2$-simplicial (@p4-sec-two-two). Not every integer point of the cone is the $f$-vector of an elementary $4$-polytope; for example $(7, 15, 15, 7)$ is not. This is shown in Part VI, which determines exactly which ones are and studies the cone for $d >= 5$.
