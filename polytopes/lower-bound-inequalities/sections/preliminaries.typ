#import "../preamble.typ": *

= Face numbers and toric numbers <sec-prelim>

Polytopes are convex. A _face_ of $P$ is a proper face, possibly empty, unless we say otherwise; $dim emptyset = -1$. For faces $F <= G$ the _quotient_ $G \/ F$ is a polytope of dimension $dim G - dim F - 1$ whose face lattice is the interval between $F$ and $G$. Binomial coefficients $binom(p, q)$ with $p >= 0$ vanish for $q < 0$ and for $q > p$.

== Toric $h$- and $g$-numbers <sec-toric>

The polynomials $h(P, x) = sum_i h_i (P) x^i$ and $g(P, x) = sum_i g_i (P) x^i$ of Stanley [Sta87] are defined together by recursion: $g(emptyset, x) = 1$, and for a $d$-polytope $P$, $d >= 0$,
$ h(P, x) = sum_(F < P) g(F, x) (x - 1)^(d - 1 - dim F), wide g_i (P) = h_i (P) - h_(i-1) (P) quad (0 <= i <= d\/2) , $ <eq-toric>
with $h_(-1) = 0$ and $g_i (P) = 0$ for $i > d\/2$. The sum is over all proper faces, the empty face included. Stanley proved
$ h_i (P) = h_(d-i) (P) quad (0 <= i <= d) . $ <eq-ds>
For simplicial polytopes these are the usual $h$- and $g$-numbers. For every $d$-polytope
$ g_0 = 1, wide g_1 = f_0 - d - 1, wide g_2 = f_1 + gr(1, 2) - d f_0 + binom(d + 1, 2) quad (d >= 4) . $ <eq-low-degree>
All $g_i$ with $i >= 1$ vanish for simplices. For $d <= 3$ we have $g_2 = 0$ by definition. A $d$-polytope is _elementary_ if $g_2 (P) = 0$; so all polytopes of dimension at most $3$ are elementary.

#known("Theorem", [Karu [Kar04], with [BBFK02], [BL03]; see [Bra06, Thms 2.4, 2.5]])[
  For every polytope $P$ and every $i$ we have $g_i (P) >= 0$.
] <thm-nonnegative>

For $i = 2$ this is due to Whiteley [Whi84] and Kalai [Kal87]. We also need two facts that Kalai found. The first was his conjecture; Braden and MacPherson proved it for rational polytopes, and the combinatorial theory gives it for all polytopes. The second is his theorem, which Braden published.

#known("Theorem", [monotonicity and its consequences])[
  Let $P$ be a polytope and $F$ a face of $P$.
  + $g(P, x) >= g(F, x) g(P\/F, x)$, coefficient by coefficient [Bra06, Thm 1.2].
  + If $g_k (P) = 0$, then $g_(k+1) (P) = 0$, for $k >= 1$ [Bra06, Thm 1.4].
] <thm-monotone>

#corollary[
  Let $P$ be elementary. Then $g_a (P) = 0$ for all $a >= 2$, and all faces $F$ of $P$ satisfy $g_a (F) = 0$ for all $a >= 2$.
] <cor-elementary>

#proof[
  By @thm-monotone (2), $g_a (P) = 0$ for $a >= 2$. The coefficients of $g(P\/F, x)$ are non-negative and the constant term is $1$, so @thm-monotone (1) gives $g_a (F) <= g_a (P)$.
]

== Fake face numbers <sec-fake>

#lemma[
  Let $P$ be a $d$-polytope and $0 <= k <= d - 1$. Then
  $ sum_(a >= 0) sum_(r >= 0) binom(a, r) gr(a, k + r) = sum_(i=0)^d h_i (P) binom(d - i, k + 1 - i) = sum_(a >= 0) g_a (P) sum_(i=a)^(d-a) binom(d - i, k + 1 - i) . $ <eq-fake>
] <lem-fake>

#proof[
  Put $x = y + 1$ in @eq-toric and expand $(y + 1)^a = sum_r binom(a, r) y^r$. A face of dimension $j$ contributes $sum_a sum_r g_a (F) binom(a, r) y^(d - 1 - j + r)$. So the coefficient of $y^(d-1-k)$ in $h(P, y + 1)$ is the left side; the empty face contributes only to $y^d$. By @eq-ds, $h(P, y+1) = sum_i h_i (P) (y+1)^(d - i)$, and here the coefficient of $y^(d-1-k)$ is $sum_i h_i (P) binom(d - i, d - 1 - k)$. This is the middle term, because $binom(d-i, d-1-k) = binom(d-i, k+1-i)$. Finally $h_i (P) = sum_(a <= min(i, d-i)) g_a (P)$, again by @eq-ds.
]

Kalai calls the number @eq-fake the _fake number of $k$-faces_ of $P$. For simplicial $P$ it is $f_k$. The left side of @eq-general is the part of it with $a <= m$.

#lemma[
  Let $0 <= a <= d\/2$ and $0 <= k <= d - 1$. Then
  $ sum_(i=a)^(d-a) binom(d - i, k + 1 - i) = binom(d - a + 1, k + 1 - a) - binom(a, d - k) = c_a (d, k) . $
  This number is non-negative, and positive if $a <= k + 1$. In particular $c_2 (d, k) >= 1$ for $d >= 4$, $1 <= k <= d - 1$.
] <lem-coefficients>

#proof[
  We have $binom(d - i, k + 1 - i) = binom(d - i, d - 1 - k)$, and $sum_(i=a)^d binom(d-i, d-1-k) = binom(d - a + 1, d - k) = binom(d - a + 1, k + 1 - a)$. The terms with $i > d - a$ add up to $binom(a, d-k)$. As a sum of binomial coefficients $c_a (d, k)$ is non-negative. The summand with $i = a$ is $binom(d - a, k + 1 - a)$; it is positive if $a <= k + 1$, because $k + 1 - a <= d - a$. This applies to $a = 2$, $k >= 1$.
]

#lemma[
  With $n = f_0 (P)$ we have $c_0 (d, k) + g_1 (P) c_1 (d, k) = phi_k (n, d)$ for $d >= 2$. Explicitly
  $ phi_k (n, d) &= binom(d+1, k+1) + g_1 (P) binom(d, k) quad (0 <= k <= d - 2), \ phi_(d-1) (n, d) &= d + 1 + (d - 1) g_1 (P) . $ <eq-phi-g>
  In particular $2 phi_(d-2) (n, d) = d phi_(d-1) (n, d)$.
] <lem-phi>

#proof[
  We have $c_0 (d, k) = binom(d+1, k+1)$ and $c_1 (d, k) = binom(d, k) - binom(1, d - k)$, which gives @eq-phi-g. Insert $g_1 = n - d - 1$: for $k <= d - 2$ we get $binom(d, k) n + binom(d+1, k+1) - (d+1) binom(d, k)$, and $(d + 1) binom(d, k) = (k+1) binom(d+1, k+1)$; so this is @eq-phi. For $k = d - 1$ we get $(d-1) n + (d + 1)(1 - (d - 1))$. The last statement follows from $binom(d+1, 2) = d(d+1)\/2$ and $binom(d, 2) = d(d-1)\/2$.
]

#remark(name: [a uniform formulation])[
  Kalai's two cases $k < d - 1$ and $k = d - 1$ become one if $P$ is counted as a face of itself. Put $overline(g)_1^(j) = gr(1, j)$ for $j < d$ and $overline(g)_1^d = g_1 (P)$. Then @eq-kalai reads
  $ f_k + overline(g)_1^k + overline(g)_1^(k+1) >= binom(d+1, k+1) + g_1 (P) binom(d, k) quad (0 <= k <= d - 1) . $
  In the same way the term $binom(a, d - k)$ of $c_a (d, k)$ in @eq-general moves to the left side, as the term $r = d - k$ for the face $P$.
] <rem-uniform>

== The excess <sec-excess>

For a $d$-polytope $P$ with $n$ vertices, $d >= 2$, and $0 <= k <= d - 1$ let $Psi_k (P)$ be the difference of the two sides of @eq-kalai:
$ Psi_k (P) = f_k + gr(1, k) + gr(1, k+1) - phi_k (n, d) , $ <eq-psi>
where $gr(1, d) = 0$. With this notation @conj-kalai says $Psi_k >= 0$. By @lem-fake, @lem-coefficients and @lem-phi,
$ Psi_k (P) = sum_(a >= 2) ( c_a (d, k) g_a (P) - sum_(r >= 0) binom(a, r) gr(a, k+r) ) . $ <eq-psi-high>

#example(name: [small dimensions])[
  For $2 <= d <= 3$ all sums in @eq-psi-high are empty, so $Psi_k = 0$ for all $P$ and $k$. For $d = 4$ only $g_2 (P)$ occurs, and
  $ (Psi_0, Psi_1, Psi_2, Psi_3) = (0, g_2 (P), 2 g_2 (P), g_2 (P)) . $
  For every $d >= 4$, $Psi_0 = 0$ and $Psi_1 = g_2 (P)$ by @eq-low-degree. For the $5$-cube $n = 32$, $f_4 = 10$, $gr(1, 4) = 10 dot 11 = 110$ and $phi_4 (32, 5) = 110$, so $Psi_4 = 10$.
] <ex-small>

#lemma[
  Let $d >= 3$ and let $P$ be a $d$-polytope. Then
  $ 2 Psi_(d-2) (P) = d Psi_(d-1) (P) + sum_F Psi_(d-2) (F) , $
  the sum over the facets $F$ of $P$. Here $Psi_(d-2) (F)$ is the last of the numbers @eq-psi of the $(d-1)$-polytope $F$.
] <lem-double-count>

#proof[
  Put $rho = phi_(d-1) (n, d)$. By @eq-phi-g for the polytope $F$ of dimension $d - 1$,
  $ Psi_(d-2) (F) = f_(d-2) (F) + gr(1, d-2) (F) - d - (d - 2) g_1 (F) . $
  Every $(d-2)$-face of $P$ lies in exactly two facets. So
  $ sum_F Psi_(d-2) (F) = 2 f_(d-2) + 2 gr(1, d-2) - d f_(d-1) - (d - 2) gr(1, d-1) . $
  Add $d Psi_(d-1) (P) = d f_(d-1) + d gr(1, d-1) - d rho$. The sum is $2 f_(d-2) + 2 gr(1, d-2) + 2 gr(1, d-1) - d rho$, and $d rho = 2 phi_(d-2) (n, d)$ by @lem-phi.
]

For the $5$-cube, whose facets are $4$-cubes with $g_2 = 2$, this gives $2 Psi_3 = 5 dot 10 + 10 dot 2$, so $Psi_3 = 35$.

== Almost simplicial polytopes <sec-asp>

Nevo, Pineda-Villavicencio, Ugon and Yost consider $d$-polytopes $P$ with $n$ vertices and a facet $F$ with $d + s$ vertices such that all other facets are simplices. Their theorem [NPUY20, Thm 3.1] says that $f_k (P) >= f_k (S)$ for $1 <= k <= d - 1$, where $S$ is a certain polytope of the class, which depends only on $d$, $n$ and $s$, with
$ f_k (S) = phi_k (n, d) quad (k <= d - 3), wide f_k (S) = phi_k (n, d) - s quad (k = d - 2, d - 1) . $ <eq-asp>

#proposition[
  Let $d >= 3$. For almost simplicial polytopes the inequalities @eq-kalai with $1 <= k <= d - 1$ are the inequalities of [NPUY20, Thm 3.1].
] <prop-asp>

#proof[
  All faces of $P$ of dimension at most $d - 2$ are simplices: such a face lies in a facet different from $F$. So $gr(1, j) = 0$ for $j <= d - 2$, and $gr(1, d-1) = g_1 (F) = s$. Hence @eq-kalai says $f_k >= phi_k (n, d)$ for $k <= d - 3$ and $f_k + s >= phi_k (n, d)$ for $k = d - 2$ and $k = d - 1$. Compare with @eq-asp.
]

The minimizers are also described in [NPUY20]: for $d >= 5$ equality for one $k$ implies that the boundary complex of $P$ becomes a stacked sphere if $F$ is subdivided suitably (Theorem 3.3), and for $d = 4$ a similar statement holds in which the pieces are simplices and pyramids over the prime factors of $F$ (Theorem 3.5). By @thm-main the minimizers are the elementary polytopes in the class.
