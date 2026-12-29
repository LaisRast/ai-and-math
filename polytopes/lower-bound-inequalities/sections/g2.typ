#import "../preamble.typ": *

= What follows from $g_2 >= 0$ alone <sec-g2>

In some cases @conj-kalai needs only the inequality $g_2 >= 0$ of Whiteley and Kalai, whose proof uses rigidity of frameworks, and an identity of Kalai. We give these cases, because the proofs are short and give more precise bounds.

#known("Proposition", [Kalai; [Kal94, (10)] and [Bra06, Prop. 4.6 with (25)]])[
  Let $P$ be a $d$-polytope, $d >= 5$. Then
  $ 3 g_3 (P) + (d - 1) g_2 (P) = sum_v g_2 (P\/v) + 2 sum_R g_1 (R) g_1 (P\/R) + 3 sum_G g_2 (G) , $ <eq-identity>
  the sums over the vertices $v$, the $2$-faces $R$ and the $4$-faces $G$ of $P$. For $d = 5$ one has $g_3 (P) = 0$.
] <prop-identity>

Braden states the proposition for $k <= d\/2 - 1$, which for $k = 2$ is $d >= 6$. The equation (25) in his proof is the statement for all $k$, with the numbers $h_k - h_(k-1)$ instead of $g_k$; for $d = 5$, $k = 2$ it is @eq-identity, because $h_3 - h_2 = 0$. For $5 <= d <= 9$ we also checked @eq-identity by computer: the two sides are the same linear function of the flag numbers (@comp-identities).

#proposition[
  Let $P$ be a $d$-polytope, $d >= 5$. Then
  $ Psi_2 (P) = 2/3 (d - 1) g_2 (P) + 1/3 sum_v g_2 (P\/v) + 2/3 sum_R g_1 (R) g_1 (P\/R) . $
  In particular $Psi_2 (P) >= 2/3 (d-1) g_2 (P) >= 0$, and $Psi_2 (P) = 0$ if and only if $P$ is elementary.
] <prop-k2>

#proof[
  In @eq-psi-high for $k = 2$ the number $gr(a, 2 + r)$ with $a >= 2$ can be different from $0$ only if $2 a <= 2 + r$, and $binom(a, r) != 0$ only if $r <= a$. So $a = r = 2$, and the corresponding term is $gr(2, 4)$. The coefficients are $c_2 (d, 2) = d - 1$, $c_3 (d, 2) = 1$ for $d >= 6$ and $c_a (d, 2) = 0$ for $4 <= a <= d\/2$. Hence
  $ Psi_2 (P) = (d - 1) g_2 (P) + g_3 (P) - gr(2, 4) (P) . $
  Insert $gr(2, 4)$ from @eq-identity. The terms with $g_3$ cancel. If $Psi_2 (P) = 0$, then $g_2 (P) = 0$; the converse is in @thm-equality.
]

The converse in the last sentence can also be seen directly: if $g_2 (P) = 0$, then all terms on the right side vanish by @thm-monotone (1).

#proposition[
  Let $P$ be a $5$-polytope and $x = sum_F g_2 (F)$, the sum over the facets. Then
  $ Psi_1 = g_2 (P), wide Psi_2 = 4 g_2 (P) - x, wide Psi_3 = 5 g_2 (P) - 2 x, wide Psi_4 = 2 g_2 (P) - x , $
  and $3 x <= 4 g_2 (P)$. So $Psi_2 >= 8/3 g_2 (P)$, $Psi_3 >= 7/3 g_2 (P)$ and $Psi_4 >= 2/3 g_2 (P)$.
] <prop-d5>

#proof[
  Only $a = 2$ occurs in @eq-psi-high, and the only faces that contribute are the facets. So $Psi_k (P) = c_2 (5, k) g_2 (P) - binom(2, 4 - k) x$, and $c_2 (5, k) = binom(4, k - 1) - binom(2, 5 - k)$ has the values $1, 4, 5, 2$ for $k = 1, 2, 3, 4$. By @eq-identity with $g_3 = 0$ we have $4 g_2 (P) >= 3 x$.
]

For larger $d$ the inequalities for $k = d - 1$ relate the $g$-numbers of $P$ to those of its facets: since $c_a (d, d-1) = d + 1 - 2 a$,
$ sum_F sum_(a >= 2) g_a (F) <= sum_(a >= 2) (d + 1 - 2 a) g_a (P) , $ <eq-facets-g>
for $d = 6$ for example $sum_F g_2 (F) <= 3 g_2 (P) + g_3 (P)$.

== A criterion of Kalai <sec-criterion>

Kalai characterized the elementary polytopes by their proper faces and quotients [Kal94, Thm 4.3]. One direction was proved there for rational polytopes, with a sketch for the general case. With @thm-nonnegative the proof works for all polytopes, and one needs less.

#proposition(name: [for (a) $=>$ (b) compare [Kal94, Thm 4.3]])[
  Let $P$ be a $d$-polytope, $d >= 5$. The following are equivalent.

  (a) All $4$-faces and all vertex figures $P\/v$ of $P$ are elementary, and for every $2$-face $R$, $R$ is a triangle or $P\/R$ is a simplex.

  (b) $P$ is elementary.

  (c) $f_(0,d-1) (P) = (d - 1)(f_0 + f_(d-1)) - (d + 1)(d - 2)$.
] <prop-criterion>

#proof[
  (b) and (c) are equivalent by @cor-incidences. If (a) holds, then the right side of @eq-identity is $0$; $g_1 (R) = 0$ means that $R$ is a triangle. Since $g_2 (P)$ and $g_3 (P)$ are non-negative, $g_2 (P) = 0$. For $d = 5$ this uses only $g_2 >= 0$. If (b) holds, then @thm-monotone (1) gives
  $ 0 = g_2 (P) >= g_2 (F) + g_1 (F) g_1 (P\/F) + g_2 (P\/F) $
  for every face $F$, which contains (a).
]

#example[
  For $d = 5$ none of the three conditions in (a) can be omitted. The product $Delta_2 times Delta_3$ is simple, so all $P\/v$ and all $P\/R$ are simplices; but $g_2 = 3$. So not all $4$-faces are elementary. Its polar is simplicial, so all $4$-faces and $2$-faces are simplices; but $g_2 = 1$. So not all vertex figures are elementary. The join of two squares has $8$ vertices, $4 + 4 + 16 = 24$ edges and two $2$-faces that are not triangles, namely the squares, so $g_2 = 24 + 2 - 40 + 15 = 1$. Its facets and its vertex figures are joins of a square and an edge, that is, iterated pyramids over a square, and so elementary; but for a square $R$ the quotient $P\/R$ is a square.
]
