#import "../preamble.typ": *

= The equality case <sec-equality>

#theorem[
  Let $d >= 4$, $1 <= k <= d - 1$, and let $P$ be a $d$-polytope with $n$ vertices. Then equality holds in @eq-kalai if and only if $P$ is elementary.
] <thm-equality>

So equality for one $k >= 1$ implies equality for all $k$. The proof takes the rest of this section. One direction is short: if $P$ is elementary, then all numbers $g_a (P)$ and $gr(a, j)$ with $a >= 2$ vanish by @cor-elementary, so $Psi_k (P) = 0$ by @eq-psi-high. For the other direction we pass from $P$ to its facets, by means of the next lemma.

#lemma[
  Let $d >= 4$, $1 <= k <= d - 1$, and let $P$ be a $d$-polytope with $Psi_k (P) = 0$ all of whose facets are elementary. Then $P$ is elementary. For $d = 4$ the condition on the facets always holds.
] <lem-facets-suffice>

#proof[
  The facets of a $4$-polytope are $3$-polytopes, and these are elementary. By @cor-elementary for the facets, $g_a (F) = 0$ for all proper faces $F$ of $P$ and all $a >= 2$. So @eq-psi-high is $Psi_k (P) = sum_(a >= 2) c_a (d, k) g_a (P)$. All terms are non-negative by @thm-nonnegative and @lem-coefficients, and $c_2 (d, k) >= 1$. So $g_2 (P) = 0$.
]

== Facets <sec-equality-facets>

#proposition[
  Let $d >= 4$ and let $P$ be a $d$-polytope with $Psi_(d-1) (P) = 0$. Then $P$ is elementary.
] <prop-equality-facets>

#proof[
  We use induction on $d$. For $d = 4$ this is @lem-facets-suffice. Let $d >= 5$. We use the notation of the proof of @thm-general for $m = 1$: the fan $Delta$, the module $M = Ls(Delta)$ and its submodule $E$, but we do not restrict to a subspace. For a face $F$ let $sigma_F$ be its cone.

  _Two free modules of the same rank._ The module $E$ is free with basis elements $ell^j$, $0 <= j <= d$, and $ell^j p_s$, $0 <= j <= d - 2$, for $g_1 (P)$ elements $p_s$ of degree $1$. So its rank is $rho = d + 1 + (d - 1) g_1 (P) = phi_(d-1) (n, d)$. Let
  $ X = plus.o.big_F E(sigma_F) , $
  the sum over the facets of $P$. The cones $sigma_F$ have dimension $d$, so $X$ is a free $A$-module, of rank $sum_F (1 + g_1 (F)) = f_(d-1) + gr(1, d-1)$. By assumption this is $rho$. Restriction gives an injective map $E -> X$, by @lem-injective with $U = V$. Its determinant $delta in A$ with respect to homogeneous bases is not $0$. It is homogeneous, and its degree is the sum of the degrees of the basis of $E$ minus that of the basis of $X$:
  $ deg delta &= sum_(j=0)^d j + g_1 (P) sum_(j=1)^(d-1) j - gr(1, d-1) \ &= (d (d+1)) / 2 + g_1 (P) (d (d-1)) / 2 - gr(1, d-1) = phi_(d-2) (n, d) - gr(1, d-1) , $ <eq-det-degree>
  by @lem-phi.

  _Ridges give factors of $delta$._ Let $H = ker lambda$ be a wall of $Delta$, $lambda in V^*$, and let $R_1, dots, R_s$ be the $(d-2)$-faces of $P$ whose cones lie in $H$. The face $R_i$ is contained in exactly two facets, $F_i$ and $F'_i$. A cone of dimension $d$ has at most one facet in the hyperplane $H$. So the $2 s$ facets $F_1, F'_1, dots, F_s, F'_s$ are different. Consider the map
  $ X -> C_H = plus.o.big_(i=1)^s E(sigma_(R_i)) , wide (s_F)_F |-> (s_(F_i) |_(sigma_(R_i)) - s_(F'_i) |_(sigma_(R_i)))_i . $
  It is linear over $A$, where $A$ acts on $C_H$ through $A\/lambda A = Sym H^*$. It vanishes on the image of $E$, because the elements of $E$ are sections on $Delta$. It is surjective: every map $E(sigma_(F_i)) -> E(sigma_(R_i))$ is surjective by @eq-E-surjective, and the facets $F_i$ are different from each other and from all $F'_j$. So $C_H$ is a quotient of $X\/E$. As a module over $A\/lambda A$ it is free, of rank $w_H = sum_i (1 + g_1 (R_i))$.

  Localize at the prime ideal $(lambda)$. The local ring $A_((lambda))$ is a discrete valuation ring with uniformizer $lambda$. By the Smith normal form, the exponent of $lambda$ in $delta$ is the length of the module $(X\/E)_((lambda))$. The quotient $(C_H)_((lambda))$ is a vector space of dimension $w_H$ over the residue field, so it has length $w_H$. Hence $lambda^(w_H)$ divides $delta$. The linear forms of different walls are pairwise coprime. So the product of all $lambda^(w_H)$ divides $delta$, and since every ridge lies in exactly one wall,
  $ f_(d-2) + gr(1, d-2) = sum_H w_H <= deg delta = phi_(d-2) (n, d) - gr(1, d-1) . $

  _Conclusion._ This says $Psi_(d-2) (P) <= 0$, so $Psi_(d-2) (P) = 0$ by @cor-inequality. By @lem-double-count, $sum_F Psi_(d-2) (F) = 2 Psi_(d-2) (P) - d Psi_(d-1) (P) = 0$. All terms are non-negative by @cor-inequality for the facets, so $Psi_(d-2) (F) = 0$ for every facet $F$. This is the assumption of the proposition for the $(d-1)$-polytope $F$, and $d - 1 >= 4$. By induction all facets are elementary, and we are done by @lem-facets-suffice.
]

#remark(name: [a shorter way to the case of facets])[
  The inequalities for $k = d - 1$ and $k = d - 2$, and @prop-equality-facets, do not need @lem-one-cone. For $d >= 2$ the map $E -> X$ of the proof is injective by @lem-injective with $U = V$, so $rho$, the rank of $E$, is at most the rank $f_(d-1) + gr(1, d-1)$ of $X$. This is $Psi_(d-1) (P) >= 0$, for every $d$-polytope $P$. For $d >= 3$ we may use it also for the facets, and then @lem-double-count gives $Psi_(d-2) (P) >= 0$. The proof of @prop-equality-facets uses @cor-inequality only in these two cases. So @cor-incidences and @cor-katz depend only on @sec-prelim, on @sec-sheaf, on the definition of the modules $E(sigma)$ and $E$, on @lem-facets-suffice and the text before it in this section, and on this subsection.
] <rem-facets-short>

== Faces of smaller dimension <sec-equality-small>

#proof(title: [Proof of @thm-equality])[
  It remains to show that $Psi_k (P) = 0$ implies that $P$ is elementary. For $k = d - 1$ this is @prop-equality-facets. For $k = d - 2$ the two terms on the right side of @lem-double-count are non-negative by @cor-inequality, for $P$ and for its facets. So $Psi_(d-1) (P) = 0$, and we are in the first case.

  Let $k >= 1$ be fixed. We show by induction on $d >= k + 2$: _if $Psi_k (P) = 0$, then $P$ is elementary._ Here $d >= 3$, and for $d = 3$ there is nothing to show. This settles the start $d = k + 2$ of the induction for $k = 1$; for $k >= 2$ it is the case $k = d - 2$ from above. Let $d >= k + 3$.

  _What equality means._ We go back to the proof of @thm-general for $m = 1$, with one subspace $U$ that is generic for all cones at the same time. By @lem-one-cone, $K_sigma (T_sigma) = 0$ for $r >= 2$. So $K^2 = K^3 = dots = 0$ in @eq-filtration, and there are only two steps. If $Psi_k (P) = 0$, then @eq-upper-bound is an equality. Its right side is the sum of the upper bounds for the images of @eq-graded-piece with $r = 0$ and $r = 1$, so each of these bounds is attained. This means:
  + the restriction $(rs(E, U))_(k+1) -> plus.o.big_G (rs(E(sigma_G), T_(sigma_G)))_(k+1)$ is surjective, $G$ running over the $k$-faces of $P$; the space for $G$ has dimension $1 + g_1 (G)$ by @eq-r-zero;
  + the restriction $K^1 -> plus.o.big_G K_(sigma_G) (T_(sigma_G))$ is surjective, $G$ running over the $(k+1)$-faces of $P$, and $dim K_(sigma_G) (T_(sigma_G)) = g_1 (G)$.

  _One facet._ Let $F$ be a facet of $P$ and $sigma = sigma_F$. Then $spn sigma = V$ and $T_sigma = U$. Let $J$ be the image of $(rs(E, U))_(k+1)$ in $(rs(E(sigma), U))_(k+1)$. Since $dim F = d - 1 >= k + 2$, the faces of $F$ of dimension $k$ and $k + 1$ are proper faces of $F$. The restriction to the cone over such a face $G$ goes through $rs(E(sigma), U)$. By (1) the map
  $ J -> plus.o.big_(G < F, thin dim G = k) (rs(E(sigma_G), T_(sigma_G)))_(k+1) $
  is surjective; so its image has dimension $f_k (F) + gr(1, k) (F)$. The image of $K^1$ in $J$ lies in the kernel of this map. By (2) it is mapped onto the sum of the spaces $K_(sigma_G) (T_(sigma_G))$ over the $(k+1)$-faces $G$ of $F$, so its dimension is at least $gr(1, k+1) (F)$. Together
  $ dim J >= f_k (F) + gr(1, k) (F) + gr(1, k+1) (F) . $
  On the other hand $rs(E(sigma), U)$ is a free module over a polynomial ring in $d - k$ variables with one basis element of degree $0$ and $g_1 (F)$ basis elements of degree $1$. By @eq-monomials
  $ dim J <= dim (rs(E(sigma), U))_(k+1) = binom(d, k + 1) + g_1 (F) binom(d - 1, k) . $
  Since $k <= (d - 1) - 2$, the right side is $phi_k (f_0 (F), d - 1)$, by @eq-phi-g for the dimension $d - 1$. So $Psi_k (F) <= 0$, and by @cor-inequality $Psi_k (F) = 0$. We have $dim F = d - 1 >= k + 2$, so by induction $F$ is elementary. This holds for every facet, and $P$ is elementary by @lem-facets-suffice, since $d >= k + 3 >= 4$.
]

@cor-inequality and @thm-equality together are @thm-main.

#corollary[
  Let $P$ be an elementary $d$-polytope with $n$ vertices, $d >= 4$. Then $f_k + gr(1, k) + gr(1, k+1) = phi_k (n, d)$ for $0 <= k <= d - 2$, and $f_(d-1) + gr(1, d-1) = phi_(d-1) (n, d)$. In particular $f_k <= phi_k (n, d)$. For $1 <= k <= d - 2$ equality holds here if and only if all faces of $P$ of dimension $k$ and $k + 1$ are simplices, and for $k = d - 1$ if and only if $P$ is simplicial.
] <cor-elementary-faces>

#proof[
  The equations are @thm-equality, and $g_1 (F) >= 0$ with equality only for simplices.
]

So among the elementary polytopes with $n$ vertices the stacked polytopes have the largest numbers of faces, while among the simplicial polytopes they have the smallest ones.
