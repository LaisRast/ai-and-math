#import "notation.typ": *

= The $f$-vectors of elementary $5$-polytopes <p6-sec-dim-five>

For $d = 5$ the closed cone $C_5$ is the orthant $p_0, ..., p_3 >= 0$ (@p6-thm-five). In dimension $4$ all integer points of the cone that satisfy the congruences are close to vectors that occur, up to the planes near one facet. In dimension $5$ the situation is different: there are open cones inside $C_5$ in which only finitely many vectors occur. We first determine the $f$-vectors of the $3$-simplicial polytopes.

== The $3$-simplicial polytopes

These are the elementary $5$-polytopes with $p_2 = p_3 = 0$. They are glued from simplices. If $N$ is the number of the gluings and $m$ the number of the merged ridges, then by @p6-prop-f-gluing and @p6-thm-polygon-numbers
$ f = (6 + N, 15 + 5 N, 20 + 10 N, 15 + 10 N - m, 6 + 4 N - m) , \
  (p_0, p_1, p_2, p_3) = (10 N - 4 m, 6 m, 0, 0) . $ <p6-eq-five-n-m>

#theorem(name: "with a computer")[
  The pairs $(N, m)$ of the $3$-simplicial elementary $5$-polytopes are the pairs of non-negative integers with
  $ 191 N - 77 m - 72 in {4 a + 9 b : a, b in ZZ_(>= 0)} $
  and the four pairs $(0, 0)$, $(6, 14)$, $(6, 15)$, $(12, 29)$.
] <p6-thm-five-simplicial>

The proof uses a computer. The numbers that are not of the form $4 a + 9 b$ are $1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 19, 23$ and the negative ones. The pair $(6, 15)$ belongs to $hs(6)^*$. By the theorem $p_1 <= 191 p_0 + 90$, since $191 p_0 - p_1 = 10 (191 N - 77 m)$, with equality for $hs(6)^*$ only. For given $N$ all $m$ with $0 <= m <= M(N)$ occur, where
#align(center, table(columns: 18, align: center, inset: 3.6pt,
  [$N$], ..range(17).map(n => [$#n$]),
  [$M(N)$], [$0$], [$1$], [$3$], [$6$], [$8$], [$11$], [$15$], [$16$], [$18$], [$21$], [$23$], [$26$], [$29$], [$31$], [$33$], [$36$], [$38$],
))
and $M(N + 77) = M(N) + 191$ for $N >= 13$. This cannot be guessed from small polytopes: the numbers for $13 <= N <= 87$ also fit to a formula with the period $M(N + 23) = M(N) + 57$, which is false for larger $N$.

We consider a tree of simplices: $6$-sets $B_0, ..., B_N$, where each $B_i$, $i >= 1$, consists of a new vertex and a $5$-subset of an earlier one, its _seam_, and where different neighbours of a block have different seams in it. Some of the $4$-subsets of the seams are _black_. For a set $sigma$ with three elements in a block let $r(sigma)$ be the number of the seams and $l(sigma)$ the number of the black sets that contain it.

#lemma[
  There is a $3$-simplicial elementary $5$-polytope with these blocks and seams for which the black sets are the merged ridges, if and only if $l(sigma) <= r(sigma)$ for all $sigma$. All $3$-simplicial elementary $5$-polytopes arise in this way.
] <p6-lem-colouring>

#proof[
  Let $P$ be $3$-simplicial. All blocks are simplices @p4-prop-k-simplicial. By @p6-lem-smallest-face (2) $conv sigma$ is a $2$-face, so it lies in at least three facets. By @p6-lem-count with $h = 2$ it lies in $3 + r(sigma) - l(sigma)$ facets.

  Conversely let $l <= r$. We glue the blocks in the given order and merge a black set in the last seam that contains it. When a seam is used, none of its ridges has been merged before, so it is a facet. Suppose that there is a step in which the vertex condition fails or a set with three elements is lost, and consider the first one, with the seam $Sigma$. If the condition fails at $v$, let $v in sigma subset Sigma$ with $abs(sigma) = 3$; otherwise let $sigma$ be a lost set. In both cases the quotients of the two parts at $conv sigma$ are triangles, and both ridges of $conv Sigma$ that contain $sigma$ are merged. So in the list of the facets after this step exactly two sets contain $sigma$, both of them merged. They have at least six elements. No seam that is used later contains $sigma$. Otherwise let $Sigma'$ be the first one, and let $B_i$ be the earlier one of its two blocks. If $B_i$ is present after this step, then $Sigma'$ is in the list, since none of its ridges has been merged. But $Sigma'$ contains $sigma$ and has five elements, a contradiction. If $B_i$ comes later, then the seam of $B_i$ contains $sigma$, since the new vertex of $B_i$ is not in $sigma$, and it is used before $Sigma'$, a contradiction again. So all $r(sigma)$ seams and all $l(sigma)$ black sets that contain $sigma$ have been used. Counting as in the proof of @p6-lem-count, the list contains $3 + r(sigma) - l(sigma)$ sets that contain $sigma$. So this number is $2$, a contradiction. So all steps are possible @p4-thm-gluing, and no set with three elements is lost. Hence $lambda_2 = lambda_3 = 0$, and $p_2 = p_3 = 0$ by @p6-thm-polygon-numbers (3), so the polytope is $3$-simplicial by @p6-lem-polygon-numbers (2).
]

If one makes a black set white, the condition remains true. So with $(N, m)$ all $(N, m')$ with $0 <= m' <= m$ occur, and we only need $M(N)$.

*The recursion.* We use the notation of @p6-sec-lost-pairs for a part $Q$ behind a seam $T = B without {v}$: the sets $J$ and $K = T without J$, the parts $Q_j$, the black pairs. Let $G(Q)$ be the graph on the five elements of $T$ whose edges are the pairs in $cal(S)(Q, T)$. By @p6-lem-simple-sets its edges are all pairs in $K$ and the pairs ${j, x}$ with $j in J$, $x in K$ for which ${j, x}$ is black and ${x, v}$ is an edge of $G(Q_j)$. By @p6-eq-count-at-block the condition of @p6-lem-colouring for $sigma = B without {i, j, k}$ with $i, j, k in T$ says
$ sum_(a in J inter {i, j, k}) (c_(Q_a) (sigma) - 2) >= ("number of the black pairs in" {i, j, k}) , $ <p6-eq-triples>
where $c_(Q_a)(sigma) >= 3$, with equality if and only if ${i, j, k} without {a}$ is an edge of $G(Q_a)$. Only pairs that meet $J$ can be black. So @p6-eq-triples fails in exactly two cases:
- $J inter {i, j, k} = {i}$, the pairs ${i, j}$, ${i, k}$ are black, and ${j, k}$ is an edge of $G(Q_i)$;
- $J inter {i, j, k} = {i, j}$, all three pairs are black, ${j, k}$ is an edge of $G(Q_i)$ and ${i, k}$ is an edge of $G(Q_j)$.
If $sigma subset T$, there is nothing to check at $B$, because $conv sigma$ is a face of the facet $conv T$ of $Q$. A set $sigma$ that is not contained in $B$ lies in at most one of the $Q_a$ and is treated there.

For a graph $H$ on five points let $g_H (n)$ be the largest number of black sets, without those in $T$, of a $3$-simplicial polytope $Q$ that is glued from $n + 1$ simplices and has the facet $T$, such that $G(Q)$ and $H$ have no common edge, and $-infinity$ if there is none. It depends only on the isomorphism type of $H$; there are $34$ types. A single block has the complete graph. So $g_H (0) = 0$ if $H$ has no edge, and $g_H (0) = -infinity$ otherwise. Let $n >= 1$. For given $J != emptyset$ and black pairs the conditions are the following. The graph $H$ has no edge in $K$. If ${j, x}$, $j in J$, $x in K$, is black and an edge of $H$, then $G(Q_j)$ avoids ${x, v}$. In the first case above $G(Q_i)$ avoids ${j, k}$. In the second case $G(Q_i)$ avoids ${j, k}$ or $G(Q_j)$ avoids ${i, k}$, and one can choose. The parts $Q_j$ can be chosen independently of each other. This gives a finite list of rules
$ g_H (n) = max(gamma + g_(H_1)(n_1) + ... + g_(H_k)(n_k)) , quad n_1 + ... + n_k + k = n , quad k = abs(J) <= 5 , $ <p6-eq-rules>
where $gamma$ is the number of the black pairs. For a polytope with $N$ gluings we choose a seam $Sigma$. It has two parts with $n_1 + n_2 = N - 1$ seams, and a set $A subset Sigma$ of merged ridges. No pair in $A$ is an edge of both graphs. So $M(N)$ is the maximum of $abs(A) + g_(H_1)(n_1) + g_(H_2)(n_2)$ over all $A$, all $n_1 + n_2 = N - 1$ and all partitions of the pairs in $A$ into the edges of two graphs $H_1$, $H_2$.

#computation[
  These formulas were evaluated for all $n, N <= 620$ with the program `code/part-6/dimension_5_recursion.cpp`. For all $34$ graphs $g_H (n + 77) = g_H (n) + 191$ for $24 <= n <= 543$, and all these values are finite, and $M(N + 77) = M(N) + 191$ for $13 <= N <= 543$. For $N <= 89$ the values $M(N)$ are those of @p6-thm-five-simplicial.
] <p6-comp-five>

#proof(title: [Proof of @p6-thm-five-simplicial])[
  We show by induction that $g_H (n + 77) = g_H (n) + 191$ for all $H$ and all $n >= 24$. Let $n > 543$. In an optimal choice in @p6-eq-rules for $g_H (n + 77)$ some $n_i$ is at least $(n + 77)\/5 - 1 > 101$. So $n_i - 77 >= 24$, and $n_i < n + 77$. We replace $n_i$ by $n_i - 77$, and by induction $g_H (n) >= g_H (n + 77) - 191$. In an optimal choice for $g_H (n)$ some $n_i$ is at least $n\/5 - 1 >= 24$ and smaller than $n$, and replacing it by $n_i + 77$ gives the other inequality. In the same way $M(N + 77) = M(N) + 191$ for all $N >= 13$. Since $77 = 4 dot 17 + 9$, the condition of the theorem remains true if $m$ is made smaller. So for given $N$ it holds, also for negative $m$, exactly for $m <= M'(N)$ with some number $M'(N)$. The number $191 N - 77 m$ does not change if $(77, 191)$ is added to $(N, m)$, so $M' (N + 77) = M' (N) + 191$. For $N <= 89$ we have $M(N) = M'(N)$, except for $N in {0, 6, 12}$, where the four additional pairs are needed. So $M(N) = M'(N)$ for all $N >= 13$.
]

== An inequality for all elementary $5$-polytopes

#theorem(name: "with a computer")[
  Every elementary $5$-polytope satisfies
  $ p_1 <= 191 p_0 + 8126 (1/3 p_2 + 2 p_3) + 90 , quad quad p_2 <= 191 p_3 + 8126 (1/3 p_1 + 2 p_0) + 90 . $
] <p6-thm-five-inequality>

The proof uses @p6-thm-five-simplicial, and so it depends on a computer. The numbers $191$ and $90$ are best possible, by @p6-thm-five-simplicial and $hs(6)^*$. The number $8126$ is much too large; see @p6-thm-five-sharp, whose proof uses a larger computation.

#proof[
  The second inequality is the polar of the first one. Let $P$ be an elementary $5$-polytope with a fixed decomposition. By @p6-thm-polygon-numbers (3) $lambda_2 (P) = 1/3 p_2 + 2 p_3$, and by @p6-eq-lambda-additive this is $Q_b + q$, where $Q_b$ is the sum of the numbers $lambda_2 (B)$ of the blocks and $q$ the number of the sets with three elements that are lost.

  _The blocks that are not simplices._ For $hs(6)$ we have $p = (0, 0, 90, 0)$, $lambda_2 = 30$, and there are $6$ facets that are simplices. For $pyr(hs(5))$ we have $p = (0, 30, 30, 0)$, $lambda_2 = 10$, and $5$ such facets. For $pyr^2 (K)$ let $alpha, beta >= 0$ be as in @p6-thm-polygon-numbers (2). Then $lambda_2 = 1/3 (alpha + 2 beta) + 2 beta = f_0 (K) - 4 + 2 beta$ and $p_1 = 2 alpha + beta = 3 f_2 (K) - 12 <= 6 (f_0 (K) - 4)$, and the facets that are simplices belong to the triangles of $K$, so their number is at most $f_2 (K) <= 2 f_0 (K) - 4 <= 4 (f_0 (K) - 4)$, since $f_0 (K) >= 6$. So $p_1 (B) <= 6 lambda_2 (B)$ for all these blocks, and if $D$ is the number of the seams at them, then $D <= 4 Q_b$.

  _The other blocks._ If we remove these blocks from the tree, at most $D + 1$ trees remain. Let $P_c$ be the corresponding polytopes, glued from simplices, with $N_c$ gluings, $m_c$ merged ridges and $q_c$ lost sets with three elements. A seam contributes $10 - 4 m(Sigma) + lambda_2 (Sigma) >= -10$ to $p_0$. As $p_0 >= 0$ for all blocks, $sum_c p_0 (P_c) <= p_0 (P) + 10 D$.

  Let $sigma$ be a set with three elements in a block of $P_c$. It lies in $3 + r - l$ facets. By @p6-lem-smallest-face (2) and its proof this number is $2$ if $sigma$ is lost, and at least $3$ otherwise. So $l = r + 1$ for exactly $q_c$ sets, and $l <= r$ for the others. For each of the $q_c$ sets we make one black set that contains it white; there is one, since $l >= 1$. By @p6-lem-colouring we get a $3$-simplicial polytope $P'_c$ with $N_c$ gluings and $m'_c >= m_c - q_c$ merged ridges. Since $p_0 (P_c) = 10 N_c - 4 m_c + q_c$, we have $p_0 (P'_c) <= p_0 (P_c) + 3 q_c$, and by @p6-thm-five-simplicial
  $ 6 m'_c = p_1 (P'_c) <= 191 p_0 (P'_c) + 90 . $

  _The sum._ In a simplicial complex on five points every pair lies in at most three triples, so $lambda_3 (Sigma) <= lambda_2 (Sigma)$. So the contribution $6 m(Sigma) - 6 lambda_2 (Sigma) + 3 lambda_3 (Sigma)$ of a seam to $p_1$ is at most $6 m(Sigma) <= 30$. With $sum_c q_c <= q$ we get
  $ p_1 (P) &<= 6 Q_b + 30 D + 6 sum_c m_c <= 6 Q_b + 30 D + 6 q + sum_c (191 p_0 (P'_c) + 90) \
    &<= 6 Q_b + 30 D + 6 q + 191 (p_0 (P) + 10 D + 3 q) + 90 (D + 1) \
    &= 191 p_0 (P) + 6 Q_b + 2030 D + 579 q + 90 <= 191 p_0 (P) + 8126 (Q_b + q) + 90 . $
]

If $p_0, p_2, p_3 <= epsilon p_1$, then the first inequality gives $p_1 (1 - epsilon (191 + 8126 dot 7/3)) <= 90$. So for small $epsilon$ the numbers $p_j$ are bounded. Hence there is a cone that is a neighbourhood of the ray of $(0, 1, 0, 0)$ in the orthant and contains the vectors of only finitely many combinatorial types. The second inequality gives the same for $(0, 0, 1, 0)$. This does not contradict @p6-thm-five. The cone $C_5$ is generated by all vectors, and $hs(6)^*$ alone generates this ray. But a gluing of many copies of $hs(6)^*$ is not on it, because every seam contributes to the polygon numbers.

== The vectors far away from the origin

Let $d >= 4$, let $S_d$ be the set of the vectors $(p_0 (P), ..., p_(d - 2)(P))$ of all elementary $d$-polytopes, and $L_d$ the group generated by $S_d$. For $d = 5$ it is
$ L_5 = {p in ZZ^4 : p_1 equiv p_2 equiv 0 mod 3, thick p_0 equiv p_2 "and" p_1 equiv p_3 mod 2, thick p_0 - p_1 + p_2 - p_3 equiv 0 mod 5} . $
Indeed, by @p6-thm-polygon-numbers (3) the vectors in $S_5$ are the images of the integer vectors $(lambda_0, ..., lambda_3)$ under a triangular matrix with determinant $10 dot 6 dot 3 dot 1 = 180$. The image of $ZZ^4$ is contained in the group on the right hand side, whose index is $9 dot 4 dot 5 = 180$. The vectors $lambda = (1, 0, 0, 0)$, $(1, 1, 0, 0)$, $(1, 2, 1, 0)$ belong to two simplices glued with $0$, $1$, $2$ merged ridges, and $(1, 3, 3, 1)$ to the two-fold pyramid over the pyramid over a square. They generate $ZZ^4$.

#theorem[
  Let $d >= 4$, let $vb(c)$ be the vector with $c_0 = 3 binom(d, 2)$, $c_(d - 2) = 2 binom(d, 2)$ and zeros elsewhere, and let $A_d subset C_d$ be the closed convex cone generated by $S_d + vb(c)$. It has dimension $d - 1$.
  + If $vb(p), vb(q) in S_d$, then $vb(p) + vb(q) + vb(c) in S_d$.
  + $S_d subset (A_d - vb(c)) inter L_d$.
  + Let $A' subset A_d$ be a closed convex cone such that $A' without {0}$ lies in the interior of $A_d$. Then all but finitely many points of $A' inter L_d$ are in $S_d$.
] <p6-thm-asymptotic>

This theorem does not need a computer. So $A_d$ is the cone that describes the large vectors. If $S_d$ contains vectors $n_i vb(w) + vb(r)_i$ with $n_i -> infinity$ and bounded $vb(r)_i$, then $vb(w) in A_d$. For $d = 4$ this holds for the three unit vectors by @p6-thm-main, so $A_4 = C_4$. The situation is different for $d = 5$, where we use @p6-thm-five-simplicial and so a computer. The first inequality in @p6-thm-five-inequality holds on $S_5 + vb(c)$ without the constant $90$, since $191 c_0 >= 90$. So it holds on $A_5$ in this form, and $A_5 != C_5$. By the periodicity $(1, 191, 0, 0) in A_5$. So $A_5 inter {p_2 = p_3 = 0}$ is given by $0 <= p_1 <= 191 p_0$. We determine $A_5$ in @p6-sec-cone-five.

#proof[
  (1) _Every elementary $d$-polytope has a vertex that lies in exactly $d$ facets, or a facet that is a simplex._ Let $L$ be a leaf of the tree of the blocks, or the only block. If $L$ is a simplex, its vertex outside the seam is simple. Let $L$ be not a simplex. We show that $L$ has a simplex facet that has no ridge in common with the seam; it is a facet of the polytope. If $L = pyr^r (hs(m))$ with $m >= 5$, take a facet over another $T_i$: two of them meet in a face of dimension $r$, and $r = d + 1 - m < d - 2$. If $L = pyr^(d - 3)(K)$, all vertices of $K$ have degree at least $4$, so $2 f_0 <= f_1$, and the sum of $4 - f_0 (F)$ over the $2$-faces $F$ of $K$ is $4 f_2 - 2 f_1 = 8 - 4 f_0 + 2 f_1 >= 8$. So $K$ has at least eight triangles, and at least four of them have no edge in common with a given one and are different from it.

  Stacking, that is, gluing a simplex to a simplex facet without merging, adds $binom(d, 2)$ to $p_0$ and does not change the other $p_j$. The result has a simple vertex and simplex facets. The polar operation, cutting off a simple vertex, adds $binom(d, 2)$ to $p_(d - 2)$, and gives a simplex facet. If $P$ has a simple vertex, cut it off and stack on the new facet. Otherwise stack on a simplex facet and cut off the new vertex. In both cases the result $hat(P)$ has a simplex facet, and both numbers have grown by $binom(d, 2)$. Now glue $hat(P)$ and $hat(Q)$ along these facets without merging. This adds $binom(d, 2)$ to $p_0$ once more.

  The vector of the simplex is zero, so $vb(c) in S_d$ by (1). Hence $S_d + vb(c) subset C_d$ and $A_d subset C_d$. The set $S_d + vb(c)$ contains $vb(c)$ and generates the group $L_d$, which has rank $d - 1$ by @p6-eq-elements. So $dim A_d = d - 1$.

  (2) holds by the definition of $A_d$ and $L_d$.

  (3) By (1) the set $G = S_d + vb(c)$ is closed under addition. It contains $vb(c)$, so it generates $L_d$. Choose finitely many $vb(g)_i in G$ that generate the group $L_d$ and for which the cone $A_0$ generated by them contains $A' without {0}$ in its interior. This is possible, because the convex cone generated by $G$ has the same interior as its closure $A_d$, and the unit vectors in $A'$ form a compact set. Every $vb(x) in A_0 inter L_d$ can be written as $sum_i n_i vb(g)_i + vb(u)$ with integers $n_i >= 0$ and $vb(u)$ in the finite set of the elements of $L_d$ of the form $sum_i r_i vb(g)_i$ with $0 <= r_i < 1$. Write each of these $vb(u)$ as a linear combination of the $vb(g)_i$ with integer coefficients, and let $M$ be larger than the absolute values of all these coefficients. Then $vb(x) + M sum_i vb(g)_i in G$ for all $vb(x) in A_0 inter L_d$. So all points of $L_d$ in $A_0 + vb(a)$, $vb(a) = M sum_i vb(g)_i - vb(c)$, are in $S_d$. By compactness $vb(x) - vb(a) in A_0$ for all $vb(x) in A'$ of sufficiently large norm. So all but finitely many points of $A' inter L_d$ lie in $A_0 + vb(a)$.
]
