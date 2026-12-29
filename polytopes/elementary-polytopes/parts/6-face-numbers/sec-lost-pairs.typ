#import "notation.typ": *

= The $(d - 3)$-simplicial polytopes <p6-sec-lost-pairs>

For $d >= 6$ let $P$ be a $(d - 3)$-simplicial elementary $d$-polytope. Then $p_j (P) = 0$ for $j >= 3$, and only $p_0, p_1, p_2$ remain. By @p6-thm-middle $p_2 <= c_d (p_0 + p_1)$. We show that $p_0$ is not needed and give an explicit constant.

#theorem[
  Let $d >= 6$. For every $(d - 3)$-simplicial elementary $d$-polytope
  $ p_2 <= (d - 3)/(d - 5) thin p_1 , $
  with equality only for the stacked polytopes, where both sides are zero. In particular $p_2 <= 3 p_1$ for $d = 6$.
] <p6-thm-second-number>

Let $P$ be glued from $d$-simplices. Its combinatorial type is determined by the blocks, the seams and the merged ridges. Let $m$ be the number of all merged ridges, and $q$ the number of all sets with $d - 2$ elements that are lost in the gluings. No set is counted twice, because a set that is lost is not a face any more, and it does not become one later. By @p6-eq-lambda-additive $m = lambda_1 (P)$ and $q = lambda_2 (P)$. So these numbers do not depend on the order of the gluings. For $d >= 5$ the same holds for $lambda_3 (P)$, the number of the lost sets with $d - 3$ elements; for $d = 4$ no set with one element is lost. In particular, if no set with $d - 3$ elements is lost in the gluings of $P$, then the same is true for every order and for every part of $P$ behind a seam.

#theorem[
  Let $d >= 4$, and let $P$ be glued from $d$-simplices such that in no gluing a set with $d - 3$ elements is lost. If $m >= 1$, then $q <= m - 1$. If $m = 0$, then $q = 0$.
] <p6-thm-lost-pairs>

#proof(title: [Proof of @p6-thm-second-number from @p6-thm-lost-pairs])[
  Since $d - 3 >= 3$, all blocks are simplices @p4-prop-k-simplicial, and by @p6-lem-smallest-face (2) no set with $d - 3$ elements is lost. So $lambda_j (P) = 0$ for $j >= 3$, and @p6-thm-polygon-numbers (3) gives
  $ p_1 = binom(d - 1, 2) m - 2 (d - 2) q , quad quad p_2 = binom(d - 2, 2) q . $
  Hence $(d - 3) p_1 - (d - 5) p_2 = (d - 3) binom(d - 1, 2) (m - q)$. For $m = 0$ the polytope is stacked and $p_1 = p_2 = 0$, and for $m >= 1$ this number is positive.
]

The proof shows more: if $P$ is not stacked, then $(d - 3) p_1 - (d - 5) p_2 >= (d - 3) binom(d - 1, 2)$. For example $3 p_1 - p_2 >= 30$ for $d = 6$. The bound in @p6-thm-lost-pairs is attained by one gluing with two merged ridges, for which $q = 1$. For $d = 4$ the inequality $p_1 >= 0$, that is, $q <= 3 m \/ 4$, is stronger than @p6-thm-lost-pairs, and for $d = 5$ the theorem says that $p_1 = 6 (m - q)$ is positive for $m >= 1$. By polarity $p_(d - 4) <= (d - 3)/(d - 5) thin p_(d - 3)$ for the $(d - 3)$-simple elementary $d$-polytopes, $d >= 6$.

*Notation.* For a polytope $Q$ and a set $tau$ of vertices let $c_Q (tau)$ be the number of the facets of $Q$ that contain $tau$. If $conv tau$ is a face of $Q$ and $h = dim (Q \/ conv tau)$, then $c_Q (tau) >= h + 1$, with equality if and only if the quotient is a simplex. Let $Q$ be glued from simplices, and suppose that no set with $d - 3$ elements is lost. Let $B$ be a block of $Q$, $v in B$, and let $T = B without {v}$ be a facet of $Q$. Let
- $J$ be the set of the $j in T$ for which $T_j = B without {j}$ is a seam, and $K = T without J$;
- $Q_j$, for $j in J$, be the part of $Q$ behind $T_j$, as seen from $B$. So $T_j$ is a facet of $Q_j$, and $Q$ is obtained from $B$ by gluing all the $Q_j$;
- $cal(S)(Q, T)$ be the set of the $D subset T$ with two or three elements for which $Q \/ conv(T without D)$ is a simplex. With a set of three elements it contains its subsets with two elements.
We call a pair ${j, x} subset B$ with $j in J$ _black_ if the ridge $conv(B without {j, x})$ is merged in one of these gluings. No black pair contains $v$, since $T$ is a facet of $Q$. Let $cal(S)_j = cal(S)(Q_j, T_j)$, and let $T_j = J_j union K_j$ be the partition for $Q_j$ and $T_j$. The set $T_j$ contains $v$, $K$ and $J without {j}$; so for $Q_j$ the element $v$ is one of the elements of the facet $T_j$, not the vertex of the block outside of it.

Let $D' subset B$ be non-empty and $tau = B without D'$. The seams $T_j$ that contain $tau$ are those with $j in D'$. So as in the proof of @p6-lem-count
$ c_Q (tau) = abs(D') + sum_(j in J inter D') (c_(Q_j) (tau) - 2) - ("number of the black pairs in" D') . $ <p6-eq-count-at-block>
Here $c_(Q_j) (tau) >= abs(D')$ for $j in J inter D'$, and for $abs(D') in {3, 4}$ equality holds if and only if $D' without {j} in cal(S)_j$.

#lemma[
  + All subsets of $K$ with two or three elements are in $cal(S)(Q, T)$.
  + Let $j in J$, and let $x, y in K$ be different. Then ${j, x} in cal(S)(Q, T)$ if and only if ${j, x}$ is black and ${x, v} in cal(S)_j$. We have ${j, x, y} in cal(S)(Q, T)$ if and only if ${j, x}$ and ${j, y}$ are black and ${x, y, v} in cal(S)_j$.
  + No element of $cal(S)(Q, T)$ contains two elements of $J$.
] <p6-lem-simple-sets>

#proof[
  Let $D subset T$ have two or three elements and $D' = D union {v}$. Then $D in cal(S)(Q, T)$ if and only if $c_Q (T without D) = abs(D')$. No black pair contains $v$. If $D subset K$, then the sum in @p6-eq-count-at-block is empty, and there is no black pair in $D'$. This is (1). If $D = {j, x}$ as in (2), then the number is $3 + c_(Q_j) (tau) - 2 - b$ with $c_(Q_j) (tau) >= 3$ and $b <= 1$. So it is $3$ if and only if $c_(Q_j)(tau) = 3$ and $b = 1$. For ${j, x, y}$ it is $4 + c_(Q_j)(tau) - 2 - b$ with $c_(Q_j)(tau) >= 4$ and $b <= 2$, and one argues in the same way. For (3) it is enough to consider $D = {j, k} subset J$. The number is at least $3 + 1 + 1 - 1 = 4$.
]

#lemma[
  + The sets with $d - 2$ elements that are lost in the gluings at $B$ are the sets $B without D'$ for the following $D' subset T$:
    - $D' = {j, x, y}$ with $j in J$, $x, y in K$, where ${j, x}$, ${j, y}$ are black and ${x, y} in cal(S)_j$;
    - $D' = {j, k, x}$ with $j, k in J$, $x in K$, where all three pairs are black, ${k, x} in cal(S)_j$ and ${j, x} in cal(S)_k$.
  + Let $j in J$, $x, y, z in K$, and let ${j, x}, {j, y}, {j, z}$ be black. Then ${x, y, z} in.not cal(S)_j$.
  + Let $j, k in J$, $x, y in K$, and let ${j, k}, {j, x}, {j, y}, {k, x}, {k, y}$ be black. Then ${k, x, y} in.not cal(S)_j$ or ${j, x, y} in.not cal(S)_k$.
] <p6-lem-lost-at-block>

#proof[
  (1) Let $abs(D') = 3$ and let $tau = B without D'$ be contained in a seam $T_j$. If $v in D'$, then $tau$ lies in the simplex $T$, a facet of $Q$, so it is not lost. Let $D' subset T$, and let $F$ be the smallest face of $Q$ that contains $tau$. Before the gluings at $B$ the set $conv tau$ is a face of $B$ and of all $Q_j$ that contain it, so it can be lost only in these gluings. By the proof of @p6-lem-smallest-face (2) $dim F$ is $d - 2$ if $tau$ is lost, and $d - 3$ if not. So $c_Q (tau) = 2$ if $tau$ is lost, and $c_Q (tau) >= 3$ if not. Now use @p6-eq-count-at-block, with $c_(Q_j)(tau) >= 3$. If $D'$ has one element in $J$, then $c_Q (tau) >= 3 + 1 - 2 = 2$, with equality in the first case of the lemma only. If it has two, then $c_Q (tau) >= 3 + 2 - 3 = 2$, with equality in the second case only. If $D' subset J$, then $c_Q (tau) >= 3 + 3 - 3 = 3$.

  (2), (3) Now $abs(D') = 4$, and $tau = B without D'$ has $d - 3$ elements. It is not lost, so in the same way the smallest face of $Q$ that contains it has dimension $d - 4$, and $c_Q (tau) >= 4$. In (2) this says $4 + c_(Q_j)(tau) - 2 - 3 >= 4$, so $c_(Q_j)(tau) >= 5$. In (3) it says $4 + c_(Q_j)(tau) + c_(Q_k)(tau) - 4 - 5 >= 4$, so the two numbers are not both $4$.
]

#remark[
  In a single gluing more sets can be lost than ridges are merged. Let $d >= 5$, and let $B$ be a block that contains $j, k, x, y, v$. At each of the facets $B without {j}$ and $B without {k}$ glue a polytope that consists of a simplex $C$ and of two leaves at $C without {x}$ and $C without {y}$, where each leaf merges only the ridge of its seam without $v$; merge the two ridges $conv(B without {j, x})$, $conv(B without {j, y})$ in the first of these gluings, and those with $k$ in the place of $j$ in the second one. Then glue a leaf at $T = B without {v}$ and merge the four ridges $conv(T without {a})$, $a in {j, k, x, y}$. For the part $Q_j$ behind $B without {j}$ the pairs ${x, v}$ and ${y, v}$ are in $cal(S)_j$, but ${x, y}$ is not, by @p6-lem-simple-sets. So no set is lost at $B$ before the last gluing, all pairs in ${j, k, x, y}$ except ${j, k}$ are in $cal(S)(Q, T)$, and no triple is. Hence in the last gluing five sets with $d - 2$ elements are lost, and four ridges are merged. In total $m = 12$ and $q = 5$: such a gluing is paid for by the earlier ones. For this we use an induction with a stronger statement.
] <p6-rem-five-lost>

#proposition[
  For $j in J$ let $N_j = {x in K : {j, x} in cal(S)(Q, T)}$ and $omega(j) = max(0, abs(N_j) - 1)$. Then
  $ m(Q) - q(Q) >= sum_(j in J) omega(j) . $
] <p6-prop-potential>

#proof[
  We write $omega(Q, T)$ for the right hand side and use induction on the number of the blocks. For one block all numbers are zero. Suppose that the statement holds for all $Q_j$ and $T_j$, and let $N_z^j$ and $omega_j (z)$, $z in J_j$, be the sets and numbers for $Q_j$ and $T_j$. So $N_z^j subset K_j$. For $j in J$ let
  $ A_j = {x in K : {j, x} "is black"} , quad kappa_j = A_j inter K_j , quad beta_j = A_j inter J_j , $
  and let $e_j$ be the number of the pairs in $A_j$ that are in $cal(S)_j$. For a black pair ${j, k} subset J$ let
  $ Y_(j k) = {x in A_j inter A_k : {k, x} in cal(S)_j "and" {j, x} in cal(S)_k} . $
  By @p6-lem-lost-at-block (1)
  $ m(Q) - q(Q) = sum_(j in J) (m(Q_j) - q(Q_j)) + sum_(j in J) (abs(A_j) - e_j) + sum_({j, k} "black") (1 - abs(Y_(j k))) . $ <p6-eq-balance>
  By @p6-lem-simple-sets, applied to $Q_j$ and $T_j$,
  $ e_j = binom(abs(kappa_j), 2) + sum_(z in beta_j) abs(N_z^j inter kappa_j) . $ <p6-eq-pairs-in-a>
  All triples in $kappa_j$ are in $cal(S)_j$, so $abs(kappa_j) <= 2$ by @p6-lem-lost-at-block (2), and $abs(kappa_j) - binom(abs(kappa_j), 2) = min(1, abs(kappa_j))$.

  For a black pair ${j, k} subset J$ let $pi_j (k) = max(0, abs(Y_(j k)) - 1)$ if $k in J_j$, and $pi_j (k) = abs(Y_(j k) inter beta_j)$ if $k in K_j$.

  _Claim 1. $omega(Q_j, T_j) + abs(A_j) - e_j >= omega(j) + sum_k pi_j (k)$, where the sum is over the $k$ for which ${j, k} subset J$ is black._ Let $z in beta_j$. The set $N_z^j$ contains $N_z^j inter kappa_j$, a subset of $K$; all $k in J inter K_j$ for which ${j, k}$ is black and $z in Y_(j k)$; and $v$, if $v in K_j$ and ${z, v} in cal(S)_j$. Let $epsilon_z$ be $1$ in the last case and $0$ otherwise. Since $omega_j (z) + 1 >= abs(N_z^j)$,
  $ omega_j (z) + 1 - abs(N_z^j inter kappa_j) >= abs({k in J inter K_j : {j, k} "black", z in Y_(j k)}) + epsilon_z . $
  We add these inequalities for all $z in beta_j$. The first terms on the right hand side give the sum of the $pi_j (k)$ with $k in K_j$. If $k in J_j$ and ${j, k}$ is black, then $Y_(j k) subset K_j$ by @p6-lem-simple-sets (3), so $Y_(j k) subset N_k^j$ and $omega_j (k) >= pi_j (k)$, and $k in.not beta_j$, because $beta_j subset K$. With @p6-eq-pairs-in-a we get
  $ omega(Q_j, T_j) + abs(A_j) - e_j >= min(1, abs(kappa_j)) + sum_(z in beta_j) epsilon_z + sum_k pi_j (k) . $
  It remains to show $omega(j) <= min(1, abs(kappa_j)) + sum_z epsilon_z$. By @p6-lem-simple-sets (2) $N_j = {x in A_j : {x, v} in cal(S)_j}$. If $v in K_j$, then $abs(N_j) = abs(kappa_j) + sum_z epsilon_z$. If $v in J_j$, then $N_j subset K_j$, so $N_j subset kappa_j$. In both cases the inequality follows from $abs(kappa_j) - 1 <= min(1, abs(kappa_j))$.

  _Claim 2. $pi_j (k) + pi_k (j) >= abs(Y_(j k)) - 1$ for every black pair ${j, k} subset J$._ This is clear if $k in J_j$ or $j in J_k$. Let $k in K_j$ and $j in K_k$. Suppose that two elements $x, y$ of $Y_(j k)$ are neither in $beta_j$ nor in $beta_k$. Then they are in $K_j inter K_k$. So ${k, x, y} subset K_j$ is in $cal(S)_j$, and ${j, x, y} subset K_k$ is in $cal(S)_k$. This contradicts @p6-lem-lost-at-block (3). So at most one element of $Y_(j k)$ is not counted on the left hand side.

  By @p6-eq-balance, the induction hypothesis and the two claims
  $ m(Q) - q(Q) >= sum_(j in J) omega(j) + sum_({j, k} "black") (pi_j (k) + pi_k (j) + 1 - abs(Y_(j k))) >= sum_(j in J) omega(j) . $
]

#proof(title: [Proof of @p6-thm-lost-pairs])[
  We use induction on the number of the blocks; for one block $m = q = 0$. Let $L$ be a leaf of the tree of the blocks, $T$ its seam, $Q$ the rest and $B = T union {v}$ the block of $Q$ at $T$. Let $A$ be the set of the $x in T$ for which $conv(T without {x})$ is merged in the gluing of $L$ to $Q$. If $A = emptyset$, then no set other than $T$ is lost by @p6-lem-lost (1), so $m$ and $q$ are the same for $P$ and $Q$, and the statement holds by induction.

  Let $A != emptyset$. We use the notation above for $Q$ and $T$. By @p6-lem-which-lost a subset $D$ of $T$ with two elements belongs to a lost set $T without D$ if and only if $D subset A$ and $D in cal(S)(Q, T)$. For $D$ with three elements the same holds for $d >= 5$, so $A$ contains no triple in $cal(S)(Q, T)$; for $d = 4$ this is the vertex condition. Let $kappa = A inter K$ and $beta = A inter J$. By @p6-lem-simple-sets $abs(kappa) <= 2$, and the number of the pairs that are lost is $binom(abs(kappa), 2) + sum_(z in beta) abs(N_z inter kappa)$. So by @p6-prop-potential
  $ m(P) - q(P) >= min(1, abs(kappa)) + sum_(z in beta) (1 + omega(z) - abs(N_z inter kappa)) . $
  The terms of the sum are non-negative, since $omega(z) >= abs(N_z) - 1$. If $kappa != emptyset$, then the first term is $1$. If $kappa = emptyset$, then $beta != emptyset$, and every term of the sum is at least $1$.
]

== The cone for $d = 6$ <p6-sec-ten-rays>

Which numbers $N$, $m$, $q$ occur together? Here $N$ is the number of the gluings. For $d = 6$ we can determine the cone, with a computer.

#theorem(name: "with a computer")[
  The closed convex cone generated by the vectors $(p_0, p_1, p_2)$ of the $3$-simplicial elementary $6$-polytopes has exactly ten extreme rays. In cyclic order they are generated by
  $ &(1, 0, 0), quad (0, 1, 0), quad (0, 2, 3), quad (2, 74, 147), quad (1, 22, 48), quad (1, 12, 30), \
    &(91, 952, 2466), quad (107, 824, 2322), quad (49, 220, 630), quad (32, 114, 327) . $
  The first two rays contain vectors of polytopes, the other eight do not.
] <p6-thm-ten-rays>

In particular $p_2 <= 109/38 thin p_1$, and $109 \/ 38 = 2.868...$ is best possible, while @p6-thm-second-number gives $3$. @p6-tab-ten-rays contains the same cone in the coordinates $(N, m, q)$, where $(p_0, p_1, p_2) = (15 N - 5 m + q, 10 m - 8 q, 6 q)$.

#figure(
  table(columns: 4, align: (center, center, left, center), inset: 4pt,
    [ray], [$(N, m, q)$], [inequality, equality on this ray and the next one], [minimum],
    [1], [$(1, 0, 0)$], [$q >= 0$], [$0$],
    [2], [$(7, 21, 0)$], [$15 N - 5 m + q >= 0$, that is, $p_0 >= 0$], [$0$],
    [3], [$(5, 18, 15)$], [$18 N - 5 m >= 0$], [$3$],
    [4], [$(15, 54, 49)$], [$53 N - 12 m - 3 q >= 0$], [$21$],
    [5], [$(12, 43, 40)$], [$21 N - 4 m - 2 q >= 0$], [$11$],
    [6], [$(22, 78, 75)$], [$129 N - 21 m - 16 q >= 0$], [$71$],
    [7], [$(120, 424, 411)$], [$372 N - 51 m - 56 q >= 0$], [$214$],
    [8], [$(112, 392, 387)$], [$15 N + 51 m - 56 q >= 0$], [$15$],
    [9], [$(158, 530, 525)$], [$60 N + 1359 m - 1390 q >= 0$], [$60$],
    [10], [$(101, 330, 327)$], [$109 m - 110 q >= 0$], [$0$],
  ),
  caption: [The cone of the $3$-simplicial elementary $6$-polytopes. The last column is the minimum of the left hand side over all these polytopes except the simplex.],
) <p6-tab-ten-rays>

The proof uses that a part behind a seam influences the rest only through finitely many data. We use the notation above, for any $d >= 6$. The _state_ of $(Q, T)$ consists of the set $J subset T$ and of $cal(S)(Q, T)$, up to bijections of $T$.

#lemma[
  Let $B$ be a set with $d + 1$ elements, $v in B$, $T = B without {v}$ and $J subset T$. For $j in J$ let $Q_j$ be glued from simplices such that no set with $d - 3$ elements is lost, and let $T_j = B without {j}$ be a facet of $Q_j$; the $Q_j$ have no other vertices in common. Let a set of pairs in $T$ be given, called black, each of which contains an element of $J$. If the statements (2) and (3) of @p6-lem-lost-at-block hold, then all $Q_j$ can be glued to $B$ such that exactly the ridges $conv(B without {j, x})$ with ${j, x}$ black are merged, and no set with $d - 3$ elements is lost.
] <p6-lem-admissible-step>

#proof[
  We glue the $Q_j$ one after the other. In the gluing of $Q_k$ we merge the ridges of the black pairs ${k, x}$ with $x in.not J$ or with $Q_x$ glued before. The facet $T_k$ is present before this gluing, because the ridge of a black pair ${j, k}$ is not merged in the gluing of $Q_j$ if $k$ comes later. If the lemma fails, consider the first gluing, say of $Q_k$, in which the vertex condition fails or a set with $d - 3$ elements is lost. The assumptions hold also for the set $J'$ of the elements that have been used so far, including $k$, and for the pairs that have been merged so far, and we write $J$ for $J'$.

  Suppose that the vertex condition fails at $p$. Then ${k, x}$ is black for all $x in T_k without {p}$. Since $v$ is in no black pair, $p = v$. Both quotients at $v$ are simplices. Choose $D' subset T$ with four elements and $k in D'$, and $tau = B without D'$. Both parts have a simplex as quotient at $conv tau$, and three ridges that contain $tau$ are merged. If a set $tau = B without D'$ with $d - 3$ elements is lost, then the same is true by @p6-lem-which-lost. In both cases four facets on each side contain $tau$, and the number in @p6-eq-count-at-block is $4 + 4 - 2 - 3 = 3$.

  But this number is always at least $4$. Let $i = abs(J inter D')$ and let $b$ be the number of the black pairs in $D'$, so that the number is at least $4 + 2 i - b$. For $i >= 3$ we have $b <= 6$. For $i = 2$ we have $b <= 5$, and for $i = 1$ we have $b <= 3$. So it is smaller than $4$ only if $i = 2$, $b = 5$ or $i = 1$, $b = 3$, and in both cases only if all $c_(Q_j)(tau)$, $j in J inter D'$, are $4$. These are the cases that are excluded by (3) and (2) of @p6-lem-lost-at-block.
]

By @p6-lem-simple-sets the state of $(Q, T)$ is determined by $J$, the black pairs and the states of the $(Q_j, T_j)$, together with the bijections of the sets $T_j$; and by @p6-lem-lost-at-block (1) the same data determine how many sets with $d - 2$ elements are lost at $B$. These polytopes are $(d - 3)$-simplicial if $d >= 6$ @p4-prop-k-simplicial. Every polytope as in @p6-thm-lost-pairs, except the simplex, is obtained by gluing a leaf $L$ to some $Q$ along $T$, with a set $A subset T$ of merged ridges as in the proof of @p6-thm-lost-pairs. By @p6-lem-which-lost this is possible if and only if $A$ contains no triple in $cal(S)(Q, T)$; the vertex condition follows, because all $d - 1 >= 5$ other elements of $T$ would be in $A$. For $d = 6$ there are at most $837$ states.

#proof(title: [Proof of @p6-thm-ten-rays])[
  _The inequalities._ Let $ell (N, m, q) = a N + b m + c q$ be one of the ten linear forms. Suppose that $V$ is an integer valued function on the states that occur such that $V <= 0$ for the simplex; $V(Q, T) <= sum_(j in J) V(Q_j, T_j) + a abs(J) + b m_B + c q_B$ in all cases of @p6-lem-admissible-step, where $m_B$ and $q_B$ are the numbers of the black pairs and of the sets lost at $B$; and $V(Q, T) + a + b abs(A) + c q_A >= mu$ for all $A$ as above, where $q_A$ is the number of the pairs in $A$ that belong to $cal(S)(Q, T)$. Then $ell >= V$ for all $(Q, T)$ by induction, and $ell >= mu$ for all polytopes except the simplex. Such functions are found by a computer, with $mu$ as in the last column of @p6-tab-ten-rays, see @p6-comp-ten-rays.

  _The rays._ The first ray belongs to a stacked polytope, the second one to $hs(7)^*$. For each of the other rays the computer found a polytope in which a part $(Q', T')$ is contained in another part $(Q, T)$ with the same state, and the difference of their vectors $(N, m, q)$ lies on the ray. By the remarks above one can replace $(Q', T')$ by a copy of $(Q, T)$, and repeat this. The vectors $(N, m, q)$ then grow by the same difference each time, so the ray is in the closed cone.

  Each of the ten forms is zero on two consecutive rays and positive on the other eight. So the cone generated by the ten rays is given by the ten inequalities. Each of the rays 3 to 10 lies on a facet with a positive minimum, so it contains no vector of a polytope.
]

#computation[
  The programs are in the folder `code/part-6/`. The program `dimension_6_potentials.cpp` computes for each of the ten forms the largest possible $V$, beginning with $V = 0$ for the simplex, by repeated application of all steps in @p6-lem-admissible-step until nothing changes. After at most $16$ rounds this is the case, and so all inequalities hold; $737$ of the $837$ states occur. The minimum over the last leaf is the number in @p6-tab-ten-rays. As a control the program tests each $V$ in $200000$ random steps, in which the conditions are taken directly from @p6-lem-simple-sets and @p6-lem-lost-at-block.

  The program `dimension_6_families.py` contains for each of the rays 3 to 10 one polytope with two parts $(Q, T)$ and $(Q', T')$. It builds both parts from their facets. In every gluing it checks that the seam is a facet and that the vertex condition holds, and at the end that no set with three elements is lost. It reads off the two states and the numbers $N$, $m$, $q$ from the facets, finds a bijection $T' -> T$ between the states, and checks that the growth lies on the ray. The largest part has $232$ gluings. For the family with $p_0 = 0$ in @p6-rem-ten-rays the growth of $(N, m, q)$ is $(30, 100, 50)$, and it is checked in the same way.
] <p6-comp-ten-rays>

#remark[
  + The equation $p_0 = 0$ holds for infinitely many of these polytopes, not only for $hs(7)^*$. Glue leaves to six of the seven facets of a simplex $B$ and merge all $21$ ridges of $B$. Then $(N, m, q) = (6, 21, 15)$ and $(p_0, p_1, p_2) = (0, 90, 90)$. There is also a periodic family, see @p6-comp-ten-rays.
  + For all $d >= 6$ the quotient $q \/ m$ comes arbitrarily close to $109 \/ 110$. So @p6-thm-lost-pairs is almost best possible for large $m$ too. We do not know the supremum of $q \/ m$ for $d >= 7$. To see the first statement, start with $d = 6$. If one adds a new vertex to all blocks and to all seams, and leaves the merged pairs of each gluing unchanged, then this vertex $u$ lies in the set $K$ of every block, in no black pair, and it is never the vertex $v$. By @p6-lem-simple-sets and induction the elements of $cal(S)(Q, T)$ that do not contain $u$ remain the same. The conditions in @p6-lem-admissible-step, the lost sets in @p6-lem-lost-at-block (1) and the condition on the set $A$ of the last leaf involve only sets of black pairs, so they do not change, and $N$, $m$, $q$ do not change. (The new polytope is not a pyramid over the old one.) So all triples $(N, m, q)$ for $d$ also occur for $d + 1$.
] <p6-rem-ten-rays>
