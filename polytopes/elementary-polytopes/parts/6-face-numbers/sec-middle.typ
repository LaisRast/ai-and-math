#import "notation.typ": *

= The middle polygon numbers for $d >= 6$ <p6-sec-middle>

The analogue of @p6-thm-five for $d >= 6$ is false. The reason is the next theorem, in the quantitative form of @p6-thm-middle. By @p6-lem-polygon-numbers (2) it says that the four outer numbers $p_0, p_1, p_(d - 3), p_(d - 2)$ of an elementary polytope are all zero only for the simplex.

#theorem[
  Let $d >= 4$. An elementary $d$-polytope that is $3$-simplicial and $3$-simple is a simplex. In particular, for $d >= 6$ and $3 <= k <= d - 3$ an elementary $d$-polytope that is $k$-simplicial and $(d - k)$-simple is a simplex.
] <p6-thm-k-simplicial>

For $d <= 5$ this holds for all polytopes: by @p6-lem-polygon-numbers (2) all polygon numbers are zero. For $d >= 6$ it is false for polytopes that are not elementary, for example for the half-cube, which is $3$-simplicial and $(d - 3)$-simple [NZ24, §1]; and Novik and Zheng constructed infinitely many $3$-simplicial and $3$-simple $6$-polytopes [NZ24, §5.1]. For $d >= 5$ one cannot replace $3$-simple by $2$-simple, or $3$-simplicial by $2$-simplicial, in the theorem, by the examples $hs(d + 1)^*$ and $hs(d + 1)$ (@p6-cor-all-k). The next theorem is a quantitative version.

#theorem[
  Let $d >= 6$. There is a constant $c_d$ such that for every elementary $d$-polytope $P$ and every $j$
  $ p_j (P) <= c_d (p_0 (P) + p_1 (P) + p_(d - 3)(P) + p_(d - 2)(P)) . $
] <p6-thm-middle>

#corollary[
  + Let $d >= 5$ and $0 <= j <= d - 2$. There is an elementary $d$-polytope for which $p_j$ is the only polygon number that is not zero, if and only if $j in {0, 1, d - 3, d - 2}$.
  + For $d >= 4$ the cone $C_d$ is simplicial if and only if $d <= 5$.
] <p6-cor-not-simplicial>

#proof[
  (1) For the four values of $j$ take the polytopes of $1$, $t$, $t^(d - 3)$ and $t^(d - 2)$ in @p6-eq-elements. For the others the four outer numbers are zero, and @p6-thm-k-simplicial applies. (2) For $d = 4$ the vectors $1, t, t^2$ occur in @p6-eq-elements, and for $d = 5$ use @p6-thm-five. Let $d >= 6$. A simplicial cone of dimension $d - 1$ has $d - 1$ facets. So by @p6-thm-facets-of-cone, if $C_d$ were simplicial, it would be the orthant, and it would contain $t^2$. But the elements of $C_d$ satisfy the inequality in @p6-thm-middle for $j = 2$, and $t^2$ does not.
]

== Bad sets <p6-sec-good-bad>

Let $P$ be an elementary $d$-polytope with a fixed decomposition into blocks along seams, and let $cal(T)$ be the tree of the blocks.

#lemma[
  + The blocks that contain a given set $sigma$ of vertices form a subtree of $cal(T)$, possibly empty.
  + Let $B$ be a block that is a simplex, and let $sigma subset B$ have $k$ elements, $1 <= k <= d - 2$. Then $k - 1 <= dim cl(sigma) <= k$. If $P$ is $k$-simplicial, then $conv sigma$ is a face of $P$. If $P$ is also $(d - k)$-simple, then $P \/ conv sigma$ is a simplex.
] <p6-lem-smallest-face>

#proof[
  (1) Let two blocks contain $sigma$. Each seam on the path between them in $cal(T)$ has the two blocks on different sides, and so it contains $sigma$. So all blocks on the path contain $sigma$.

  (2) We build $P$ from $B$ by gluing the other parts one after the other, and consider the smallest face $F$ of the present polytope $P'$ that contains $sigma$. At the beginning $F = conv sigma$, of dimension $k - 1$. Let $P'$ be a piece of $P''$ at the seam $Sigma$. If $F$ does not lie in $aff Sigma$, then by @p4-prop-cut (1) $F$ is the part in $P'$ of a face of $P''$ of the same dimension, and this is the smallest one that contains $sigma$, because every face of $P''$ that contains $sigma$ meets $P'$ in a face that contains $F$. If $F$ lies in $aff Sigma$, then it is a face of the simplex $conv Sigma$, so $F = conv sigma$, and by @p6-lem-lost (2) the smallest face of $P''$ that contains $sigma$ is $conv sigma$ or $hat(sigma)$, of dimension $k$. So the dimension grows only in a gluing in which $F = conv sigma$ and $sigma$ is lost. (In the first case the new face can have more vertices than $F$, but it has the same dimension.) Once the dimension is
  $k$, we have $F != conv sigma$, and $F$ does not lie in the hyperplane of a later seam. So the dimension does not grow any more. If $P$ is $k$-simplicial, then $cl(sigma)$ is a simplex, so $conv sigma$ is a face of $P$. If $P$ is also $(d - k)$-simple, then this $(k - 1)$-face lies in exactly $d - k + 1$ facets, so $P \/ conv sigma$ is a simplex.
]

#lemma[
  Let $sigma$ be a set of $k = d - h$ vertices that is contained in a block, $h, k >= 1$, and let all blocks that contain $sigma$ be simplices. Let $r$ be the number of the seams that contain $sigma$, and $l$ the number of the sets $rho$ with $d - 1$ elements such that $sigma subset rho subset Sigma$ for one of these seams $Sigma$ and $conv rho$ is not a face of $P$. Then the number of the facets of $P$ that contain $sigma$ is
  $ h + 1 + r (h - 1) - l . $ <p6-eq-count>
] <p6-lem-count>

We do not assume that $conv sigma$ is a face of $P$.

#proof[
  By @p6-lem-smallest-face (1) there are $r + 1$ blocks that contain $sigma$. In each of them $sigma$ lies in $h + 1$ facets. We glue the blocks one after the other, and begin with a block that contains $sigma$. A gluing along a seam that does not contain $sigma$ does not change the number of the facets that contain $sigma$. In a gluing along a seam $Sigma supset sigma$ the facet $conv Sigma$ of both parts disappears, and for every merged ridge $conv rho$ with $sigma subset rho$ two facets that contain $sigma$ become one. A merged facet that belongs to a ridge $conv rho$ with $sigma subset.not rho$ does not contain $sigma$. So the number of the facets is $(r + 1)(h + 1) - 2 r - l'$, where $l'$ is the number of all pairs of a gluing and a ridge that is merged in it and contains $sigma$.

  We have $l' = l$. A ridge $conv rho$ in a seam $Sigma$ is a face of both parts when the gluing along $Sigma$ is made, so it has not been merged before. If it is merged, it is not a face any more, and it does not become one later, because by @p4-prop-cut (1) a face of a polytope whose vertices lie in a piece is a face of the piece. Conversely let $conv rho$ be not a face of $P$, and consider the first gluing along a seam that contains $rho$. If $conv rho$ is not merged there, it is a face of the result. Suppose that it stops being a face in a later gluing, along a seam $Sigma'$ and with the result $P''$. The first seam $Sigma supset rho$ is a section of $P''$, so by @p6-lem-lost (2) the smallest face of $P''$ that contains $rho$ has dimension $d - 1$. If $rho subset.not Sigma'$, then by @p4-prop-cut (1) this dimension would still be $d - 2$. So $rho subset Sigma'$, and $conv rho$ is merged in this gluing. So every $rho$ in the definition of $l$ is merged exactly once.
]

For different ridges in the same seam it is convenient to use colours. We call a set $rho$ as in @p6-lem-count _black_ if $conv rho$ is not a face of $P$, and _white_ if it is.

We apply @p6-lem-count to sets with $d - 2$, $d - 3$ and $3$ elements at the same time (for $d = 5, 6$ two of these numbers are equal). Let $d >= 5$. A subset $sigma$ of a block that is a simplex is _bad_ if one of the following holds:
#[
#set enum(numbering: "(a)")
+ $abs(sigma) = d - 2$, and $sigma$ lies in more than $3$ facets of $P$;
+ $abs(sigma) = d - 3$, and $sigma$ lies in more than $4$ facets of $P$;
+ $abs(sigma) = 3$, and $conv sigma$ is not a face of $P$.
]

#lemma[
  If $P$ is $3$-simplicial and $3$-simple, then no set is bad.
] <p6-lem-no-bad>

#proof[
  For $abs(sigma) = 3$ use @p6-lem-smallest-face (2). Let $abs(sigma)$ be $d - 2$ or $d - 3$, and let $e$ be the dimension of $F = cl(sigma)$. By @p6-lem-smallest-face (2) $d - 4 <= abs(sigma) - 1 <= e <= d - 2$. The facets that contain $sigma$ are those that contain $F$. Since $P$ is $3$-simple, there are exactly $d - e <= d - abs(sigma) + 1$ of them. This number is $3$ for $abs(sigma) = d - 2$ and $4$ for $abs(sigma) = d - 3$.
]

#lemma(name: "star lemma")[
  Let $d >= 5$. Let $B$ be a block that is a simplex, with at least one neighbour in $cal(T)$ that is a leaf and at most two neighbours that are not leaves, and let its neighbours that are leaves be simplices. Then $B$ contains a bad set $sigma$ such that all blocks that contain $sigma$ are $B$ and leaves adjacent to $B$.
] <p6-lem-star>

#proof[
  A seam in $B$ is the set $B without {i}$ for a vertex $i$ of $B$. Let $J$ be the set of the $i$ for which it is the seam of a leaf, $K$ the set of the $i$ for which it is not a seam, and $X = J union K$. So $J != emptyset$ and $abs(X) >= d - 1$. For $i in J$ and $x in X$, $x != i$, we give the pair $i x$ the colour of the set $B without {i, x}$. In the following only pairs that meet $J$ are considered.

  For $S subset X$ with $3 <= abs(S) <= d - 1$ let $sigma = B without S$, $s = abs(S inter J)$, and let $beta(S)$ be the number of the black pairs in $S$. The seams that contain $sigma$ are the sets $B without {i}$ with $i in S inter J$. So $sigma$ has the property in the lemma, and by @p6-lem-count with $h = abs(S) - 1$ it lies in exactly
  $ abs(S) + s (abs(S) - 2) - beta(S) $ <p6-eq-star-count>
  facets of $P$. Suppose that none of these sets is bad. Then
  $ beta(S) >= s "if" abs(S) = 3 , quad quad beta(S) >= 2 s "if" abs(S) = 4 , quad quad beta(S) <= (d - 4) s "if" abs(S) = d - 2 . $ <p6-eq-three-sizes>
  The first two statements are (a) and (b). For the third one $abs(sigma) = 3$, so $conv sigma$ is a $2$-face of $P$ and lies in at least $d - 2$ facets. Since $abs(X) >= d - 1 >= 4$, there are sets $S$ of all three sizes.

  - _$abs(J) >= 4$._ For $S subset J$ with four elements $beta(S) <= 6 < 8 = 2 s$, a contradiction.
  - _$abs(J) = 3$._ Let $S = J union {x}$ with $x in K$. Then $beta(S) >= 6$, so all six pairs in $S$ are black. Hence all pairs are black. Since $abs(K) >= d - 4$, there is a set $S$ with two elements of $J$ and $d - 4$ elements of $K$. For it $beta(S) = 1 + 2 (d - 4) > (d - 4) s$, a contradiction.
  - _$abs(J) = 2$._ Let $S = J union {x, y}$ with $x, y in K$. It contains five pairs that meet $J$, and $beta(S) >= 4$. So at most one of them is white. Any two pairs that meet $J$ lie in a set $S$ of this kind. So at most one pair is white, and there is an $i in J$ such that $i x$ is black for all $x in K$. Since $abs(K) >= d - 3$, there is a set $S$ that consists of $i$ and $d - 3$ elements of $K$. For it $beta(S) = d - 3 > (d - 4) s$, a contradiction.
  - _$J = {i}$._ For $S = {i, x, y}$ @p6-eq-three-sizes says that $i x$ or $i y$ is black. So at most one pair $i x$ is white. Since $abs(K) >= d - 2$, there are $d - 3$ elements $x$ of $K$ for which $i x$ is black. Together with $i$ they form a set $S$ with $beta(S) = d - 3 > (d - 4) s$, a contradiction.
]

#lemma(name: "seam lemma")[
  Let $d >= 5$. Let $Sigma$ be a seam between two blocks $B$, $B'$ that are simplices, and let each of them have at most one other seam. Then $Sigma$ contains a bad set $sigma$ that lies in no other block than $B$ and $B'$.
] <p6-lem-seam>

#proof[
  For every other seam $Sigma'$ in $B$ or $B'$ the set $Sigma without Sigma'$ has one element. Let $X subset Sigma$ be the set of the elements that do not occur in this way, so $abs(X) >= d - 2$. For a non-empty set $S subset X$ let $sigma = Sigma without S$. No other seam in $B$ or $B'$ contains $sigma$, so by @p6-lem-smallest-face (1) $sigma$ lies in no other block. By @p6-lem-count with $h = abs(S)$ and $r = 1$ it lies in exactly $2 abs(S) - l$ facets, where $l$ is the number of the $x in S$ for which $Sigma without {x}$ is black.

  Suppose that none of these sets is bad. For $abs(S) = 2$ we have $abs(sigma) = d - 2$ and $4 - l <= 3$. So $Sigma without {x}$ is white for at most one $x in X$. Hence there is a set $S subset X$ with $d - 3$ elements for which $l = abs(S)$. Then $sigma$ has three elements and lies in only $d - 3$ facets, so $conv sigma$ is not a $2$-face of $P$. So $sigma$ is bad, a contradiction.
]

#proof(title: [Proof of @p6-thm-k-simplicial])[
  For $3 <= k <= d - 3$ a $k$-simplicial and $(d - k)$-simple polytope is $3$-simplicial and $3$-simple. So it is enough to prove the first statement, and for $d <= 5$ we have already seen it. Let $d >= 6$, let $P$ be a counterexample, and fix a decomposition into blocks.

  _All blocks are simplices._ A block that is not a simplex has a $3$-face $G$ that is not a tetrahedron: the $3$-polytope $K$ or an octahedron. It does not lie in a seam. So $G = F inter B$ for a $3$-face $F$ of $P$. Since $P$ is $3$-simplicial, $F$ is a tetrahedron. The vertices of $G$ are vertices of $F$, so $G = F$, a contradiction.

  As $P$ is not a simplex, $cal(T)$ has at least two nodes. We remove all leaves of $cal(T)$, or only one of them if $cal(T)$ has two nodes, and take a node $B$ of degree at most $1$ in the tree that remains. It has a neighbour that is a leaf of $cal(T)$, and at most one neighbour that is not. By @p6-lem-star $B$ contains a bad set. This contradicts @p6-lem-no-bad.
]

== Proof of the inequality <p6-sec-proof-middle>

We prove @p6-thm-middle. Let $d >= 6$, let $P$ be an elementary $d$-polytope that is not a simplex, with a fixed decomposition and the tree $cal(T)$, and let
$ E = p_0 (P) + p_1 (P) + p_(d - 3)(P) + p_(d - 2)(P) . $
By @p6-lem-polygon-numbers (2) and @p6-thm-k-simplicial $E >= 1$. We write $u lt.double v$ if $u <= c v$ for a constant $c$ that depends only on $d$. We have to show $p_j (P) lt.double E$ for all $j$. Let $g_1 (F) = f_0 (F) - dim F - 1$. By Braden's theorem, for a non-empty proper face $F$ of an elementary polytope $P$
$ F "or" P \/ F "is a simplex" $ <p6-eq-braden>
([Bra06, Thm 1.2]; @p4-cor-faces). A pair $Theta subset Psi$ of faces with $dim Psi = dim Theta + 3$ for which $Psi \/ Theta$ is not a triangle contributes at least $1$ to $p_i (P)$ with $i = d - 3 - dim Theta = d - dim Psi$. So the number of these pairs with $dim Theta >= d - 4$ or $dim Psi <= 3$ is at most $E$.

*Step 1.* _For an elementary polytope $F$ of dimension $e$, $2 <= e <= d$, we have $g_1 (F) lt.double sum_i p_i (F)$._ For $e = 2$ both sides are $f_0 (F) - 3$, if we put $p_0 (F) = f_0 (F) - 3$, which is @p6-eq-polygon-numbers for $d = 2$. For $e >= 3$ we have $g_1 (F) = lambda_0 (F)$, and this is a linear function of the $p_i (F)$ by @p6-thm-polygon-numbers (3).

*Step 2.* _We have $sum_F g_1 (F) lt.double E$, where the sum is over the $2$-faces and $3$-faces $F$ of $P$._ By Step 1 the sum is $lt.double sum_F sum_i p_i (F)$, where $F$ runs over the faces of these dimensions that are not simplices. This is a sum over pairs $(Theta, Psi)$ for which $Psi \/ Theta$ is not a triangle, and $Psi subset F$. Here $dim Psi <= 3$, so the pair contributes to $E$. As $Psi$ is not a simplex, $P \/ Psi$ is one by @p6-eq-braden, and $Psi$ lies in at most $2^d$ faces $F$.

*Step 3.* _The number of the different bad sets is $lt.double E$._

(i) Let $sigma$ be bad because of (a) or (b), $F = cl(sigma)$ and $e = dim F$. By @p6-lem-smallest-face (2) $abs(sigma) - 1 <= e <= abs(sigma)$. The quotient $P \/ F$ has dimension $d - 1 - e >= 1$ and more than $d - abs(sigma) + 1 >= d - e$ facets. So it is not a simplex, and its dimension is at least $2$. By the statement in the proof of @p6-lem-polygon-numbers there are faces $Theta subset Psi$ with $F subset Theta$ for which $Psi \/ Theta$ is not a triangle. As $dim Theta >= e >= d - 4$, there are at most $E$ such pairs. The polytope $P \/ Theta$ is not a simplex, so $Theta$ is one by @p6-eq-braden, and it contains at most $2^d$ sets $sigma$.

(ii) Let $abs(sigma) = 3$ and let $conv sigma$ be not a face of $P$, and $F = cl(sigma)$. Then $F$ is not a simplex, and $2 <= dim F <= 3$ by @p6-lem-smallest-face (2). The seams that have vertices of $F$ strictly on both sides cut $F$ along simplices $conv rho$ with $abs(rho) = dim F$ (@p6-lem-lost (2)). A cut of this kind of a polytope $F'$ into $F'_1$ and $F'_2$ satisfies $f_0 (F') = f_0 (F'_1) + f_0 (F'_2) - dim F$, so
$ g_1 (F') = g_1 (F'_1) + g_1 (F'_2) + 1 . $ <p6-eq-cut-face>
Hence there are at most $g_1 (F)$ cuts and at most $g_1 (F) + 1$ parts. If $dim F = 2$, then $conv sigma$ is the part $F inter B$. If $dim F = 3$, then by the proof of @p6-lem-smallest-face (2) $sigma$ is lost at some seam $Sigma supset sigma$, and $F = hat(sigma)$ by @p6-lem-lost (2). So
$conv sigma$ is one of the cuts: the first seam used that contains $sigma$ cuts $F$ along $conv sigma$, since the cuts before it do not change $F$ near a relative interior point of $conv sigma$. So for a given $F$ there are at most $2 g_1 (F) + 1 <= 3 g_1 (F)$ sets $sigma$, and by Step 2 the number of all these $sigma$ is $lt.double E$.

*Step 4.* _The number of the blocks that are not simplices, the sum of their degrees in $cal(T)$, and the sum of all their polygon numbers are $lt.double E$._ Let $B$ be such a block. It has a $3$-face $G_B$ that is not a simplex: $K$ if $B = pyr^(d - 3)(K)$, and an octahedron if $B$ is an iterated pyramid over a hypersimplex. It lies in no seam, so it is a part of a $3$-face $F$ of $P$, and different blocks give different parts. By @p6-eq-cut-face $g_1 (F)$ is at least the sum of the $g_1$ of its parts. So by Step 2
$ sum_B g_1 (G_B) <= sum_(dim F = 3) g_1 (F) lt.double E . $
Now $g_1 (G_B) >= 1$. The degree of $B$ in $cal(T)$ is at most the number of its facets. This number is $d - 3 + f_2 (K)$ with $f_2 (K) <= 2 f_0 (K) - 4$, or it is bounded in terms of $d$. By @p6-thm-polygon-numbers (2) the sum of the polygon numbers of $pyr^(d - 3)(K)$ is $2^(d - 3)(f_0 (K) + f_2 (K) - 8) <= 2^(d - 3) dot 3 g_1 (K)$, and for the other blocks it is bounded. So all these numbers are $lt.double g_1 (G_B)$.

*Step 5.* _If $cal(T)$ has at least two nodes, then the number of its nodes is $lt.double E$._ We call a block _touched_ if it or one of its neighbours is not a simplex. By Step 4 the number of the touched blocks is $lt.double E$. Let $cal(T)'$ be the tree $cal(T)$ without its leaves, or one of the two nodes if $cal(T)$ has only two. We count the nodes of $cal(T)'$.
- _Untouched nodes with degree at most $2$ in $cal(T)'$ that have a leaf of $cal(T)$ as a neighbour._ @p6-lem-star gives a bad set in each of them that lies only in this block and in leaves. So different nodes give different sets, and by Step 3 the number of these nodes is $lt.double E$.
- _Nodes of degree at least $3$ in $cal(T)'$._ Every node of degree at most $1$ in $cal(T)'$ has a leaf of $cal(T)$ as a neighbour, so it is touched or of the first kind. So $cal(T)'$ has $lt.double E$ leaves. In a tree the sum of $deg - 2$ over the nodes of degree at least $3$ is smaller than the number of leaves. So the number of these nodes and the sum of their degrees in $cal(T)'$ are $lt.double E$.
- _The other untouched nodes._ They have degree $2$ in $cal(T)'$ and in $cal(T)$. If two of them are adjacent, each has only one other seam. So @p6-lem-seam gives a bad set that lies only in these two blocks, and by Step 3 the number of these pairs is $lt.double E$. The nodes of this kind form paths in $cal(T)'$. The number of the paths is at most $1$ plus the sum of the degrees in $cal(T)'$ of all other nodes. This sum is $lt.double E$, since for degree at most $2$ only the number of the nodes matters. The number of the nodes of this kind is the number of the paths plus the number of the adjacent pairs, so it is $lt.double E$.
All other nodes are touched. So $cal(T)'$ has $lt.double E$ nodes; here we used $E >= 1$. A leaf of $cal(T)$ is a neighbour of a node of $cal(T)'$. A simplex has at most $d + 1$ neighbours, and the sum of the degrees of the other blocks is $lt.double E$. So $cal(T)$ has $lt.double E$ nodes.

*Step 6.* _End of the proof._ Let $P$ be a single block. If $P = pyr^(d - 3)(K)$, then $p(P; t) = (alpha + beta t)(1 + t)^(d - 3)$, and $p_j <= 2^(d - 3)(alpha + beta) = 2^(d - 3)(p_0 + p_(d - 2)) <= 2^(d - 3) E$. If $P = pyr^r (hs(m))$ with $m = d + 1 - r$, then $p(P; t) = c thin t^(d - 3 - r)(1 + t)^r$ with $c > 0$, so $p_(d - 3) = c$ and $p_j <= 2^r c <= 2^r E$. If $P$ has at least two blocks, then by @p6-thm-polygon-numbers (1) $p_j (P)$ is the sum of the numbers $p_j$ of the blocks, which is $lt.double E$ by Step 4, and of one term for every seam. These terms are bounded, and by Step 5 the number of the seams is $lt.double E$. #h(1fr) $square$

== Lower bounds for the constant <p6-sec-strips>

We do not know the cone $C_d$ for any $d >= 6$, and also not whether it is polyhedral. The constant from the proof is far from best possible. The following examples give a lower bound. We first describe which subsets of a section are lost in a gluing.

#lemma[
  Let $P$ be a gluing of the $d$-polytopes $Q_1$, $Q_2$, $d >= 3$, with the section $Sigma$, and let the merged ridges be the $conv(Sigma without {a})$ for the elements $a$ of a set $A subset Sigma$. A non-empty set $D subset Sigma$ with at most $d - 2$ elements is in $Lambda(Sigma)$ if and only if $D subset A$ and $Q_1 \/ conv(Sigma without D)$ and $Q_2 \/ conv(Sigma without D)$ are simplices.
] <p6-lem-which-lost>

#proof[
  Let $D in Lambda(Sigma)$. By @p6-lem-lost (1) ${a} in Lambda(Sigma)$ for all $a in D$, so $D subset A$. The quotients are simplices by @p6-lem-lost (3). Conversely let $D$ satisfy the condition, and let $sigma = Sigma without D$. The quotients have dimension $abs(D)$. So $sigma$ lies in $abs(D) + 1$ facets of $Q_1$ and of $Q_2$, and one of them is $conv Sigma$. In $P$ the facet $conv Sigma$ disappears, and the other ones are merged in pairs along the $abs(D)$ ridges $conv(Sigma without {a})$, $a in D$. So $sigma$ lies in exactly $abs(D)$ facets of $P$. A face of dimension $d - 1 - abs(D)$ lies in at least $abs(D) + 1$ facets. So $conv sigma$ is not a face of $P$.
]

*Strips.* Fix a set $M subset {1, ..., d - 1}$ with at most $d - 2$ elements, take vertices $v_0, v_1, v_2, ...$ and simplices $B_i$ on $v_i, ..., v_(i + d)$, and glue $B_(i + 1)$ to the polytope obtained from $B_0, ..., B_i$ along $Sigma_i = {v_(i + 1), ..., v_(i + d)}$. We say that $v_(i + 1 + q)$ has the _position_ $q$ in $Sigma_i$, $0 <= q <= d - 1$. The merged ridges are those without the element at a position in $M$. The simplex $conv Sigma_i$ is a facet of the polytope obtained from $B_0, ..., B_i$: it is the facet of $B_i$ across the ridge of $conv Sigma_(i - 1)$ without the position $0$, and this ridge is not merged, since $0 in.not M$. The vertex condition holds, because at most $d - 2$ ridges are merged. We call the result a _strip_.

#proposition[
  Let $P_i$ be the strip made of $B_0, ..., B_i$. For every strip the change of the polygon numbers in the step from $P_i$ to $P_(i + 1)$, along $Sigma_i$, does not depend on $i$ for $i >= d - 2$. For $d = 6$ and $i >= 4$ the complex $Lambda(Sigma_i)$, formed in $P_(i + 1)$, the numbers $lambda_j = lambda_j (Sigma_i)$ and the changes are as follows.
  #align(center, table(columns: 5, align: left,
    table.header([$M$], [pairs in $Lambda(Sigma_i)$], [triples], [$(lambda_0, ..., lambda_4)$], [change of $(p_0, ..., p_4)$]),
    [${1, 2, 4, 5}$], [$12, 14, 24, 15, 45$], [$124$], [$(1, 4, 5, 1, 0)$], [$(0, 3, 21, 3, 0)$],
    [${1, 3, 4, 5}$], [$13, 14, 34, 35, 45$], [$134$], [$(1, 4, 5, 1, 0)$], [$(0, 3, 21, 3, 0)$],
    [${1, 2, 3, 5}$], [$12, 13, 23, 15, 25$], [$123, 125$], [$(1, 4, 5, 2, 0)$], [$(0, 6, 12, 6, 0)$],
    [${1, 3, 5}$], [$13$], [–], [$(1, 3, 1, 0, 0)$], [$(1, 22, 6, 0, 0)$],
    [${1, 2, 5}$], [$12, 15$], [–], [$(1, 3, 2, 0, 0)$], [$(2, 14, 12, 0, 0)$],
  ))
  Here the elements of $Sigma_i$ are denoted by their positions. In particular $(0, 1, 7, 1, 0) in C_6$, and the constant $c_6$ in @p6-thm-middle is at least $7\/2$.
] <p6-prop-strips>

#proof[
  Let $D$ be a set of positions with $1 <= abs(D) <= d - 2$, and let $sigma$ be the set of the elements of $Sigma_i$ whose positions are not in $D$. In the simplex $B_(i + 1)$ the quotient at $conv sigma$ is a simplex. So by @p6-lem-which-lost $D in Lambda(Sigma_i)$ if and only if $D subset M$ and the quotient at $conv sigma$ is a simplex in $P_i$. This quotient has dimension $abs(D)$. We apply @p6-lem-count to $P_i$ with $h = abs(D)$. So the second condition says $l = r (abs(D) - 1)$.

  For $1 <= s <= i$ the element at the position $q$ of $Sigma_(i - s)$ has the position $q - s$ in $Sigma_i$ if $q >= s$, and is not in $Sigma_i$ if $q < s$. So $sigma subset Sigma_(i - s)$ if and only if $D$ contains the last $s$ positions $d - s, ..., d - 1$. Hence $r$ is the number of the elements of $D$ in the longest such sequence, and $r <= d - 2$. If a set $rho$ with $d - 1$ elements lies in two seams, then these are consecutive, and $rho$ is the first one without its position $0$ and the second one without its position $d - 1$; hence, as $0 in.not M$, no ridge is merged twice. A set $rho$ as in @p6-lem-count is black if and only if it is merged in some step, by the proof of that lemma. So
  $ l = sum_(s = 1)^r abs({q in M : q < s "or" q - s in D}) . $ <p6-eq-strip-count>
  For $i >= d - 2$ all this does not depend on $i$. This proves the first statement.

  Now let $d = 6$, so the last position is $5$. If $5 in.not D$, then $r = l = 0$. So all $D subset M without {5}$ are in $Lambda(Sigma_i)$. If $5 in D$ and $4 in.not D$, then $r = 1$, and the condition is that $q + 1 in M$ for all $q in D without {5}$. Let $4, 5 in D$. For $D = {4, 5}$ we have $r = 2$, and in the first two rows of the table $l = 1 + 1 = 2$. The triples that contain $4$ and $5$ and whose pairs are in $Lambda(Sigma_i)$ are ${1, 4, 5}$ in the first row and ${3, 4, 5}$ in the second row. For the first one $r = 2$ and $l = 2 + 1 = 3 < 4$, for the second one $r = 3$ and $l = 2 + 2 + 1 = 5 < 6$. So they are not in $Lambda(Sigma_i)$. This gives the table; no set with four elements occurs, because not all pairs in $M$ do. The last column is @p6-thm-polygon-numbers (1).

  After $N$ steps the vector of the polygon numbers divided by $N$ is close to the change per step. So this vector is in the closed cone $C_6$.
]
