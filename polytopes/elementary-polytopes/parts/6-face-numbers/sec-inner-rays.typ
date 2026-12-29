#import "notation.typ": *

= The $(d - 2)$-simplicial and $2$-simple polytopes <p6-sec-inner-rays>

@p6-thm-k-simplicial leaves open which elementary $d$-polytopes are $(d - 2)$-simplicial and $2$-simple. For $d = 4$ there are infinitely many (@p6-sec-ray). For $d >= 5$ there are only two. By @p6-lem-polygon-numbers (3) these are the elementary polytopes for which at most $p_1$ is not zero; for $d = 5$ they are the ones on the ray of $hs(6)^*$ (@p6-thm-five).

#theorem[
  Let $d >= 5$. An elementary $d$-polytope that is $(d - 2)$-simplicial and $2$-simple is a simplex or of the type of $hs(d + 1)^*$. An elementary $d$-polytope that is $2$-simplicial and $(d - 2)$-simple is a simplex or of the type of $hs(d + 1)$.
] <p6-thm-inner-ray>

That $hs(d + 1)$ is $2$-simplicial and $(d - 2)$-simple follows from @p6-thm-polygon-numbers (2). In [PZ04, §3.3.1] this is attributed to Grünbaum, for all hypersimplices $Delta(d + 1, k)$. By the theorem those with $3 <= k <= d - 2$ are not elementary. There are also infinite families of polytopes that are not elementary: Novik and Zheng constructed infinitely many $(d - 2)$-simplicial and $2$-simple $d$-polytopes for every $d >= 4$ [NZ24, Thm 6.13]; before them, Paffenholz and Ziegler did this for every $d >= 3$ [PZ04, Thm 3.8]. With @p6-thm-k-simplicial we get a complete list.

#corollary[
  Let $d >= 5$ and $1 <= k <= d - 1$. Up to combinatorial type, the elementary $d$-polytopes that are $k$-simplicial and $(d - k)$-simple are the simplex and
  - for $k = d - 1$ the other stacked polytopes, and for $k = 1$ their polars;
  - for $k = d - 2$ the polytope $hs(d + 1)^*$, and for $k = 2$ the polytope $hs(d + 1)$;
  - no others for $3 <= k <= d - 3$ (for $d = 5$ this case is empty).
] <p6-cor-all-k>

#proof[
  Every polytope is $1$-simplicial and $1$-simple. A $(d - 1)$-simplicial polytope is simplicial, and the simplicial elementary polytopes are the stacked ones @p4-thm-stacked. So the first case follows by polarity. For the others use @p6-thm-inner-ray and @p6-thm-k-simplicial. The polytope $hs(d + 1)^*$ is $(d - 2)$-simplicial and $2$-simple, by @p6-thm-polygon-numbers (2) and @p6-lem-polygon-numbers.
]

For the proof of @p6-thm-inner-ray let $P$ be an elementary $d$-polytope, $d >= 5$, that is $(d - 2)$-simplicial and $2$-simple and not a simplex. We fix a decomposition. All blocks are simplices, by the proof of @p6-thm-k-simplicial, which uses only that $P$ is $3$-simplicial for this. The tree $cal(T)$ of the blocks has at least two nodes. As in @p6-sec-good-bad we use colours, but now for all sets $rho$ with $d - 1$ elements that are contained in a block: we call $rho$ _white_ if $conv rho$ is a face of $P$, and _black_ if it is not.

#lemma[
  + If $rho subset B$ for a block $B$ and $rho$ lies in no seam of $B$, then $rho$ is white.
  + Every set $sigma$ with $d - 2$ elements that is contained in a block is contained in exactly three white sets.
] <p6-lem-three-white>

#proof[
  (1) By @p6-lem-smallest-face (1) $rho$ lies in no seam at all. So by @p4-prop-cut (1) $conv rho$ is the part in $B$ of a $(d - 2)$-face $F$ of $P$. As $P$ is $(d - 2)$-simplicial, $F$ is a simplex with $d - 1$ vertices. These include the elements of $rho$, so $F = conv rho$.

  (2) By @p6-lem-smallest-face (2), for $k = d - 2$, $conv sigma$ is a face of $P$ and $P \/ conv sigma$ is a triangle. So exactly three $(d - 2)$-faces of $P$ contain $sigma$. Each of them is a simplex with $d - 1$ vertices. By @p6-lem-lost (2) a $(d - 2)$-face that has vertices strictly on both sides of a seam has $d - 2$ vertices in the seam and at least two others. So none of the three faces is cut by a seam, and each lies in a block. Hence their vertex sets are white sets, and every white set that contains $sigma$ is one of them.
]

*States.* Let $B$ be a block and $Sigma = B without {v}$ a seam of $B$. We say that a white set $rho$ is _behind_ $Sigma$, seen from the other side, if $rho subset.not Sigma$ and $rho$ lies in a block on the side of $Sigma$ that contains $B$. For two different elements $i$, $j$ of $Sigma$ let $w(i j) = w_(B, Sigma) (i j)$ be the number of the white sets behind $Sigma$ that contain $Sigma without {i, j}$. We call the function $w$ on the pairs in $Sigma$ the _state_ of $B$ at $Sigma$. For $a in Sigma$ and numbers $p <= q$ we write $[p, q]_a$ for the function whose value is $q$ on the pairs that contain $a$ and $p$ on the others, and $[p]$ for the function with the constant value $p$.

#lemma[
  Every state is $[1]$, $[2]$, $[1, 2]_a$, $[2, 3]_a$ or $[1, 3]_a$ for some $a$. If it is $[1]$, then $B$ is a leaf. If it is $[2]$, then all facets of $B$ are seams, all neighbours of $B$ on the other seams than $Sigma$ are leaves, and all sets $B without {i, j}$ with $i, j in Sigma$ are black.
] <p6-lem-states>

#proof[
  We use induction on the number of the blocks on the side of $B$. For $i, j in B$ let $z_(i j) = 1$ if $B without {i, j}$ is white and $z_(i j) = 0$ if it is black. Let $M$ be the set of the $i in Sigma$ for which $B without {i}$ is a seam, and $K = Sigma without M$. For $i in M$ let $s_i$ be the state of the neighbour of $B$ at the seam $B without {i}$, a function on the pairs in $B without {i}$. By induction it is one of the functions in the lemma. For $i in K$ let $s_i = 0$.

  The facets of the simplex $B$ that contain $B without {i, j, k}$ are $B without {i}$, $B without {j}$ and $B without {k}$. So @p6-lem-three-white (2) says
  $ z_(i j) + z_(i k) + z_(j k) + s_i (j k) + s_j (i k) + s_k (i j) = 3 quad quad "for all different" i, j, k in Sigma . $ <p6-eq-block>
  In the same way
  $ w(i j) = z_(i j) + s_i (j v) + s_j (i v) , quad quad w(i j) <= 3 , quad quad "for all different" i, j in Sigma . $ <p6-eq-output>
  If $i, j in K$, then $B without {i, j}$ lies in no seam of $B$, so $z_(i j) = 1$ by @p6-lem-three-white (1). All values of $s_i$ with $i in M$ are at least $1$. We shall use the following observation: _if a function $[p, q]_a$ with $p <= q$ has the same value $c$ on all pairs in a set $X$ with at least three elements, then $p = c$, and $q = c$ if $a in X$._ We distinguish four cases. Recall that $abs(Sigma) = d >= 5$.

  _$M = emptyset$._ Then $w(i j) = z_(i j) = 1$. So $w = [1]$, and $B$ is a leaf.

  _$abs(M) = 1$ or $abs(M) = 2$._ Let $i in M$. Then $abs(K) >= d - 2 >= 3$. For different $l, l' in K$ we have $z_(l l') = 1$ and $s_l = s_(l') = 0$, so by @p6-eq-block
  $ z_(i l) + z_(i l') + s_i (l l') = 2 . $
  As $s_i (l l') >= 1$, at most one $l in K$ satisfies $z_(i l) = 1$. If there is one, then $s_i$ is $1$ on the pairs in $K$ that contain $l$, and $2$ on the other pairs in $K$, of which there is at least one. No function $[p, q]_a$ with $p <= q$ has this property: if $a = l$, then $q = 1 < 2 = p$; if $a in K without {l}$, then the pair ${a, l}$ gives $q = 1$, so all values are $1$; and if $a in.not K$, then all pairs in $K$ have the same value. So $z_(i l) = 0$ for all $l in K$, and $s_i$ is $2$ on all pairs in $K$. By the observation $s_i$ is $[2]$ or $[2, 3]_a$ with $a in.not K$.

  If $M = {i, j}$, then $s_j >= 2$ holds as well, for the same reason. For $l in K$ this gives $s_i (j l) + s_j (i l) >= 4$, against @p6-eq-block. So $M = {i}$, and then $B without {i} = K union {v}$ and $a = v$. By @p6-eq-output $w(l l') = 1$ and $w(i l) = s_i (l v)$ for $l, l' in K$. This number is $2$ for all $l$ or $3$ for all $l$. So $w = [1, 2]_i$ or $w = [1, 3]_i$.

  _$abs(M) >= 3$ and $K != emptyset$._ For different $i, j, k in M$ all three states in @p6-eq-block have values at least $1$. So the values are $1$, and $z_(i j) = z_(i k) = z_(j k) = 0$. Let $l in K$. We claim that $s_i (j l)$ is the same for all $j in M without {i}$. Let $s_i = [p, q]_a$; for $p = q$ this is clear. Let $p < q$. If $a in M$, then for another element $k$ of $M without {i}$ we have $q = s_i (a k) = 1$, against $p >= 1$. So $a in.not M$, and $s_i (j l)$ is $q$ if $a = l$, and $p$ otherwise. This proves the claim. Let $y_i = z_(i l) + s_i (j l)$. Then @p6-eq-block for $i, j, l$ says $y_i + y_j = 3$ for all different $i, j in M$. As $abs(M) >= 3$, this gives
  $2 y_i = 3$, a contradiction.

  _$M = Sigma$._ As in the last case $z_(i j) = 0$ for all $i, j in Sigma$, and $s_i$ is $1$ on all pairs in $Sigma without {i}$, a set with at least four elements. By the observation $s_i$ is $[1]$ or $[1, q]_v$. So there is a number $q_i in {1, 2, 3}$ with $s_i (j v) = q_i$ for all $j$, and $w(i j) = q_i + q_j <= 3$. If all $q_i$ are $1$, then $w = [2]$ and $s_i = [1]$ for all $i$, so by induction all these neighbours are leaves. Otherwise $q_i = 2$ for one $i$ and $q_j = 1$ for all others, and $w = [2, 3]_i$.
]

#proof(title: [Proof of @p6-thm-inner-ray])[
  The second statement is the first one for the polar. Let $P$ be as above. Let $L$ be a leaf of $cal(T)$, $Sigma$ its seam and $B$ the neighbour of $L$, with the state $w$ at $Sigma$. For $i, j in Sigma$ consider the set $Sigma without {i, j}$. It lies in the set $L without {i, j}$, which is white by @p6-lem-three-white (1), in $w(i j)$ white sets behind $Sigma$, and in the two sets $Sigma without {i}$ and $Sigma without {j}$. Let $y_i = 1$ if $Sigma without {i}$ is white and $y_i = 0$ otherwise. So by @p6-lem-three-white (2)
  $ w(i j) + y_i + y_j = 2 quad quad "for all different" i, j in Sigma . $
  In particular $w <= 2$, so $w$ is $[1]$, $[2]$ or $[1, 2]_a$. In the first and in the third case $y_i + y_j = 1$ for all different $i$, $j$ in a set with at least $d - 1 >= 4$ elements, which is impossible. So $w = [2]$, and all $y_i$ are zero. By @p6-lem-states all $d + 1$ facets of $B$ are seams of leaves, and all sets $B without {i, j}$ are black.

  This determines the type of $P$. Let $w_i$ be the vertex of the leaf at $B without {i}$ that is not in $B$. The facets of the leaves other than the seams are the sets $(B without {i, j}) union {w_i}$, $i != j$. Such a facet contains only one ridge that lies in $B$, so it is merged only once. The ridge $conv(B without {i, j})$ of the seam $B without {i}$ is not a face of $P$, so exactly one facet of $P$ contains it @p4-prop-cut (3), and this facet is the union of the two sets for $(i, j)$ and $(j, i)$. So the facets of $P$ are the $binom(d + 1, 2)$ sets $(B without {i, j}) union {w_i, w_j}$. Hence there is at most one type other than the simplex. As $hs(d + 1)^*$ is $(d - 2)$-simplicial and $2$-simple, it is this type.
]

#remark[
  For $d = 4$ the proof fails at two places: the blocks need not be simplices, and in @p6-lem-states the case $abs(M) = 2$ is not excluded, because then $K$ has only two elements. In fact let $M = {i, j}$ and $K = {l, l'}$, and let the two neighbours be leaves. Then the function with the value $2$ on the pairs $i l$, $i j$, $j l'$ and $1$ on the other three pairs satisfies all equations, with $z_(i l) = z_(j l') = z_(l l') = 1$ and the other three $z$ equal to $0$.
]
