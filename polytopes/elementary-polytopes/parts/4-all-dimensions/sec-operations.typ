#import "notation.typ": *

= Operations and special classes <p4-sec-operations>

== Products and free sums <p4-sec-products>

The formulas for $g_2$ in this and the next subsection are obtained by counting. We state them because they show which products and wedges are elementary. As in @p4-sec-prelim, $g_2 = 0$ in dimension at most $2$.

#proposition[
  Let $P$ and $Q$ be polytopes of dimensions $p, q >= 1$ with $p + q >= 3$. Put
  $ a = f_0 (P) - p - 1 , quad x = f_1 (P) - binom(p + 1, 2) , quad b = f_0 (Q) - q - 1 , quad y = f_1 (Q) - binom(q + 1, 2) . $
  Then
  $ g_2 (P times Q) = f_0 (Q) g_2 (P) + f_0 (P) g_2 (Q) + binom(p, 2) binom(q, 2) + binom(q + 1, 2) (x - a) + binom(p + 1, 2) (y - b) + x y , $
  and all terms on the right are non-negative.
] <p4-prop-products>

#proof[
  By @p4-eq-g2, and directly for dimensions $1$ and $2$, $bars(P) = g_2 (P) + p f_0 (P) - binom(p + 1, 2)$ for every $p >= 1$, where for $p = 2$ the polygon $P$ counts as a $2$-face. The $2$-faces of $P times Q$ are the products of a $2$-face of one factor and a vertex of the other, and the products of two edges, which are quadrilaterals. So
  $ bars(P times Q) = f_0 (Q) bars(P) + f_0 (P) bars(Q) + f_1 (P) f_1 (Q) . $
  Let $alpha = binom(p + 1, 2)$ and $beta = binom(q + 1, 2)$, so $binom(p + q + 1, 2) = alpha + beta + p q$. Inserting this in @p4-eq-g2 gives
  $ & g_2 (P times Q) - f_0 (Q) g_2 (P) - f_0 (P) g_2 (Q) \
    & quad = - alpha (q + 1 + b) - beta (p + 1 + a) + (alpha + x)(beta + y) + alpha + beta + p q \
    & quad = (alpha - p)(beta - q) + beta (x - a) + alpha (y - b) + x y , $
  and $alpha - p = binom(p, 2)$. Since every vertex lies in at least $p$ edges, $f_1 (P) >= p f_0(P) \/ 2 >= p (p + 1) \/ 2$, so $x >= 0$. For $p = 1$ we have $x = a = 0$. For $p >= 2$,
  $ f_1 (P) - f_0 (P) >= (p/2 - 1) f_0 (P) >= (p/2 - 1)(p + 1) = alpha - p - 1 , $ <p4-eq-edges-minus-vertices>
  so $x >= a$. The same holds for $y$ and $b$.
]

#corollary[
  Let $d >= 4$. A product of two polytopes of dimension at least $1$ that has dimension $d$ is elementary if and only if it is the prism over a $(d-1)$-simplex. A free sum of two such polytopes is elementary if and only if it is the bipyramid over a $(d-1)$-simplex.
] <p4-cor-products>

#proof[
  In @p4-prop-products let $g_2 (P times Q) = 0$ and $p + q >= 4$. The term $binom(p, 2) binom(q, 2)$ vanishes, so we may assume that $q = 1$ and $p >= 3$. Then $binom(q + 1, 2) = 1$, so $x = a$, and equality holds in @p4-eq-edges-minus-vertices. For $p >= 3$ this implies $f_0 (P) = p + 1$. So $P$ is a simplex. The prism over a simplex is elementary (@p4-ex-prism). The free sum $P plus.o Q$ of two polytopes with the origin in the interior is the polar of $P^* times Q^*$; use @p4-thm-polar.
]

In particular, prisms and bipyramids over a $(d-1)$-polytope $F$, $d >= 4$, are elementary only if $F$ is a simplex. For two polygons with $k$ and $l$ vertices the formula is $g_2 = (k - 3)(l - 3) + 1$. For joins see @p4-rem-joins.

== Wedges <p4-sec-wedges>

Let $P subset bb(R)^n$ be an $n$-polytope, $F$ a facet of $P$ and $ell$ an affine function with $ell >= 0$ on $P$ and $F = P inter {ell = 0}$. The _wedge_ of $P$ over $F$ is the $(n+1)$-polytope
$ W = {(vb(x), t) in bb(R)^n times bb(R) : vb(x) in P, thin 0 <= t <= ell(vb(x))} . $
The construction goes back to Klee and Walkup [KW67].

#theorem[
  Let $W$ be the wedge of an $n$-polytope $P$ over a facet $F$, $n >= 3$. Let $O$ be the set of the vertices of $P$ that are not in $F$, and $e(O)$ the number of edges of $P$ with both ends in $O$. Then
  $ g_2 (W) = 2 g_2 (P) - g_2 (F) + (e(O) - abs(O) + 1) . $
  So $W$ is elementary if and only if $P$ is elementary and $O$ induces a tree in the graph of $P$.
] <p4-thm-wedges>

#proof[
  _The faces of $W$._ Let $(vb(x), t) in W$ and let $Theta$ be the smallest face of $P$ that contains $vb(x)$. If $Theta subset F$, then $t = 0$, and the smallest face of $W$ that contains the point is $Theta times {0}$. If $Theta subset.not F$, then the smallest face of $W$ that contains the point is $Theta times {0}$ for $t = 0$, the graph of $ell$ over $Theta$ for $t = ell(vb(x))$, and ${(vb(x)', t') : vb(x)' in Theta, 0 <= t' <= ell(vb(x)')}$, in between; we call the last set the wedge of $Theta$ over $Theta inter F$, also if $Theta inter F$ is empty or not a facet of $Theta$. Indeed the facet inequalities of $W$ that are equalities at the point are those of $P$, and $t >= 0$ or $t <= ell$. So each face of $P$ in $F$ gives one face of $W$, and each non-empty face $Theta subset.not F$ gives two copies of $Theta$ and one face of dimension $dim Theta + 1$. (For $Theta = P$ these are two facets and $W$.) If $Theta$ is
  an edge that is not in $F$, then the last face is a triangle if $Theta$ meets $F$, and a quadrilateral if $Theta$ is disjoint from $F$.

  _The count._ Let $r = f_0 (F)$. So $abs(O) = f_0 (P) - r$ and $f_0 (W) = 2 f_0 (P) - r$. The edges of $W$ are two copies of each edge of $P$ not in $F$, one copy of those in $F$, and $abs(O)$ edges over the vertices in $O$. The $2$-faces of $W$ that are not triangles are two copies of those of $P$ not in $F$, those in $F$ once, and $e(O)$ quadrilaterals. So
  $ bars(W) = 2 bars(P) - bars(F) + abs(O) + e(O) , $
  where for $n = 3$ the polygon $F$ is counted as a $2$-face in $bars(F)$. We insert $bars(P) = g_2 (P) + n f_0 (P) - binom(n + 1, 2)$ and $bars(F) = g_2 (F) + (n - 1) r - binom(n, 2)$ in
  $ g_2 (W) = bars(W) - (n + 1)(2 f_0 (P) - r) + binom(n + 2, 2) . $
  The terms with $f_0 (P)$ and $r$ are $2 n f_0(P) - (n - 1) r - (n + 1)(2 f_0(P) - r) = -2 (f_0 (P) - r) = -2 abs(O)$, and the constant terms are $-n (n + 1) + binom(n, 2) + binom(n + 2, 2) = 1$. This gives the formula.

  _The last statement._ The set $O$ induces a connected graph, because $O$ is the set of the vertices where $ell$ is positive (see the proof of @p4-prop-cut (2)). So $e(O) >= abs(O) - 1$, with equality if and only if the graph is a tree. By @p4-thm-mono $g_2 (P) >= g_2 (F)$. So
  $ g_2 (W) = g_2 (P) + (g_2 (P) - g_2 (F)) + (e(O) - abs(O) + 1) $
  is a sum of three non-negative terms. If $g_2 (P) = 0$, then the second term is zero too.
]

== Simplex ridges <p4-sec-simplex-ridges>

#proposition[
  Every elementary $d$-polytope, $d >= 4$, has an edge that lies in exactly $d - 1$ facets, and a ridge that is a simplex. In particular it has a triangular $2$-face.
] <p4-prop-simplex-ridge>

So no elementary polytope of dimension at least $4$ is cubical.

#proof[
  An edge that lies in exactly $d - 1$ facets corresponds in the polar to a ridge with $d - 1$ vertices, that is, to a ridge that is a simplex. So by @p4-thm-polar it is enough to prove the first statement. Let $DD$ be a decomposition of $P$. If $DD != emptyset$, let $Q$ be a leaf of the tree of pieces and $S$ the only element of $DD$ in its boundary. Then $Q$ is one of the two pieces of $P$ at $S$. An edge of $Q$ that is not contained in $S$ has a vertex on the side of $Q$, so by @p4-prop-cut (1) it is an edge of $P$, and it lies in as many facets of $P$ as of $Q$. If $DD = emptyset$, let $Q = P$. In both cases $Q in BB_d$. We look for an edge of $Q$ that lies in $d - 1$ facets of
  $Q$ and is not contained in $S$, where $S$ is a given simplex facet of $Q$.

  If $Q$ is a simplex, take an edge that contains the vertex not in $S$. Let $Q = E * K$ with a $3$-polytope $K$. Then $S = E * T$ with a triangle $T$ of $K$. Since every vertex of $K$ has at least four neighbours, $f_0 (K) >= 6$; so there are at least three vertices of $K$ outside $T$, and they induce a connected graph (see the proof of @p4-prop-cut (2)). So $K$ has an edge disjoint from $T$. It lies in $abs(E) + 2 = d - 1$ facets of $Q$. Finally let $Q = E * hyp(m)$, $m >= 5$, and $S = E * T_i$. Choose nodes $j$, $k$, $l$ such that $i, j, k, l$ are different. The edge between $j k$ and $j l$ lies in the facets $T_j$ and $O_r$, $r != j, k, l$, of $hyp(m)$, so in
  $abs(E) + m - 2 = d - 1$ facets of $Q$.
]

== $k$-simplicial polytopes <p4-sec-k-simplicial>

A polytope is _$k$-simplicial_ if all its $k$-faces are simplices, and a $d$-polytope is _$i$-simple_ if every $(d - 1 - i)$-face lies in exactly $i + 1$ facets, that is, if its polar is $i$-simplicial. For $i = d - 2$ this is the definition in @p4-sec-special-classes. An $i$-simple polytope is $i'$-simple for all $i' <= i$. The $2$-simplicial elementary polytopes are described in @p4-cor-two-simplicial. For $k >= 3$ only one building block is left.

#proposition[
  Let $3 <= k <= d - 1$. The $k$-simplicial elementary $d$-polytopes are exactly the polytopes that can be obtained from simplices by repeated gluing with the vertex condition such that in every step each set of at most $k$ of the $d$ identified vertices is a face of the new polytope. The $k$-simple elementary $d$-polytopes are the polars of these.
] <p4-prop-k-simplicial>

#proof[
  Let $S$ be a section of a $d$-polytope $P$ with the pieces $Q_1$, $Q_2$. We show that _$P$ is $k$-simplicial if and only if $Q_1$ and $Q_2$ are and every subset of $S$ with at most $k$ elements is a face of $P$._ A face $Theta$ of dimension $j <= k$ with vertices on both sides of $S$ meets $aff S$ in a simplex with $j$ vertices, by @p4-lem-section (2). If $Theta$ were a simplex, it would have only one vertex outside $S$, a contradiction. So if $P$ is $k$-simplicial, no face of dimension at most $k$ has vertices on both sides. If $sigma subset S$ has at most $k$ elements and is not a face, then $cl(sigma)$ has dimension $abs(sigma)$ and vertices on both sides (@p4-lem-section (3)).
  So all these $sigma$ are faces, and by @p4-prop-cut (1) every $k$-face of a piece is a face of $P$ or of $conv S$, so a simplex. Conversely, if all these $sigma$ are faces, then by @p4-lem-section (2) no face of dimension at most $k$ has vertices on both sides, because the relative interior of $Theta inter aff S = conv(Theta inter S)$ would lie in that of $Theta$. So every $k$-face of $P$ is a face of a piece.

  The polytopes $E * K$ in $BB_d$ have the $3$-face $K$, and $E * hyp(m)$, $m >= 5$, has an octahedron as a $3$-face. So the simplex is the only $3$-simplicial element of $BB_d$. Use induction on the number of vertices, @p4-thm-classification and @p4-thm-gluing. The last statement follows from @p4-thm-polar.
]

For $k = d - 1$ these are the stacked polytopes. For $k <= d - 2$ there are others. For example, the facets of $hyp(d + 1)^*$ are bipyramids over simplices, and their proper faces are simplices; so $hyp(d + 1)^*$ is $(d - 2)$-simplicial. It is glued from $d + 2$ simplices, see the last part of the proof of @p4-thm-exceptional.

== $2$-simple and $2$-simplicial polytopes <p4-sec-two-two>

A $d$-polytope is $2$-simple if every $(d - 3)$-face lies in exactly three facets. Polytopes that are both $2$-simple and $2$-simplicial are rare, and the simplex, $hyp(d + 1)$ and $hyp(d + 1)^*$ are examples, by @p4-cor-two-simple. The pyramid over a $2$-simple and $2$-simplicial $n$-polytope $Q$ has the same two properties: an $(n - 2)$-face of $e * Q$ is a ridge of $Q$, which lies in two facets $e * Q'$ and in $Q$, or $e * G$ with an $(n - 3)$-face $G$ of $Q$. So the question is which of these polytopes are not pyramids.

*Known results.* The numbers of statements in [PW06], [NZ24] and [PZ04] are those of the arXiv versions. Paffenholz and Werner proved that elementary $2$-simple and $2$-simplicial $4$-polytopes with $k$ vertices exist for $k = 5, 9, 10, 11$ and all $k >= 13$ [PW06, Thm 4.3]; two of their examples, with $9$ and $10$ vertices, are self-dual [PW06, Remark 4.1]. They also write that a more symmetric version of their construction applies in dimensions $d >= 5$ and gives elementary $2$-simple and $2$-simplicial $d$-polytopes with arbitrarily many vertices [PW06, Remark 3.10]; a proof is not given there. They do not say whether these are pyramids; iterated pyramids over their $4$-polytopes are already examples.

Novik and Zheng [NZ24, Def. 4.1] define the _merge_ of a polytope $P_1$ with a simplex facet and a polytope $P_2$ with a simple vertex $v$. Let $P_2$ be not a simplex. In our language the merge is the gluing of $P_1$ and of the piece of $P_2$ at the section $N(v)$ that does not contain $v$, with the set $M = M(N(v))$ of $P_2$. So $M$ consists of all ridges if and only if no facet of $P_2$ that contains $v$ is a simplex. This is the case in all merges below. They prove that the merge of $2$-simple polytopes is $2$-simple and that of $2$-simplicial polytopes is $2$-simplicial [NZ24, Thm 4.6], and they obtain infinitely many $(d - 2)$-simplicial $2$-simple $d$-polytopes for every $d >= 4$ [NZ24, Thm 6.13] and infinitely many self-dual $i$-simplicial $i$-simple $2 i$-polytopes for $i = 2, 3, 4$ [NZ24, Thm 5.4]. By their introduction, another infinite family of self-dual $2$-simplicial $2$-simple $4$-polytopes is due to Paffenholz [Paf06]. Since $g_2$ is additive, a merge of elementary polytopes is elementary. So for $d = 4$ the existence statements below are known. Below we use this operation with $hyp(d + 1)$ and its polar; our proofs do not depend on [NZ24].

The first infinite families of $(d - 2)$-simplicial $2$-simple $d$-polytopes for all $d$ are due to Paffenholz and Ziegler [PZ04, Thm 3.8]. For $d >= 5$ the polytopes in these families of [NZ24] and [PZ04] are not elementary. Those of [NZ24] are merges in which at least one of the polytopes has a cross-polytope of dimension at least $4$ as a face. Those of [PZ04] are the polytopes $E_(d - 3)(P)$ of certain simplicial $d$-polytopes $P$; they have $f_0 (P) + f_(d - 1)(P)$ vertices and, for $d >= 5$, $f_1 (P) + d f_(d - 1)(P) + f_(d - 2)(P)$ edges, so $g_2 (E_(d - 3)(P)) = g_2 (P) + d/2 f_(d - 1)(P) > 0$.

A pyramid over a self-dual polytope is self-dual. So iterated pyramids over self-dual elementary $4$-polytopes are examples for all $d >= 5$, and the point of the theorems below is that the polytopes are not pyramids. We did not find in the literature infinitely many elementary $2$-simple and $2$-simplicial $d$-polytopes, $d >= 5$, that are proved not to be pyramids, nor a self-dual one other than the simplex and such pyramids.

Let $d >= 4$, and use the nodes $0, 1, ..., d$ for $hyp(d + 1)$. As in the proof of @p4-thm-exceptional let $z_i$ and $v_i$, $0 <= i <= d$, be the vertices of $hyp(d + 1)^*$. Its facets are
$ G_(i l) = {v_i, v_l} union {z_k : k != i, l} . $
The vertex $v_0$ lies in the $d$ facets $G_(0 l)$, so it is simple, and $S = N(v_0) = {z_1, ..., z_d}$. Let $Y$ be the piece of $hyp(d + 1)^*$ at $S$ that does not contain $v_0$. Let $We_d$ be the gluing of $hyp(d + 1)$ and $Y$ along the simplex facets $T_0 = {0 1, ..., 0 d}$ and $S$, where $0 j$ is identified with $z_j$, and $M$ consists of all $d$ ridges (each $G_(0 l)$ has $d + 1$ vertices, so it is cut). So $We_d$ is the merge of $hyp(d + 1)$ and $hyp(d + 1)^*$. For $d = 4$ its self-duality is a case of [NZ24, Prop. 5.3].

#theorem[
  For every $d >= 4$, $We_d$ is an elementary $d$-polytope that is $2$-simple, $2$-simplicial, self-dual and not a pyramid. It has $(d + 1)(d + 2) \/ 2$ vertices and as many facets.
] <p4-thm-self-dual>

#proof[
  _Existence._ The vertex $0 j$ of $hyp(d + 1)$ lies in the $d + 1$ facets $T_0$, $T_j$ and $O_k$, $k != 0, j$. So it is not simple, and the vertex condition holds. So $We_d$ exists, and it is elementary by @p4-thm-gluing (3), @p4-thm-polar and @p4-prop-additive.

  _$We_d$ is $2$-simplicial._ This holds for $hyp(d + 1)$. It holds for $hyp(d + 1)^*$, since $hyp(d + 1)$ is $(d - 2)$-simple by @p4-cor-two-simple, and for its piece $Y$ by @p4-prop-cut (1), because no triangle is cut. In $Y$ a pair $z_j$, $z_k$ lies in the facet $S$ and in the parts of the $G_(i l)$ with $i, l != j, k$. These are $1 + binom(d - 1, 2) >= d$ facets. So the edge condition of @p4-def-edge-condition holds, and by the proof of @p4-cor-two-simplicial $We_d$ is $2$-simplicial.

  _Facets._ The facet of $hyp(d + 1)$ across $T_0 without {0 j}$ from $T_0$ is $O_j$. The facet of $Y$ across $S without {z_j}$ from $S$ is $G_(0 j) without {v_0} = {v_j} union {z_k : k != 0, j}$. We write $0 k$ for the vertex $z_k$, $k >= 1$. So with indices $a, i, j, l in {1, ..., d}$ the facets of $We_d$ are
  $ O_0 , quad quad T_a , quad quad hat(O)_j = O_j union {v_j} , quad quad G_(i l) = {v_i, v_l, z_0} union {0 k : k != i, l} , $
  and the vertices are $z_0$, $v_a$, $0 j$ and $i l$. In both lists the numbers are $1$, $d$, $d$ and $binom(d, 2)$, and the sum is $(d + 1)(d + 2) \/ 2$.

  _$We_d$ is self-dual._ The vertices lie in the following facets:
  - $z_0$ in all $G_(i l)$;
  - $v_a$ in $hat(O)_a$ and in the $G_(i l)$ with $a in {i, l}$;
  - $0 j$ in $T_j$, in the $hat(O)_k$ with $k != j$, and in the $G_(i l)$ with $j in.not {i, l}$;
  - $i l$ in $O_0$, in $T_i$ and $T_l$, and in the $hat(O)_j$ with $j in.not {i, l}$.
  Consider the bijection between vertices and facets
  $ z_0 <-> O_0 , quad v_a <-> T_a , quad 0 j <-> hat(O)_j , quad i l <-> G_(i l) . $
  By the list a vertex $s$ lies in the facet that corresponds to a vertex $s'$ if and only if $s'$ lies in the facet that corresponds to $s$. The pairs ${s, s'}$ for which this holds are ${z_0, i l}$, ${v_a, 0 a}$, ${v_a, i l}$ with $a in {i, l}$, ${0 j, 0 k}$ with $j != k$, and ${0 j, i l}$ with $j in.not {i, l}$. So $We_d$ is self-dual, and it is also $2$-simple. By the list every vertex is missed by at least two facets. So $We_d$ is not a pyramid (@p4-sec-faces).
]

The polytope $We_4$ has $15$ vertices and $We_5$ has $21$.

#theorem(name: [for $d = 4$ [PW06]])[
  For every $d >= 4$ there are infinitely many elementary $d$-polytopes that are $2$-simple, $2$-simplicial and not pyramids.
] <p4-thm-two-two-infinite>

#proof[
  Let $X = We_d$, with the notation of the last proof. The vertex $v_1$ lies in the $d$ facets $hat(O)_1$ and $G_(1 l)$, $l >= 2$. So it is simple, and by the list of incidences $S_1 = N(v_1) = {z_0} union {0 k : k >= 2}$, since each of these vertices lies in $d - 1$ of the $d$ facets. Let $X'$ be the piece of $X$ at $S_1$ that does not contain $v_1$. The facets that contain $v_1$ have more than $d$ vertices, so all of them are cut and $M(S_1)$ consists of all ridges.

  The next step is the merge of $Q$ and $X$; that it preserves the two properties "$2$-simplicial" and "$2$-simple" is [NZ24, Thm 4.6], and we give a proof in our notation.

  _Claim. Let $Q$ be an elementary, $2$-simple and $2$-simplicial $d$-polytope that is not a pyramid, with a simplex facet $T$. Glue $Q$ and $X'$ along $T$ and $S_1$ with an arbitrary bijection, and let $M$ consist of all ridges. The result $Q'$ exists and has the same properties as $Q$, again with a simplex facet, and it has more vertices than $Q$._ Starting with $Q = hyp(d + 1)$ we get infinitely many polytopes.

  _Existence and $2$-simplicial._ The polytope $X'$ is $2$-simplicial, as $Y$ was. The elements of $S_1$ are pairwise related in $X$, and $X$ is $2$-simplicial, so any two of them are joined by an edge of $X$. It lies in at least $d - 1$ facets of $X$. All facets of $X$ have a part of dimension $d - 1$ in $X'$. So with $conv S_1$ the edge lies in at least $d$ facets of $X'$. So the edge condition holds. By the proof of @p4-cor-two-simplicial it implies the vertex condition, and $Q'$ is elementary and $2$-simplicial.

  _$2$-simple._ Let $Theta$ be a $(d - 3)$-face of $Q'$, and let $Sigma$ be the section of the identified vertices. Suppose that $Theta$ has a vertex strictly on the side of $Q$. Then $Theta inter Q$ is a $(d-3)$-face of $Q$ that is not contained in $T$. The intersection $Theta inter Q$ contains a relative interior point of $Theta$. So a facet $G$ of $Q'$ contains $Theta$ if and only if $G inter Q$ contains $Theta inter Q$. By @p4-prop-cut (1) $G |-> G inter Q$ is a bijection from the facets of $Q'$ with a vertex strictly on this side to the facets of $Q$ other than $T$. So $Theta$ lies in exactly three facets. If $Theta$ has a vertex strictly on the side of $X'$, then the same argument, applied to $Q'$ and $X'$ and then to
  $X$ and $X'$, shows that $Theta$ lies in as many facets of $Q'$ as a $(d-3)$-face of $X$, that is, in three.

  Let $Theta = conv sigma$ with $sigma subset Sigma$, so $sigma = Sigma without {p, q}$. In $Q$ the face $sigma$ of $T$ lies in $T$ and in two more facets, and these are the facets across $T without {p}$ and $T without {q}$ from $T$. In $X$ the set $sigma = S_1 without {p, q}$ lies in exactly three facets: for ${p, q} = {0 a, 0 b}$ these are $G_(1 a)$, $G_(1 b)$, $G_(a b)$, because only the $G_(i l)$ contain $z_0$; for ${p, q} = {z_0, 0 a}$ they are $hat(O)_1$, $hat(O)_a$, $G_(1 a)$, because $T_k$ contains only one of the vertices $0 j$ and $abs(sigma) = d - 2 >= 2$. So in $X'$ the set $sigma$ lies in $conv S_1$ and three more facets. Two of these are the facets across
  $S_1 without {p}$ and $S_1 without {q}$, and each of them is united with a facet of $Q$. So $sigma$ lies in $2 + 3 - 2 = 3$ facets of $Q'$.

  _$Q'$ is not a pyramid._ An apex $a$ of $Q'$ would be adjacent to all other vertices, so $a in Sigma$. Since $Q$ is not a pyramid, at least two facets of $Q$ do not contain $a$ (@p4-sec-faces). A facet $H$ of $Q$ is united with a facet of $X'$ only if $H$ is the facet across a ridge $T without {b}$. If it does not contain $a$, then $b = a$, and the facet of $X'$ across $S_1 without {a}$ from $conv S_1$ does not contain $a$ either. So at least two facets of $Q'$ do not contain $a$, a contradiction.

  _A simplex facet._ The facets $T_a$, $a >= 1$, of $X$ are simplices that do not contain $v_1$. So they are not cut, and they are facets of $X'$. The set $T_a inter S_1$ has at most one element. So $T_a$ contains no ridge of $conv S_1$, and it is a facet of $Q'$. The number of vertices of $X'$ is greater than $d$. So $Q'$ has more vertices than $Q$.
]

The self-dual polytope $We_d$ is the first member of an infinite family. The next proposition is due to Novik and Zheng for $i$-simplicial and $i$-simple $2 i$-polytopes [NZ24, Prop. 5.3]. The bijection is theirs. Their proof uses $d = 2 i$; the following proof uses only the facets. The assumption on $T$ makes $M$ the set of all ridges.

#proposition[
  Let $P$ be a $d$-polytope, $d >= 3$, that is not a simplex, and let $T$ be a facet of $P$ that is a simplex and contains no simple vertex of $P$. Regard $T$ as a vertex of $P^*$. Then $T$ is a simple vertex of $P^*$, and its neighbours are the facets of $P$ adjacent to $T$. If each $t in T$ is identified with the facet across $T without {t}$ from $T$, then the merge of $P$, at the facet $T$, and $P^*$, at the vertex $T$, exists and is self-dual. It has $f_0 (P) + f_(d - 1)(P) - d - 1$ vertices. If $P$ is not a pyramid, then the merge is not a pyramid.
] <p4-prop-merge-with-polar>

#proof[
  Let $t_1, ..., t_d$ be the vertices of $T$, and let $F_j$ be the facet across $T without {t_j}$ from $T$. So $t_k in F_j$ if and only if $k != j$, and the $F_j$ are different.

  _The piece of $P^*$._ The vertices of $P^*$ are the facets of $P$. For a vertex $p$ of $P$ we write $[p]$ for the facet of $P^*$ that consists of the facets of $P$ containing $p$. The vertex $T$ of $P^*$ lies in the $d$ facets $[t_1], ..., [t_d]$, so it is simple, and its neighbours are $F_1, ..., F_d$. As $P^*$ is not a simplex, $S = {F_1, ..., F_d}$ is a section of $P^*$ (@p4-cor-no-section (2)). Let $Y$ be the piece without the vertex $T$. The facet $[t_j]$ contains $T$ and the ridge $S without {F_j}$ of $conv S$. Since $t_j$ is not simple in $P$, it has more than $d$ vertices, so it has a vertex other than $T$ outside $S$ and is cut. So
  every facet of $P^*$ has a $(d-1)$-dimensional part in $Y$, and the facet of $Y$ across $S without {F_j}$ from $conv S$ is the part of $[t_j]$.

  _The merge._ We identify $t_j$ with $F_j$, call the identified vertex $s_j$, and let $M$ consist of all $d$ ridges. The vertex $F_j$ lies in $f_0 (F_j) + 1 >= d + 1$ facets of $Y$, namely $conv S$ and the parts of the $[p]$ with $p in F_j$. So it is not simple in $Y$, and the vertex condition holds. The merge $Z$ has the following vertices and facets, where $p$ and $q$ are vertices of $P$ outside $T$, and $G$ and $G'$ are facets of $P$ other than $T, F_1, ..., F_d$:
  #align(center)[vertices $p$, $s_j$, $G^circle.small$ ; #h(1.5em) facets $[p]$, $H_j$, $G$.]
  Here $G^circle.small$ is $G$ as a vertex of $P^*$, and $H_j$ is the union of $F_j$ and the part of $[t_j]$. The incidences are:
  - $p in.not [q]$, #h(0.5em) $p in H_j$ if and only if $p in F_j$, #h(0.5em) $p in G$ as in $P$;
  - $s_j in [p]$ if and only if $p in F_j$, #h(0.5em) $s_j in H_k$ if and only if $j != k$, #h(0.5em) $s_j in G$ if and only if $t_j in G$;
  - $G^circle.small in [p]$ if and only if $p in G$, #h(0.5em) $G^circle.small in H_j$ if and only if $t_j in G$, #h(0.5em) $G^circle.small in.not G'$.
  For $s_j$ and $H_k$ the two sides agree: $t_j in F_k$ and $F_j in [t_k]$ both mean $j != k$. The list shows that the bijection $p <-> [p]$, $s_j <-> H_j$, $G^circle.small <-> G$ has the property that a vertex $s$ lies in the facet that corresponds to $s'$ if and only if $s'$ lies in the facet that corresponds to $s$. So $Z$ is self-dual. The number of its vertices is $(f_0 (P) - d) + d + (f_(d - 1)(P) - d - 1)$.

  _$Z$ is not a pyramid._ We show that every vertex is missed by at least two facets (@p4-sec-faces). The vertex $p$ is missed by all $[q]$, and there are at least two vertices $q$ outside $T$, since $P$ is not a simplex. The vertex $s_j$ is missed by $H_j$, and by $[q]$ for every vertex $q in.not T union F_j$. There is such a $q$, since otherwise $t_j$ would be the only vertex outside $F_j$, and $P$ would be a pyramid. The vertex $G^circle.small$ is missed by $G$. Let $x$ be a vertex of $P$ that is not in $G$. Then $G^circle.small$ is also missed by $[x]$ if $x in.not T$, and by $H_j$ if $x = t_j$.
]

#theorem(name: [for $d = 4$, up to the numbers of vertices, [NZ24, Thm 5.4]])[
  Let $d >= 4$. For every $n >= 0$ there is a self-dual elementary $d$-polytope with $(2 n + 1) binom(d + 1, 2) + d + 1$ vertices that is $2$-simple, $2$-simplicial and not a pyramid.
] <p4-thm-self-dual-infinite>

#proof[
  Let $Q_0 = hyp(d + 1)$, and let $Q_(n + 1)$ be the polytope $Q'$ that the claim in the proof of @p4-thm-two-two-infinite gives for $Q = Q_n$, for some choice of the simplex facet and of the bijection. So the $Q_n$ are elementary, $2$-simple, $2$-simplicial and not pyramids. The number of vertices and the number of facets of $X = We_d$ are both $binom(d + 1, 2) + d + 1$. So in every step the number of vertices grows by $f_0 (X') - d = binom(d + 1, 2)$, and the number of facets by $f_(d - 1)(X) - 1 - d = binom(d + 1, 2)$, since the facets $T$ and $conv S_1$ disappear and $d$ pairs of facets are united. As $hyp(d + 1)$ has $binom(d + 1, 2)$ vertices and $2 (d + 1)$ facets,
  $ f_0 (Q_n) = (n + 1) binom(d + 1, 2) , quad quad f_(d - 1)(Q_n) = n binom(d + 1, 2) + 2 (d + 1) . $

  _$Q_n$ has a simplex facet that contains no simple vertex of $Q_n$._ For $n = 0$ take $T_0$; every vertex of $hyp(d + 1)$ lies in $d + 1$ facets. For $n >= 1$ take the facet $T_1$ of $X$, a facet of $Q_n$ by the end of the proof of @p4-thm-two-two-infinite. Its vertices $0 1$ and $1 l$, $l >= 2$, are not in $S_1 = {z_0} union {0 k : k >= 2}$. So they lie in as many facets of $Q_n$ as of $X$. By the list in the proof of @p4-thm-self-dual these are $1 + (d - 1) + binom(d - 1, 2)$ facets for $0 1$ and $1 + 2 + (d - 2)$ facets for $1 l$, so at least $d + 1$.

  Let $Z$ be the merge of $P = Q_n$ and $P^*$ in @p4-prop-merge-with-polar for this facet. It is self-dual and not a pyramid, and it has the stated number of vertices. It is elementary, by @p4-thm-polar, @p4-prop-additive and @p4-thm-gluing (3).

  _$Z$ is $2$-simplicial_, and so also $2$-simple. The polytopes $P$ and $P^*$ are $2$-simplicial. So the piece $Y$ of $P^*$ is, since a part of a triangle that is a $2$-face is the whole triangle. By the proof of @p4-cor-two-simplicial it is enough to show the edge condition. Two elements $F_j$, $F_k$ of the section $S$ are related in $P^*$ (@p4-lem-section (4)), so they are joined by an edge of $P^*$. This edge lies in at least $d - 1$ facets of $P^*$. All of them have parts in $Y$, and $conv S$ contains the edge, too. So it lies in at least $d$ facets of $Y$, and the edge condition holds.
]

For $n = 0$ this is $We_d$. For $d = 4$ the numbers of vertices are $15, 35, 55, ...$, and for $d = 5$ they are $21, 51, 81, ...$

#remark[
  By @p4-prop-k-simplicial an elementary $d$-polytope that is $3$-simplicial and $3$-simple is glued from simplices only, and so is its polar. In Part VI it is shown that the simplex is the only one (@p6-thm-k-simplicial).
] <p4-rem-three-three>
