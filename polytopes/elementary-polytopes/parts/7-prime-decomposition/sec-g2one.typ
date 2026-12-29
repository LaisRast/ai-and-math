#import "notation.typ": *
#import "fig-polygon.typ": fig-polygon

= Polytopes with $g_2 = 1$ <p7-sec-one>

There are $20299$ types of $4$-polytopes with $g_2 = 1$ and at most nine vertices:
$1, 11, 371, 19916$ with $6, 7, 8, 9$ vertices [Fir20].

#theorem[
  Each of the $20299$ types of $4$-polytopes with $g_2 = 1$ and at most nine vertices reduces to
  the single prime class $DD$: a sequence of reducing steps leads to simplices and one member of
  $DD$. By polarity the same holds for all $4$-polytopes with $g_2 = 1$ and at most nine facets.
] <p7-thm-one-census>

This is a computation (`code/part-7/primes_decompose.py`). The reduction is greedy: a splitting
or a move with $q >= 1$ is made whenever there is one; otherwise the flip class is searched for
a member that has one. For $29266$ of the types met in the reductions such a search was needed.
We repeated the computation with independent code, which computes the face lattices from the
coordinates of [Fir20] by exact convex hulls and has its own test for isomorphism, with five
different orders of the reducing steps; the result is the same in all cases. A further
$1566$ types with $g_2 = 1$ and $10$ to $13$ vertices, found by random search
(`code/part-7/primes_random_pool.py`), also reduce to $DD$. In a larger search we generated $131358$ further types with $g_2 = 1$ and up to $70$ vertices
by other constructions: gluings of two elementary polytopes along a
facet with five vertices, wedges over $3$-polytopes, Cayley polytopes, convex hulls of subsets
of the vertices of products, points in special position, and a search that moves towards
types without moves with $q >= 1$ and without splittings. All of them reduce to $DD$; $124335$ of them have at least ten vertices and at least ten
facets. This search was made once, its complete records are too large to be included, and we count it as evidence for @p7-conj-one only. Among the types with at least ten vertices and at least ten facets, $1252$ have only flips, but a member of their
flip class has a move with $q >= 1$ or is a connected sum, or its polar is one. These hardest cases are included, most of them with coordinates, and
`code/part-7/larger_sample.py` checks them and reduces them again.

#corollary[
  A $4$-polytope with $g_2 = 1$ and at most nine vertices or at most nine facets is
  unobstructed at every realization. Its realization space is a smooth manifold of dimension
  $NG = f_0 + f_3 + 9$, and its projective realization space is a smooth manifold of dimension
  $f_0 + f_3 - 15$.
] <p7-cor-one-census>

#proof[
  @p7-lem-additive and @p7-prop-D give $c = 0$. Then the realization space is a manifold of dimension
  $NG$ (@p1-prop-smooth-pre), and $NG = f_0 + f_3 + 10 - g_2$. A polytope with $g_2 = 1$ is not a
  pyramid, so @p1-thm-proj applies.
]

This answers @p1-q-two, whether $c >= 1$ forces $g_2 >= 2$, for polytopes with at
most nine vertices or facets.

== Simplicial and simple polytopes

Let $S_k$ be the type of the free sum of a $k$-gon and a triangle, $k >= 3$. Its vertices are
$p_i$, $i in bb(Z) \/ k$, and $t_0, t_1, t_2$, and its facets are the $3k$ tetrahedra
${p_i, p_(i+1), t_a, t_b}$. It is simplicial with $g_2 = 1$, and $S_3 = Delta_2 plus.o Delta_2$.

#proposition[
  For every $k >= 4$ a sequence of removal moves leads from $S_k$ to $S_(k-1)$. For $k >= 7$ the
  eleven moves of @p7-tab-eleven do it; they replace the path $p_(-4), p_(-3), ..., p_0, p_1$ of the
  polygon by a path with one vertex less.
] <p7-prop-polygon>

#figure(
  table(
    columns: 4, align: (center, center, left, center),
    table.header[step][type][at][$q$],
    [1], [II], [${p_(-1), p_(-2), t_0, t_1}$], [0],
    [2], [II], [${p_(-1), p_0, t_0, t_2}$], [0],
    [3], [I], [$p_(-1)$], [0],
    [4], [II], [${p_(-2), p_(-3), t_0, t_2}$], [0],
    [5], [I], [$p_(-2)$], [1],
    [6], [II], [${p_(-3), t_1, t_2, w_4}$], [0],
    [7], [I], [$p_(-3)$], [1],
    [8], [I], [$w_4$], [0],
    [9], [II], [${p_0, t_1, t_2, w_2}$], [0],
    [10], [I], [$p_0$], [1],
    [11], [I], [$w_2$], [1],
  ),
  caption: [Eleven removal moves from $S_k$ to $S_(k-1)$, $k >= 7$. The vertex created in step
    $s$ by a move of type II is called $w_s$. The result is $S_(k-1)$ with the path
    $p_(-4), w_6, w_1, w_9, p_1$ in place of $p_(-4), ..., p_1$.],
) <p7-tab-eleven>

@p7-fig-polygon shows at which steps the vertices of the path are removed and the new vertices $w_s$ are created.

#fig-polygon() <p7-fig-polygon>

#proof[
  For $k = 4, 5, 6$ sequences of $9$, $11$ and $11$ moves were found by a search
  (`code/part-7/primes_path.py`). Let $k >= 7$. A move reads and changes only the following part of the
  type: for a move of type I at $v$, the facets through $v$; for a move of type II at $F$, the
  facet $F$, the four facets that share a triangle with $F$, and for each vertex of $F$ whether
  it is simple. For $k = 12$ we carried out the eleven moves by computer
  (`code/part-7/primes_polygon_family.py`). The facets that are read or changed are the $15$ facets over
  the five edges of the path $p_(-4), ..., p_1$, and their images. Let $R_k$ be the set of the
  other $3(k - 5)$ facets of $S_k$. We claim that for every $k >= 7$ the type after $s$ steps is
  $R_k union L_s$ with the same set $L_s$ of labelled facets as for $k = 12$. This is shown by
  induction on $s$. For a move of type I, the vertex that is removed lies in no facet of $R_k$.
  For a move of type II at $F in L_(s-1)$: a tetrahedron has exactly four neighbours, and those
  found for $k = 12$ lie in $L_(s-1)$. The vertices of $F$ that lie in facets of $R_k$ are among
  $t_0, t_1, t_2$, since none of the five facets $F$ contains $p_(-4)$ or $p_1$; and each $t_a$
  lies in $2(k - 5) >= 4$ facets of $R_k$ and in $F$, so it is not simple. This is where
  $k >= 7$ is used. Whether the other vertices of $F$ are simple is read in $L_(s-1)$. So the
  eleven moves can be carried out for every $k >= 7$, with the same effect, and $L_(11)$ is the
  set of the $12$ facets over the path $p_(-4), w_6, w_1, w_9, p_1$.
]

#known("Theorem", "Nevo and Novinsky [NN11, Thm 1.3]")[
  A simplicial $d$-polytope with $g_2 = 1$, $d >= 4$, is obtained by stacking from a polytope
  that is not a connected sum, and the simplicial $d$-polytopes with $g_2 = 1$ that are not
  connected sums are the free sums $Delta_i plus.o Delta_(d-i)$, $2 <= i <= d - 2$, and the free
  sums of a $k$-gon, $k >= 4$, and $Delta_(d-2)$.
] <p7-thm-nn>

#proof(title: [Proof of @p7-thm-intro-one])[
  Part (1) is @p7-thm-one-census. For (2), let $P$ be a simplicial $4$-polytope with $g_2 = 1$.
  Stacking a facet creates a simple vertex whose four facets are tetrahedra, so its inverse is a
  removal move of type I with $q = 4$. By @p7-thm-nn such moves reduce $cal(P)$ to some $S_k$,
  $k >= 3$, and by @p7-prop-polygon further moves reduce it to $S_3 in DD$. The simple case is polar.
]

For simplicial and for simple polytopes $c = 0$ holds for a simpler reason
(@p1-sec-bounds), so part (2) says nothing new about realization spaces. It shows that the reduction
works on an infinite family in which flips cannot be avoided.

#conjecture[
  Every $4$-polytope with $g_2 = 1$ reduces to the prime class $DD$.
] <p7-conj-one>

The conjecture says that $DD$ is the only prime class with $g_2 = 1$, and that the polytopes
with $g_2 = 0$ that are split off reduce to simplices, which is true by
@p2-thm-reduction. By @p7-lem-additive it implies that every $4$-polytope with $g_2 = 1$ is
unobstructed at every realization, which is a positive answer to @p1-q-two and the
case $g_2 = 1$ of the conjecture $c <= g_2$ (@p1-conj-Y). By @p7-cor-shephard it also
implies that the projectively unique $4$-polytopes with $g_2 = 1$ are exactly the four members
of $DD$.
