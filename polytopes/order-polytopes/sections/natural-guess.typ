#import "../preamble.typ": *

= The natural guess <sec-ord-ng>

For cycle posets the natural guess is at most the dimension of the realization
space, and it is smaller except in a subfamily with $k = 2$. The difference is a lower bound for the number of independent incidence
stresses at every realization.

#proposition[
  Let $Z = Z(ell)$ be a cycle poset with $d$ elements and $cal(P)$ the combinatorial type of
  $OO(Z)$. Then $dim R0(cal(P)) = d(d+2)$ and
  $ NG(cal(P)) - d(d+2) = 2 d (k - 1) - sigma(Z), quad
    sigma(Z) = sum_S abs(S) product_(e "without element of" S) ell_e, $
  where $S$ runs over the sets of pairwise non-adjacent $z_i$, and the product runs over the
  runs $e$ that contain no element of $S$. The difference $sigma(Z) - 2 d (k-1)$ is
  non-negative; for $k = 2$ it equals $(A - 2)(B - 2)$ with $A = ell_0 + ell_2$,
  $B = ell_1 + ell_3$, and for $k >= 3$ it is positive. Every realization with the origin in its interior has at least
  $sigma(Z) - 2 d (k-1)$ linearly independent incidence stresses.
] <prop-ord-ng>

#proof[
  By @lem-ord-cofacets the cofacet of a vertex with set $S$ has $abs(S) + (2k - 2 abs(S))$
  elements, so the vertex lies on $m - (2k - abs(S)) = d + abs(S)$ facets, and there are
  $product ell_e$ vertices with this set, where the product is over the runs without an element of $S$. With $n$ the number of vertices,
  $mu = d n + sigma(Z)$ and $NG = d(n + m) - mu = d m - sigma(Z)$, and $m = d + 2k$.

  For $k = 2$ the sets $S$ are the four singletons, where ${z_i}$ contributes the product of the
  lengths of the two runs not containing $z_i$, and the pairs ${z_0, z_2}$, ${z_1, z_3}$, which
  contribute $2$ each. So $sigma(Z) = A B + 4$, while $2 d = 2(A + B)$, and the difference is
  $(A-2)(B-2) >= 0$. Let $k >= 3$. The function $sigma$ is affine in each $ell_e$, and its
  partial derivative with respect to $ell_e$ is a sum of non-negative terms, among them one
  term $product ell_f >= 1$ for each of the $2k - 2$ singletons ${z_i}$ with $z_i$ not on the
  run $e$. As $d = sum_e ell_e$, the partial derivative of $2 d (k-1)$ is $2k - 2$, so the
  difference does not decrease when an $ell_e$ increases, and it suffices to consider the crown,
  $ell = (1, ..., 1)$. There every non-empty set of minimal elements, and every non-empty set of
  maximal elements, is a set $S$, which gives $2 dot k 2^(k-1) = k 2^k$; and there are further
  sets $S$ with a minimal and a maximal element, since $k >= 3$. So
  $sigma > k 2^k >= 4 k (k-1) = 2 d (k-1)$, as $2^k >= 4 (k-1)$ for $k >= 3$.

  We show that the type $cal(P)$ is not a join. By @thm-ord every realization is a projective image of
  $OO(Z)$, so by @sec-faces it suffices that $OO(Z)$ is not a join. Suppose it is, with
  complementary subspaces $W_1, W_2$. Then every form $H_j$ vanishes on $W_1$ or on $W_2$
  (@sec-faces). The forms of the two kinds lie in complementary subspaces of the dual space, and
  there are forms of both kinds, because the $H_j$ span the dual space. So a minimal linearly
  dependent set of forms $H_j$ consists of forms of one kind. On the other hand, the matroid of
  the $H_j$ is connected, that is, any two of the $H_j$ lie in a common minimal linearly
  dependent set. Indeed, this matroid is dual to the matroid of the facet Gale diagram of
  @lem-ord-diagram [Oxl11, Thm 2.2.8], and a matroid is connected iff its dual is
  [Oxl11, Cor. 4.2.5]. Since lying in a common circuit is an equivalence relation
  [Oxl11, Prop. 4.1.2], it suffices that any two vectors of the diagram are joined by a sequence
  of minimal linearly dependent sets in which consecutive sets intersect; this is shown in the
  proof of @lem-ord-connected (the case in which all $vb(epsilon)_e$ remain). This is a contradiction.

  Since $cal(P)$ is projectively unique (@thm-ord) and not a join, $dim R0(cal(P)) = d(d+2)$
  by @lem-orbit-pre, and every realization has at least $d(d+2) - NG(cal(P))$ independent
  stresses by @eq-maxwell.
]

@tab-ord lists some small cases. For the crown $Z(1,1,1,1)$ with four elements the count is exact, as for all
$Z(ell)$ with $k = 2$ and $ell_0 = ell_2 = 1$ or $ell_1 = ell_3 = 1$. For $Pi_0$
the natural guess is too small by one; for the crowns with six and eight elements, where
$sigma = 6 + 18 + 6 = 30$ and $sigma = 8 + 40 + 48 + 8 = 104$, it is too small by $6$ and by
$56$. For the crown with ten elements, $sigma = 10 + 70 + 150 + 100 + 10 = 340$ and
$NG = d m - sigma = 10 dot 20 - 340 = -140$ is negative, while the realization space has dimension $120$. For the crown with $2k$ elements, $sigma > k 2^k$ for $k >= 3$ by the proof of @prop-ord-ng, while
$2 d (k-1) = 4 k (k-1)$: the difference is unbounded. The coranks in
the table were computed at the $0\/1$ realization and agree with the lower bound of
@prop-ord-ng; so these realizations have no infinitesimal motions other than the trivial ones
(@sec-rs).

#figure(
  table(
    columns: 6, align: (left, center, left, center, center, center), stroke: 0.4pt, inset: 4.5pt,
    table.header([poset], [$d$], [$f$-vector], [$NG$], [corank of $J$], [$d(d+2)$]),
    [$Z(1,1,1,1)$], [$4$], [$(7, 17, 18, 8)$], [$24$], [$0$], [$24$],
    [$Pi_0 = Z(2,1,1,2)$], [$6$], [$(15, 57, 97, 86, 41, 10)$], [$47$], [$1$], [$48$],
    [crown $Z(1^6)$], [$6$], [$(18, 73, 129, 116, 54, 12)$], [$42$], [$6$], [$48$],
    [crown $Z(1^8)$], [$8$], [$(47, 265, 656, 896, 730, 360, 104, 16)$], [$24$], [$56$], [$80$],
  ),
  caption: [Order polytopes of cycle posets. The last column is the dimension of $R0$ at every
    realization, by @thm-ord and @prop-ord-ng; it equals $NG$ plus the corank. The $f$-vectors and the coranks are computed in exact
    rational arithmetic at the $0\/1$ realization, translated so that the barycentre of the
    vertices is the origin (`code/order_table.py`); in all rows the corank equals the lower
    bound of @prop-ord-ng.],
  kind: table,
) <tab-ord>

