#import "notation.typ": *

= The number of flips <p3-sec-flips>

By @p2-thm-reduction every elementary $4$-polytope other than the simplex has, after finitely many flips, a removal move with $q >= 1$. Up to level $13$ at most one flip is needed (@p3-comp-two-flips). In general there is no bound on the number of flips. The
examples are pyramids, so the question is one on $3$-polytopes and $Delta$–$Y$ transformations. We use the medial graph $Med(K)$ and its strands (@p2-sec-rooted).

For $n >= 1$ cut the cube $[-1, 1]^3$ by the planes $x = c_1, ..., x = c_n$, $y = c_1, ..., y = c_n$, $z = c_1, ..., z = c_n$ with $-1 < c_1 < ... < c_n < 1$. Let $frak(C)^((n))$ be the arrangement of the $3 n$ closed curves in which these planes meet the boundary of the cube. The planes parallel to one side give a
_family_ of $n$ curves.

#lemma[
  $frak(C)^((n))$ is the medial graph of a $3$-polytope $K^((n))$ with $6 n^2$ edges.
] <p3-lem-grid-medial>

#proof[
  _A criterion._ Let $K$ be a connected plane graph whose vertex–face incidence graph $I(K)$ is simple, has all degrees at least $3$, and in which every $4$-cycle surrounds a node of the medial graph, that is, consists of the two ends and the two faces of an edge. Then $K$ is the graph of a $3$-polytope. Indeed, as $I(K)$ is simple, every face is bounded by a cycle, of length at least $3$. _$K$ has no parallel edges._ Let $e_1 != e_2$ join $p$ and $p'$, with the faces $R$, $R'$ at $e_1$ and $S$, $S'$ at $e_2$. A face at $e_1$ and a different face at $e_2$ share $p$ and $p'$, so together with them they form a $4$-cycle of $I(K)$ and are the two faces of an edge $p p'$. A face contains only one edge
  $p p'$, since it is bounded by a cycle of length at least $3$. If $R in.not {S, S'}$, this gives $S = R'$ and $S' = R'$, a contradiction. The same holds for $R'$. So ${R, R'} = {S, S'}$, and $R$ contains $e_1$ and $e_2$, a contradiction. If two faces $R$, $R'$ share two vertices $p$, $p'$, then $(p, R, p', R')$ is a $4$-cycle of $I(K)$. So $p p'$ is
  an edge of both $R$ and $R'$. If $R$ and $R'$ shared three vertices, both would be the triangle on these vertices, and $K$ would have vertices of degree $2$. So two faces have nothing, a vertex or an edge in common, and all degrees are at least $3$. This is the standard criterion for $3$-connectedness of a plane graph, and Steinitz' theorem applies.

  _The arrangement._ The planes cut the cube into boxes with the indices $(i_1, i_2, i_3) in {0, ..., n}^3$. The faces of $frak(C)^((n))$ are the intersections of the boundary of the cube with the boxes that have an index $0$ or $n$; each is a disc. The curves of one family are disjoint. Two curves of different families cross in two points, for example in $(c_i, c_j, 1)$ and $(c_i, c_j, -1)$. So $frak(C)^((n))$ is a connected $4$-regular plane graph with $3 dot 2 n^2 = 6 n^2$ nodes. Two faces share an edge if and only if
  their indices differ by $1$ in one coordinate and agree in the others, and then they share one edge only. So the faces with even and with odd sum of indices form a proper $2$-colouring, and $frak(C)^((n))$ is the medial graph of the plane graph $K^((n))$ whose vertices are the even faces and whose faces are the odd ones. Its incidence graph $I(K^((n)))$ is the subgraph of the grid graph that is induced on the boundary boxes.

  _Degrees._ A box with exactly one index in ${0, n}$ has four neighbours on the boundary. A box with exactly two such indices also has four: two in the direction of the third coordinate and one in each of the two other directions. A box at a corner of the cube has three. For $n = 1$ all boxes are at corners.

  _The $4$-cycles._ A $4$-cycle in the grid graph is a unit square: two coordinates run through $i, i + 1$ and $j, j + 1$, and the third index $l$ is fixed. If $l in {0, n}$, the four boxes meet in one point of the boundary of the cube, which is a node of $frak(C)^((n))$. Suppose that $0 < l < n$. Then $n >= 2$, and each of the pairs $(i, j)$, $(i + 1, j)$, $(i, j + 1)$, $(i + 1, j + 1)$ contains an index $0$ or $n$. As $i, j < n$, the pair $(i, j)$ gives $i = 0$ or $j = 0$, say $i = 0$. From
  $(1, j + 1)$ we get $j + 1 = n$, since $1 != n$. Then $(i + 1, j) = (1, n - 1)$ contains $0$ or $n$ only if $n = 1$, a contradiction.
]

$K^((1))$ is the tetrahedron, and $K^((2))$ is the rhombic dodecahedron, with the $f$-vector $(14, 24, 12)$. With the other colouring one gets the polars.

#theorem(name: [no bound on the number of flips])[
  Let $n >= 2$. Every sequence of removal moves that begins at $pyr(K^((n)))$ and ends with a move with $q >= 1$ contains at least $n - 1$ flips before this move. So there is no number $N$ such that every elementary $4$-polytope other than the simplex has a removal move with $q >= 1$ after at most $N$ flips.
] <p3-thm-flips>

#proof[
  By @p2-prop-pyr-moves the moves are steps on $3$-polytopes with the same $q$, and a step with $q = 0$ is a triangle move of the strands (@p2-sec-rooted). In $Med(K^((n)))$ the strands are the $3 n$ simple closed curves in three families; two curves of the same family do not cross, and two of different families cross twice. A triangle move preserves this, and the three strands of a triangle cross pairwise, so they are from three different families.

  For strands $alpha$, $beta$, $gamma$ from three different families let $s(alpha; beta, gamma) = 1$ if $alpha$ separates the two crossings of $beta$ and $gamma$, and $0$ otherwise. In $Med(K^((n)))$ all these numbers are $1$: the curve $z = c_k$ separates $(c_i, c_j, 1)$ from $(c_i, c_j, -1)$. A triangle move at the triangle of $alpha$, $beta$, $gamma$ moves the crossing of $beta$ and $gamma$ in the triangle across $alpha$, and likewise for the other two pairs. It does not change $s(alpha'; beta, gamma)$ for $alpha' != alpha$. So for given $beta$,
  $gamma$ a flip changes at most one of the numbers $s(alpha'; beta, gamma)$.

  Suppose that $K'$ is reached after $k$ flips and has a step with $q >= 1$, that is, a vertex of degree $3$ on a triangle. They are two triangular faces of $Med(K')$ with a common side. Let $alpha$ be the strand of this side, and $beta$, $gamma$ the strands that cross it at its ends. So $beta$ and $gamma$ cross at the third corner of the first triangle and at that of the second one. The two corners are different: otherwise $beta$ would be the closed curve formed by its two sides in the triangles, and would meet $alpha$ only once. So these are the two crossings of $beta$ and $gamma$, and the union of the two triangles is a disc bounded by a segment of $beta$ and a segment of $gamma$ between them. The interior of the
  segment of $beta$ contains exactly one crossing, the one with $alpha$. So another strand $alpha'$ of the family of $alpha$ does not meet this segment and does not separate its ends: $s(alpha'; beta, gamma) = 0$. These are $n - 1$ numbers that have changed from $1$ to $0$, for the same pair $beta$, $gamma$. So $k >= n - 1$.
]

The first polytope in this family that needs two flips is $pyr(K^((3)))$; it has $f_0 = f_3 = 29$ and level $48$. The following example is smaller, and a still smaller one is in @p3-comp-two-flips.

#example(name: [the icosahedron])[
  Let $K$ be the icosahedron. The pyramid $pyr(K)$, with $(f_0, f_3) = (13, 21)$ and level $24$, has only flips as removal moves, and so has every polytope that is obtained from it by one flip. Indeed, all vertices of $K$ have degree $5$, so its steps are the removals of a triangle $p p' p''$, with $q = 0$. The new $3$-polytope has a vertex of degree $3$, which lies in three quadrilaterals; $p$, $p'$, $p''$ have degree $4$, since each loses two edges and gains one; and the
  other vertices have degree $5$. So no triangle contains a vertex of degree $3$, and all steps have $q = 0$. By @p3-comp-two-flips exactly four flips are needed.
] <p3-ex-icosahedron>

#computation(name: [the number of flips; `flips.cpp`, `levels.cpp`])[
  For an elementary type other than the simplex let $k$ be the smallest number of flips after which there is a removal move with $q >= 1$.
  + For $pyr(K^((n)))$ we have $k = n - 1$ for $n = 2, 3, 4$. For the pyramid over the icosahedron $k = 4$.
  + All elementary types of level at most $13$ have $k <= 1$.
  + Among the pyramids over the $208150$ $3$-polytopes with $7$ to $21$ edges, $208035$ have $k = 0$, $114$ have $k = 1$, and exactly one has $k = 2$. It has level $14$ and $f_0 = f_3 = 12$. Its base has the $f$-vector $(11, 20, 11)$, is self-polar, and has the faces
    ${1,2,4,5}$, ${2,3,5,8}$, ${0,3,7,8}$, ${1,4,6,9}$, ${0,6,7,9}$, ${2,4,7,8,9}$, ${0,3,10}$, ${1,5,10}$, ${3,5,10}$, ${0,6,10}$, ${1,6,10}$.
  By (2) and (3), $14$ is the smallest level with $k >= 2$. The types of level $14$ that are not pyramids were not enumerated.
] <p3-comp-two-flips>

We do not know an upper bound for $k$ in terms of $lev$. Lower bounds for the number of $Delta$–$Y$ transformations that reduce a planar graph completely were given by Chang and Erickson, with invariants of curves: for a plane graph with $n$ vertices and treewidth $Omega(sqrt(n))$ the reduction to one vertex needs $Omega(n^(3\/2))$ steps [CE17, abstract]. @p3-thm-flips counts something else, the steps before the first one that lowers the number of edges.
