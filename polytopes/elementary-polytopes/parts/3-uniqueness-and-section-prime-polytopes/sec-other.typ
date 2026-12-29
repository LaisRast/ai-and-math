#import "notation.typ": *

= Other cuts, standard constructions, and open questions <p3-sec-other>

== Cuts by slices that are not tetrahedra <p3-sec-balanced>

A section is a cut by a hyperplane that meets the polytope in a tetrahedron. The count
behind @p2-prop-cut works for every hyperplane through vertices that crosses no edge.

#proposition[
  Let $P$ be a $4$-polytope and $H$ a hyperplane that meets the interior of $P$ such that no
  edge of $P$ crosses $H$, that is, every edge lies in a closed half-space of $H$. Let
  $C = P inter H$, the _slice_, a $3$-polytope whose vertices are the vertices of $P$ in $H$;
  let $P_1$, $P_2$ be the two parts of $P$, and $Fl(H)$ the set of the $2$-faces $R$ of $C$
  that are not $2$-faces of $P$, the _flattened_ $2$-faces. Then
  $ g_2(P) = g_2(P_1) + g_2(P_2) + f_0(C) - 4 - sum_(R in Fl(H)) (f_0(R) - 3), $ <p3-eq-slice-g2>
  $ lev(P) = lev(P_1) + lev(P_2) + 8 - f_0(C) - abs(Fl(H)). $ <p3-eq-slice-level>
] <p3-prop-slice>

#proof[
  The vertices of $P_k$ are the vertices of $P$ in the closed half-space, since a new vertex
  would be an interior point of an edge. The facets of $P_k$ are $C$ and $F inter P_k$ for
  the facets $F$ of $P$ with a vertex strictly on the side $k$. If $F$ has vertices strictly
  on both sides, we say that $F$ is cut; then $F inter H$ is a $2$-face $R$ of $C$: it is the
  intersection of the facets $F inter P_1$ and $C$ of $P_1$, and it is $2$-dimensional
  because $H$ meets the relative interior of $F$. Its relative interior lies in the relative
  interior of $F$, so $R$ is not a $2$-face of $P$, and $F$ is the only facet of $P$ that
  contains $R$. Conversely a $2$-face $R$ of $C$ lies in one further facet $F_1 inter P_1$ of
  $P_1$ and in one further facet $F_2 inter P_2$ of $P_2$. If $F_1 = F_2$, this facet is cut
  and $R in Fl(H)$. If $F_1 != F_2$, then neither is cut, since a cut facet through $R$ is
  the only facet of $P$ through $R$; so $F_1$ has no vertex strictly on the side $2$ and
  $F_2$ none strictly on the side $1$. The face $F_1 inter F_2$ of $P$ lies in
  $P_1 inter P_2 = C$ and contains $R$; it has dimension at most $2$, so it lies in
  $C inter aff R = R$, and $R = F_1 inter F_2$ is a $2$-face of $P$. So the cut facets
  correspond to the elements of $Fl(H)$, and
  $ f_0(P_1) + f_0(P_2) &= f_0(P) + f_0(C), quad f_3(P_1) + f_3(P_2) = f_3(P) + 2 + abs(Fl(H)), \
    f_(03)(P_1) + f_(03)(P_2) &= f_(03)(P) + 2 f_0(C) + sum_(R in Fl(H)) f_0(R). $
  Insert this into @p1-eq-elem-g2four and into the definition of the level.
]

Let $corr(H) = f_0(C) - 4 - sum_(R in Fl(H)) (f_0(R) - 3)$, so that
$g_2(P) = g_2(P_1) + g_2(P_2) + corr(H)$. For a tetrahedron $C$ this is @p2-prop-cut, with
$corr(H) = 0$ and $abs(Fl(H)) = m$.

#corollary[
  If $P$ is elementary, then for every hyperplane as in @p3-prop-slice
  $ sum_(R in Fl(H)) (f_0(R) - 3) >= f_0(C) - 4, $
  and $g_2(P_1) + g_2(P_2) = sum_(R in Fl(H)) (f_0(R) - 3) - f_0(C) + 4$. In particular, if all
  flattened $2$-faces of $C$ are triangles, then $C$ is a tetrahedron: in an elementary
  polytope a hyperplane spanned by vertices that crosses no edge and flattens only triangles
  meets $P$ in a tetrahedron.
] <p3-cor-slice>

#proof[
  $g_2(P_k) >= 0$ by the theorem of Kalai [Kal87, Thm 1.4].
]

We did not derive the last sentence and the statement of Adiprasito, Burens and Nevo that a
missing triangle of an elementary polytope lies in a facet (@p2-cor-triangles) from each other.

We call the cut _balanced_ if $corr(H) = 0$. A cut of an elementary polytope is balanced if
and only if both parts are elementary. Examples of balanced cuts are: $C$ a tetrahedron;
$C$ a pyramid over a $k$-gon whose base is flattened, since $k - 3 = (k + 1) - 4$ and
flattened triangles contribute $0$; $C$ a triangular prism with two squares flattened. A
cut with all $2$-faces of $C$ flattened is balanced if and only if $f_0(C) = f_2(C)$, since
$2 f_1(C) - 3 f_2(C) = f_0(C) - 4$ is equivalent to $f_0(C) = f_2(C)$ by Euler's formula.

#example[
  _The pyramid over the cube._ The pyramid $P = pyr([0, 1]^3)$ with apex $a$ has only flips
  as removal moves, and its only sections are of flip kind; it is the type 9-3 of
  @p2-tab-irreducible, with $lev = 12 - 6 = 6$. Let $H$ be the hyperplane through $a$ and the
  plane ${x = y}$ of the base. No edge crosses $H$: the vertices of the cube outside $H$
  are $(1, 0, z)$ and $(0, 1, z)$, which are not adjacent. The slice $C = P inter H$ is the
  pyramid over the rectangle $R_0$ with the vertices $(0, 0, z)$, $(1, 1, z)$, so $f_0(C) = 5$.
  Its $2$-faces: $R_0$ lies in the interior of the facet $[0, 1]^3$ and is flattened; the two
  triangles over the diagonals of the squares $z = 0$ and $z = 1$ lie in the interior of the
  pyramids over these squares and are flattened; the two triangles over the vertical edges
  are $2$-faces of $P$. So $Fl(H)$ consists of $R_0$ and two triangles,
  $sum_(R in Fl(H)) (f_0(R) - 3) = 1 = f_0(C) - 4$, the cut is balanced, the parts are two
  pyramids over triangular prisms, of level $3$, and $6 = 3 + 3 + 8 - 5 - 3$ by
  @p3-eq-slice-level. In the same way the pyramid over the octahedron is cut into two $2$-fold
  pyramids over a square.
] <p3-ex-cube>

#proposition[
  Let a plane through vertices of a $3$-polytope $K$ cross no edge of $K$ and meet the
  interior of $K$, in a $k$-gon $R_0$, cutting $K$ into $K_1$ and $K_2$. Then the hyperplane
  through the apex and this plane is a balanced cut of $pyr(K)$ into $pyr(K_1)$ and
  $pyr(K_2)$: the slice is $pyr(R_0)$, and the flattened $2$-faces are $R_0$ and the triangles
  over those edges of $R_0$ that are not edges of $K$.
] <p3-prop-balanced-pyr>

#proof[
  As in @p3-ex-cube. No edge of $pyr(K)$ crosses the hyperplane. The polygon $R_0$ lies in the
  relative interior of the facet $K$. An edge of $R_0$ that is not an edge of $K$ is a
  diagonal of a face $R$ of $K$, and the triangle over it lies in the relative interior of
  the facet $pyr(R)$. The triangle over an edge of $R_0$ that is an edge of $K$ is a $2$-face.
  So $sum_(R in Fl(H)) (f_0(R) - 3) = k - 3 = f_0(pyr(R_0)) - 4$.
]

One could hope for an induction on the level by balanced cuts of this kind, without flips. The hypersimplex shows that this is impossible.

#proposition(name: [no balanced cuts of the hypersimplex])[
  Let $P$ be a realization of $hyp$ or of $hyp^*$, and $H$ a hyperplane as in @p3-prop-slice.
  + If $P$ has the type of $hyp$, then $corr(H) = -1$. So $P$ has no balanced cut.
  + If $P$ has the type of $hyp^*$, then $P inter H$ is a tetrahedron on one of the five sections of flip kind. So no cut of this kind gives two parts of smaller level.
] <p3-prop-no-balanced>

#proof[
  Let $A$ and $B$ be the sets of the vertices strictly on the two sides of $H$. They are not empty, and no vertex in $A$ is adjacent to a vertex in $B$.

  (1) The vertices are the $2$-subsets of ${1, ..., 5}$, two of them are adjacent if and only if they meet, and the facets are the five tetrahedra $T_i$ on the four sets that contain $i$ and the five octahedra $O_k$ on the six sets that do not contain $k$. So every set in $A$ is disjoint from every set in $B$. If both $A$ and $B$ had two members, two members of $A$ would cover at least three elements and two members of $B$ as well, but there are only five. So we may assume that $A = {12}$ and $B subset {34, 35, 45}$. The other
  vertices lie in $H$, among them the six vertices $1i$, $2i$ with $i in {3, 4, 5}$. Suppose that one of $34$, $35$, $45$ is in $H$, say $45$. Then $H$ contains the vertices $23$, $24$, $25$, $45$ of $O_1$. The first three form a $2$-face of the octahedron $O_1$, its intersection with $T_2$, and $45$ is not in the plane of this face. So $H = aff O_1$ supports $P$, a contradiction. So $B = {34, 35, 45}$, and the slice $C$
  is the convex hull of the six vertices $1i$, $2i$.

  The facets with vertices on both sides are those that contain $12$ and a member of $B$, that is, $O_3$, $O_4$, $O_5$. By the proof of @p3-prop-slice they correspond to the flattened $2$-faces, and the $2$-face of $C$ in $O_3$ has the vertices $14$, $15$, $24$, $25$. So there are three flattened quadrilaterals, and $corr(H) = 6 - 4 - 3 = -1$.

  (2) In the notation of @p3-thm-PU the vertices are $h_1, ..., h_5$ and $s_1, ..., s_5$, where $s_i$ is simple with the neighbours $h_k$, $k != i$. The $h_k$ are pairwise adjacent, because $h_k$ and $h_l$ correspond to two octahedra with a common triangle. So not both sides contain some $h_k$, and one of the sides, $A$ say, consists of points $s_i$ only. Let $s_i in A$. All its neighbours $h_k$, $k != i$, are in $H$, since they are not in $A$ and not in $B$. They are affinely independent (@p2-prop-cut (1)), so they span $H$, and $P inter H$ is the
  tetrahedron on them. The section is of flip kind, and one part has the level of $P$ (@p2-lem-levels (1)).
]

So an induction on the level by cuts of $P$ and $P^*$ along hyperplanes into elementary parts needs $hyp$ or $hyp^*$ as a building block, whatever slices are allowed.

#remark[
  _Which cuts are the basic ones._ Sections are the cuts that are always balanced, in both
  directions and for every value of $g_2$; that are defined combinatorially
  (@p2-def-section); and that have an unconditional inverse (@p2-thm-gluing). For a slice that is
  not a tetrahedron none of the three holds in general: whether five or more vertices span
  a cut depends on the realization, as they must lie in a hyperplane; the cut is balanced
  only if enough $2$-faces that are not triangles are flattened; and gluing two polytopes
  along facets $C$ needs realizations in which the two copies of $C$ and the flattened
  dihedral angles match. For the classification of elementary polytopes, the sections of
  $P$ and $P^*$ are therefore the basic cuts. Balanced cuts by other slices decompose the pyramids in $Irr$ further (@p3-prop-balanced-pyr), but not $hyp$ and $hyp^*$ (@p3-prop-no-balanced).
] <p3-rem-basic-cuts>

== The $g_2$ of standard constructions <p3-sec-constructions>

#proposition[
  Let $K$ be a $3$-polytope and $R$ a face of $K$. The values of $g_2$ for the following
  $4$-polytopes are those of @p3-tab-constructions.
] <p3-prop-constructions>

#figure(
  table(
    columns: 3,
    align: (left, left, left),
    inset: 4pt,
    table.header[construction][$g_2$][elementary if and only if],
    [pyramid $pyr(K)$], [$0$], [always; $lev = f_1(K) - 6$],
    [prism $K times Delta_1$], [$f_2(K) - 4$], [$K$ is a tetrahedron],
    [bipyramid over $K$], [$f_0(K) - 4$], [$K$ is a tetrahedron],
    [product of a $k$-gon and an $l$-gon], [$(k - 3)(l - 3) + 1$], [never],
    [free sum of a $k$-gon and an $l$-gon], [$(k - 3)(l - 3) + 1$], [never],
    [wedge of $K$ over $R$], [number of faces of $K$ disjoint from $R$], [every face of $K$ meets $R$],
    [polar of the wedge of $K^*$ over the face dual to a vertex $u$ of $K$], [number of vertices of $K$ that share no face with $u$], [every vertex of $K$ shares a face with $u$],
    [stacking a facet $F$ of $P$], [$g_2(P) + f_0(F) - 4$], [$P$ is, and $F$ is a tetrahedron],
    [truncating a vertex $v$ of $P$ that lies in $n$ facets], [$g_2(P) + n - 4$], [$P$ is, and $v$ is simple],
    [$2$-fold pyramid over a $k$-gon], [$0$], [always],
  ),
  caption: [The $g_2$ of standard constructions of $4$-polytopes (@p3-prop-constructions).],
) <p3-tab-constructions>

#proof[
  We compute $(f_0, f_3, f_(03))$ in each case and use $f_1(K) = f_0(K) + f_2(K) - 2$.
  _Pyramid:_ $f_(03) = f_0(K) + sum_(R') (f_0(R') + 1)$, the sum over the faces $R'$ of $K$, so
  the numbers are $(f_0(K) + 1, f_2(K) + 1, f_0(K) + 2 f_1(K) + f_2(K))$; so
  $g_2 = 2 f_1(K) - 2 f_0(K) - 2 f_2(K) + 4 = 0$ and
  $lev = f_0(K) + f_2(K) + 2 - 10 = f_1(K) - 6$.
  _Prism:_ $(2 f_0(K), f_2(K) + 2, 2 f_0(K) + 4 f_1(K))$; so
  $g_2 = 4 f_1(K) - 4 f_0(K) - 3 f_2(K) + 4 = f_2(K) - 4$. _Bipyramid:_ it is the polar of the
  prism over $K^*$.
  _Product:_ $(k l, k + l, 4 k l)$; so $g_2 = k l - 3(k + l) + 10$. _Free sum:_ the polar of
  the product. _Wedge:_ the vertices of $R$ stay single and the others are doubled, so
  $f_0 = 2 f_0(K) - k$ with $k = f_0(R)$. The facets are the two copies of $K$ and, for each
  face $R' != R$, the wedge of $R'$ over $R' inter R$, which is the prism over $R'$ if
  $R' inter R = emptyset$. Indeed, the wedge is ${(vb(x), t) : vb(x) in K, 0 <= t <= ell(vb(x))}$ for an affine function $ell$ that is $0$ on $R$ and positive on $K without R$. The two copies are given by $t = 0$ and $t = ell$, and the other facets lie over the facets of $K$; over $R$ the set is only $2$-dimensional. The facet over $R'$ has $2 f_0(R') - abs(R' inter R)$ vertices, where
  $abs(R' inter R)$ is the number of common vertices. So $f_3 = f_2(K) + 1$ and
  $ f_(03) &= 2 f_0(K) + sum_(R' != R) (2 f_0(R') - abs(R' inter R)) \
      &= 2 f_0(K) + 2(2 f_1(K) - k) - sum_(R' != R) abs(R' inter R) , $
  and
  $ g_2 &= 4 f_1(K) - 4 f_0(K) - 3 f_2(K) + k + 7 - sum_(R' != R) abs(R' inter R)
      = k + sum_(R' != R) (1 - abs(R' inter R)) \
      &= k - (#[number of faces that share an edge with $R$]) + (#[number of faces disjoint from $R$]), $
  which is the number of faces disjoint from $R$, because $abs(R' inter R) in {0, 1, 2}$ and
  exactly $k$ faces share an edge with $R$. As checks: the tetrahedron gives the simplex,
  with $g_2 = 0$, and the cube over a square gives the product of a triangle and a square,
  with $g_2 = 1$. The polar row is the wedge row for $K^*$, since two faces of $K^*$ meet if
  and only if the corresponding vertices of $K$ share a face. _Stacking:_ the facet $F$ is replaced by
  the pyramids over its $2$-faces. So $f_0$, $f_3$ and $f_(03)$ grow by $1$, $f_2(F) - 1$ and
  $2 f_1(F) + f_2(F) - f_0(F)$, and $g_2$ grows by $2 f_1(F) - 2 f_2(F) - f_0(F) = f_0(F) - 4$.
  _Truncating_ is the polar operation. The
  $2$-fold pyramid is a pyramid.
]

So among prisms, bipyramids, products and free sums only the prism over the tetrahedron
and its polar, the bipyramid over the tetrahedron, are elementary. Both have reducing
sections: the prism has simple vertices with $q = 1$, and the bipyramid is the connected sum
of two simplices. The sources of elementary polytopes among the standard constructions are
pyramids, wedges over a face that meets all faces, and their polars. For example, the wedge
of a pyramid over its base is the $2$-fold pyramid over the base polygon, and the wedge of
the triangular prism over a square is the prism over the tetrahedron, with
$(f_0, f_3) = (8, 6)$.

== Missing triangles that lie in no facet <p3-sec-observations>

A _missing triangle_ is a set of three pairwise adjacent vertices that is not the vertex set of a $2$-face. In an elementary $4$-polytope every missing triangle lies in a facet; this is a theorem of Adiprasito, Burens and Nevo [ABN18] (see @p2-cor-triangles). For $g_2 >= 1$ it can fail. The smallest example is the free sum of two triangles, the cyclic $4$-polytope with six vertices, with $g_2 = 1$: it is simplicial,
all pairs of vertices are adjacent, and the vertex sets of the two triangles are in no facet.

The number of these triangles is not bounded by a linear function of $g_2$. The cyclic
$4$-polytope with $n >= 6$ vertices is simplicial and $2$-neighbourly, with $f_2 = n (n - 3)$ and $f_1 = binom(n, 2)$. All triples of vertices are pairwise adjacent, and a triple in
a facet of a simplicial polytope is a $2$-face. So it has $binom(n, 3) - n(n - 3)$ missing triangles, all of them in no facet, while $g_2 = f_1 - 4 n + 10 = (n^2 - 9n + 20) \/ 2$ is only quadratic in $n$. For $n = 7$ these are seven triangles, and $g_2 = 3$.

#question[
  Is the number of missing triangles of a $4$-polytope that lie in no facet bounded by a
  function of $g_2$? More generally, is there a quantitative form of @p2-thm-cores-elem for
  $g_2 >= 1$, in the spirit of [ABN18, Thm 1.4]?
] <p3-que-missing-triangles>

== Which moves and sections are needed <p3-sec-questions>

Every elementary $4$-polytope is reduced to the simplex by removal moves (@p2-thm-reduction). We do not know which moves can be avoided. A _kind_ of move is its type, I or II, with its number $q$, written I0, ..., I4, II0, ..., II4.

#computation(name: [kinds of moves; `levels.cpp`])[
  We say that a set of kinds is sufficient up to the level $lev_0$ if all elementary types of level at most $lev_0$ are reduced to the simplex by removal moves of these kinds.
  + For each $lev_0 in {6, ..., 11}$ the minimal sufficient sets are the same four sets:
    {I0, I1, I2, II0, II1}, {I0, I1, II0, II1, II2}, {I0, I1, I2, I3, I4, II0} and
    {I0, II0, II1, II2, II3, II4}. So up to level $11$ moves with $q >= 3$ are never needed, but flips of both types are.
  + Up to level $9$ there are $2176$ types. With moves of type I alone $2110$ of them are reduced, and with moves with $q >= 1$ alone $2172$, the simplex counted; the missing four are the
    pyramids of @p3-cor-nineteen. Up to level $11$ there are $41559$ types, and the numbers are $39854$ and $41548$.
] <p3-comp-generation>

#question[
  Is every elementary $4$-polytope reduced to the simplex by removal moves
  of the kinds I0, I1, I2, II0, II1? This is stronger than @p2-thm-reduction, whose proof does not control the kinds that are used.
] <p3-que-kinds>

The next question is about the other end, the moves with large $q$.

#question[
  Let $P$ be an elementary $4$-polytope of level at least $5$ with a removal move with $q >= 2$. Does $P$ or $P^*$ have a proper section?
] <p3-que-prime>

Up to level $13$ the answer is yes, by the enumeration of @p3-comp-section-prime (1): no section-prime type of the levels $5$ to $13$ has a removal move with $q >= 2$. The level must be at least $5$, because of the pyramids of levels $2$ and $3$ and of 7-4.

One could also ask whether a type with only flips that is not a pyramid lacks simple vertices or tetrahedral facets, as $hyp$ and $hyp^*$ do. This is false: the type of level $12$ with $(f_0, f_3) = (11, 11)$ in @p3-comp-hypersimplex (2) has four simple vertices and four tetrahedral facets.
