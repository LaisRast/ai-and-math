#import "../preamble.typ": *
#import "../figures/dimension-4.typ": fig-two-polytopes, fig-two-sheets, fig-polytope-K

#set enum(numbering: "(a)")

= Dimension 4: realization spaces that are not manifolds, and not pure <sec-nonmfd>

The realization space of a $3$-polytope is a smooth manifold [RSZ20, Cor. 4.10], and so
is the realization space of every $4$-polytope with at most $8$ vertices
[RSZ20, Thm 5.5]. Mnëv's universality theorem [Mnë88] implies that centered realization
spaces are not smoothly embedded manifolds in general (see [RSZ20, §1]), and for the
$24$-cell this is proved at the regular realization in [RSZ20, Thm 5.10]. Whether the
realization space of the $24$-cell is a topological manifold, and whether it is pure, is
left open there [RSZ20, end of §1]. We know of no explicit $4$-polytope in the literature
whose realization space is shown not to be a topological manifold, or not to be pure. For realization spaces of $bb(C)$-realizable matroids of rank $3$ the corresponding threshold is known:
they are smooth over $bb(C)$ up to $11$ elements, and singular ones exist from $12$
elements on [CL25, Thms 1.1, 1.2].

A space is a _topological manifold at_ a point $x$ if $x$ has a neighbourhood
homeomorphic to an open subset of some $bb(R)^k$. It is _pure_ if all its points have the
same local dimension. All the examples of this section are bipyramids over
$3$-polytopes, and the mechanism is the same in all of them.

#theorem(name: "ten vertices")[
  Let
  $ G = conv{(plus.minus 1, plus.minus 1, 0), (plus.minus 1, 0, 1), (0, plus.minus 1, -1)} subset bb(R)^3 $
  and $P = bipyr(G)$, of type $cal(P)$. The polytope $G$ is a gyrobifastigium: two triangular prisms, with
  vertex sets ${vb(q)_1, ..., vb(q)_4, vb(s)_+, vb(s)_-}$ and ${vb(q)_1, ..., vb(q)_4, vb(t)_+, vb(t)_-}$, glued along the
  square $vb(q)_1 vb(q)_2 vb(q)_3 vb(q)_4$ with a quarter turn (@fig-nm-gyro, left); the square is not a face.
  $P$ is a $4$-polytope with $f(cal(P)) = (10, 30, 36, 16)$ and $NG(cal(P)) = 32$.
  + In every realization of $cal(P)$ the six vertices of each prism lie in a $3$-flat, and
    either these two $3$-flats coincide, or $vb(q)_1, ..., vb(q)_4$ lie in a $2$-flat.
  + Let $vb(x)_0$ be the realization with base $G times {0}$ and apexes $plus.minus vb(e)_4$. In a
    neighbourhood of $vb(x)_0$ we have $R0(cal(P)) = F union B$, where $F$ (the eight vertices
    of $G$ lie in a hyperplane) and $B$ (the vertices $vb(q)_1, ..., vb(q)_4$ lie in a $2$-flat) are
    smooth submanifolds of $bb(R)^104$ of dimension $32$, closed in $R0(cal(P))$, and
    $F inter B$ is a smooth submanifold of dimension $31$.
  + $J$ has full rank at the points of $F union B$ outside $F inter B$ and corank $1$ at
    the points of $F inter B$.
  Hence $R0(cal(P))$ is not a topological manifold at $vb(x)_0$, although it is of pure
  dimension $NG(cal(P))$ near $vb(x)_0$.
] <thm-nonmfd>

The proof is in @sec-nm-proofs. It gives more: with $F$ and $B$ defined by the two
conditions on all of $R0(cal(P))$, we have $R0(cal(P)) = F union B$ by (a), statement (b) holds near
every point of $F inter B$, and (c) holds at every realization (@prop-nm-hinge). A realization in $B$ far from $F$, with the two prisms in
orthogonal $3$-flats, is given in @sec-nm-data.

#theorem(name: "nine vertices")[
  Let $cal(P)$ be a $4$-polytope with at most $9$ vertices, or with at most $9$ facets.
  Then $R0(cal(P))$ is a smooth manifold, and $corank J$ is the same at all realizations.
  Among the types with at most $9$ vertices, all but $126$ ($3$ with $8$ and $123$ with $9$
  vertices) are flag-peelable, so $corank J = 0$ and $dim R0(cal(P)) = NG(cal(P))$; for the
  $126$ types $corank J = 1$ and $dim R0(cal(P)) = NG(cal(P)) + 1$. The types with at most
  $9$ facets are the polars of these. In particular $R0(cal(P))$ is pure, and $10$ is the
  smallest number of vertices of a $4$-polytope whose realization space is not a
  topological manifold.
] <thm-nm-nine>

The proof (@sec-nm-nine) uses computations. It rests on the enumerations
of the $4$-polytopes with $8$ vertices by Altshuler and Steinberg [AS85] and with $9$ vertices
by Firsching [Fir20] and on three exact computations with
these lists. For at most $8$ vertices the smoothness and the dimensions are
[RSZ20, Thm 5.5].

#theorem(name: "not pure")[
  Let $m >= 4$ and let $cal(T)_m$ be the $3$-polytope obtained by gluing two wedges over
  an $m$-gon along the $m$-gon, with the same foot edge (@fig-nm-gyro, right; the faces are listed in
  @eq-nm-tm). It has $3m - 4$ vertices, $5m - 6$ edges and $2m$ faces; the $m$ vertices of
  the gluing polygon form the _belt_, which is not a face. (Here $m$ is the number of vertices of the
  polygon and not, as in @sec-prelim, the number of facets.) Then $cal(D)_m = bipyr(cal(T)_m)$ is
  a $4$-polytope with
  $ f(cal(D)_m) = (3m - 2, thick 11m - 14, thick 12m - 12, thick 4m), quad f_(0,3) = 24m - 24, quad
    NG(cal(D)_m) = 4m + 16. $
  + In every realization of $cal(D)_m$ either the $3m - 4$ vertices of $cal(T)_m$ lie in a
    hyperplane, or the $m$ belt vertices lie in a $2$-flat.
  + There are realizations $vb(x)_0$ in which both happen. In a neighbourhood of such an
    $vb(x)_0$ we have $R0(cal(D)_m) = F union B$, where $F$ (the vertices of $cal(T)_m$ lie in a
    hyperplane) and $B$ (the belt lies in a $2$-flat) are smooth submanifolds, closed in
    $R0(cal(D)_m)$, of dimensions
    $ dim F = 5m + 12 = NG(cal(D)_m) + (m - 4), quad dim B = 4m + 16 = NG(cal(D)_m), $
    and $F inter B$ is a smooth submanifold of dimension $4m + 15$.
  + $J$ has full rank at the points of $B without F$, corank $m - 4$ at the points of
    $F without B$ and corank $m - 3$ at the points of $F inter B$.
  Hence $R0(cal(D)_m)$ is not a topological manifold at $vb(x)_0$, and for $m >= 5$ it is not
  pure: every neighbourhood of $vb(x)_0$ contains non-empty open subsets of $R0(cal(D)_m)$ that
  are smooth manifolds of dimension $4m + 16$, and others of dimension $5m + 12$. The
  smallest case, $cal(D)_5$, has $13$ vertices and $20$ facets, and the two dimensions are
  $36$ and $37$.
] <thm-nm-nonpure>

The proof is in @sec-nm-proofs. As for @thm-nonmfd, (b) holds near every point of
$F inter B$ and (c) at every realization. The polytope $cal(T)_4$ consists of two triangular prisms
glued along a quadrilateral face, edge to edge, so $cal(D)_4$ is a second polytope with
$f = (10, 30, 36, 16)$ whose realization space is not a manifold. A third one, and no
fourth among the bipyramids over $3$-polytopes with $f = (8, 14, 8)$, is found in
@prop-nm-eight. By polarity the theorems hold for the prisms over the polar $3$-polytopes;
the prism polar to $cal(D)_5$ has $20$ vertices and $13$ facets.

#figure(
  fig-two-polytopes,
  caption: [Left: the gyrobifastigium $G$ of @thm-nonmfd, with
    $vb(q)_1, ..., vb(q)_4 = (1,1,0), (-1,1,0), (-1,-1,0), (1,-1,0)$, $vb(s)_(plus.minus) = (plus.minus 1, 0, 1)$,
    $vb(t)_(plus.minus) = (0, plus.minus 1, -1)$. Right: the polytope $T_5$ with the coordinates of
    @eq-nm-t5. In both, the faces of the upper cap are dark gray and those of the lower cap
    light gray. The red polygon (the square $vb(q)_1 ... vb(q)_4$, the pentagon $vb(p)_0 ... vb(p)_4$) is not a
    face; its vertices are all that the two caps have in common. They form the belt, about which the
    two caps can be bent.],
) <fig-nm-gyro>

*Idea.* Let $P$ be a realization of $bipyr(G)$ with apexes $vb(a)^+, vb(a)^-$. For every face
(that is, $2$-face) $Q$ of $G$ the pyramids $vb(a)^+ ast Q$ and $vb(a)^- ast Q$, where
$vb(a) ast Q = conv(Q union {vb(a)})$, are facets of $P$, and they intersect
in $Q$. So _every face of $G$ is a $2$-face of $P$ and its vertices lie in a $2$-flat_,
although nothing forces the eight vertices of $G$ into a hyperplane. The two
quadrilaterals of the upper prism lie in two different $2$-flats that share the line
$vb(s)_+ vb(s)_-$; two such $2$-flats span a $3$-flat $A$, which contains all six vertices of the
prism. In the same way the lower prism lies in a $3$-flat $A'$. The two prisms share the
four points $vb(q)_1, ..., vb(q)_4$. If these four points
are not coplanar, they span a $3$-flat, so $A = A'$ and the base is flat. If they are
coplanar, $A$ and $A'$ only have to share the plane of the square, and the lower prism can
be rotated about this plane out of $A$: the square is a hinge (@fig-nm-hinge).

So near $vb(x)_0$ there are two families of realizations. In the flat family $F$ the points
$vb(q)_1, ..., vb(q)_4$ are arbitrary; in the bent family $B$ they are coplanar, which is one
condition, and there is one new parameter, the angle between $A$ and $A'$. Both families
have dimension $32$, and they intersect in the flat realizations with a planar square:
locally the realization space looks like two hyperplanes of $bb(R)^33$ that cross. In
$cal(T)_m$ the two prisms are replaced by two caps with $m$ common
vertices. Coplanarity of $m$ points is $m - 3$ conditions, while the hinge still has one
parameter, so the two families have dimensions that differ by $m - 4$.

#figure(
  fig-two-sheets,
  caption: [The hinge, one dimension lower: the plates stand for the $3$-flats $A$, $A'$ of
    the two prisms, the red points for $vb(q)_1, ..., vb(q)_4$. (a) The red points are in general
    position; then $A' = A$. (b) The red points lie on a line (in $bb(R)^4$: in a $2$-flat);
    then $A'$ can turn about it. (c) The realization space near $vb(x)_0$: the flat realizations
    $F$ and the bent ones $B$ are two smooth sheets that cross along the flat realizations
    with planar square (red).],
) <fig-nm-hinge>

== Bipyramids and liftings <sec-nm-lift>

Let $cal(T)$ be a combinatorial type of $3$-polytopes with $n$ vertices, $e$ edges and
$f_2$ faces (for $3$-polytopes, _face_ means $2$-face), and $cal(P) = bipyr(cal(T))$. So in
@sec-nm-lift to @sec-nm-eight the letters $n$, $e$, $f_2$ belong to $cal(T)$, and $cal(P)$ has $n + 2$ vertices. The vertices of $cal(P)$ are those of $cal(T)$
and two apexes; its facets are the pyramids $vb(a)^+ ast Q$ and $vb(a)^- ast Q$ over the faces
$Q$ of $cal(T)$. Each edge of $cal(T)$ lies in two faces, so $f_(0,3)(cal(P)) = 4e + 2f_2$,
and with Euler's formula
$ NG(cal(P)) = 4(n + 2 + 2 f_2) - 4e - 2 f_2 = 2 f_2 + 16. $ <eq-nm-ng>
We write $vb(w) = (vb(w)_1, ..., vb(w)_n, vb(a)^+, vb(a)^-) in (bb(R)^4)^(n+2)$ for the vertices of a
realization of $cal(P)$. We use three general facts.

*(O1)* _Faces stay planar._ In a realization of $cal(P)$ the vertices of a face $Q$ of
$cal(T)$ lie in the $2$-flat $A_Q$ in which the hyperplanes of $vb(a)^+ ast Q$ and
$vb(a)^- ast Q$ meet, and $P inter A_Q$ is the $2$-face $Q$ of $P$. So different faces have
different $2$-flats, and no three vertices are collinear.

*(O2)* _Vertices suffice._ Every facet has $4$ linearly independent vertices, so on
$R0(cal(P))$ the facet vectors $vb(b)_j$ are smooth functions of $vb(w)$. Conversely, if $vb(x) = (vb(w), vb(b))$
is a realization and $vb(w)'$ is close to $vb(w)$ and such that for every facet the points $vb(w)'_i$,
$i in F_j$, lie in a hyperplane, then $vb(w)'$ is the vertex set of a realization: the facet
vectors $vb(b)'$ of these hyperplanes satisfy the incidence equations and, by continuity, the
strict inequalities (@prop-rzero-pre). So near $vb(x)$ the projection $(vb(w), vb(b)) |-> vb(w)$ identifies
$R0(cal(P))$ with the set of such configurations, by a map with a smooth inverse. We use
this for $cal(P)$ and for $cal(T)$, and write $cal(V)(cal(T)) subset (bb(R)^3)^n$ for the set of
vertex configurations $vb(y) = (vb(y)_1, ..., vb(y)_n)$ of realizations of $cal(T)$ (the origin need not
be an interior point). By [RSZ20, Cor. 4.10] and its proof, $cal(V)(cal(T))$ is a smooth
manifold of dimension $e + 6$, and the Jacobian of the incidence equations of $cal(T)$ has
full rank at every realization.

*(O3)* _First order._ Let $bb(D) = bb(R)[epsilon] \/ (epsilon^2)$. A vector $(dot(vb(w)), dot(vb(b)))$
lies in $ker J_x$ if and only if
$(vb(w)_i + epsilon dot(vb(w))_i) dot (vb(b)_j + epsilon dot(vb(b))_j) = 1$ in $bb(D)$ for all incidences,
that is, if for every facet the points $vb(w)_i + epsilon dot(vb(w))_i$ lie in a hyperplane over
$bb(D)$. By (O2) $dot(vb(b))$ is determined by $dot(vb(w))$. So $ker J_x$ is isomorphic to the space
of all $dot(vb(w))$ with this property; we call $vb(w) + epsilon dot(vb(w))$ a _first-order
realization_. An element of $bb(D)$ is invertible if its reduction modulo $epsilon$ is not
zero. Therefore the usual statements about flats in general position (a unique plane
through three non-collinear points; two planes that meet in a line span a $3$-flat) hold
over $bb(D)$, with the same proofs, if the general position holds modulo $epsilon$. For $cal(T)$, full rank of the Jacobian means that the
tangent space of $cal(V)(cal(T))$ at $vb(y)$ consists of the $dot(vb(y))$ for which $vb(y) + epsilon dot(vb(y))$
is a first-order realization.

For $vb(y) in cal(V)(cal(T))$ let
$ Lambda(vb(y)) = {z in bb(R)^n : "for every face" Q "there is an affine" sigma_Q: bb(R)^3 -> bb(R)
  "with" z_i = sigma_Q (vb(y)_i), thick i in Q}, $
the space of _liftings_ of $vb(y)$: these are the heights $z$ for which the lifted points
$(vb(y)_i, z_i) in bb(R)^4$ of every face still lie in a $2$-flat. It contains the
$4$-dimensional space $Aff(vb(y)) = {(alpha(vb(y)_i))_i : alpha "affine"}$ of _flat_ liftings. Let
$ cal(E)(cal(T)) = {(vb(y), z) : vb(y) in cal(V)(cal(T)), thick z in Lambda(vb(y))}. $
The first-order points of $cal(E)(cal(T))$ at $(vb(y), z)$ are the pairs
$(vb(y) + epsilon dot(vb(y)), z + epsilon dot(z))$ such that $vb(y) + epsilon dot(vb(y))$ is a first-order
realization of $cal(T)$ and for every face $z_i + epsilon dot(z)_i = tilde(sigma)_Q (vb(y)_i + epsilon dot(vb(y))_i)$
with an affine function $tilde(sigma)_Q$ over $bb(D)$. The following lemma reduces all
questions about $R0(bipyr(cal(T)))$ to liftings of $3$-polytopes.

#lemma(name: "bipyramids")[
  Let $vb(x)^0$ be a realization of $cal(P) = bipyr(cal(T))$ and $Pi$ a hyperplane that
  separates the apex $vb(a)^+$ of $vb(x)^0$ from all other vertices; identify $Pi$ with $bb(R)^3$.
  For $vb(w)$ near the vertex set of $vb(x)^0$ define $vb(y)_i in Pi$ and $s_i > 0$ by
  $vb(w)_i = vb(a)^+ + (vb(y)_i - vb(a)^+) \/ s_i$. Then $Theta: vb(w) |-> (vb(a)^+, vb(y), s, vb(a)^-)$ is a diffeomorphism
  between open sets of $bb(R)^(4(n+2))$, and
  + $vb(w)$ is the vertex set of a realization of $cal(P)$ if and only if
    $(vb(y), s) in cal(E)(cal(T))$;
  + in this case $vb(w)_1, ..., vb(w)_n$ lie in a hyperplane if and only if $s in Aff(vb(y))$;
  + $vb(w) + epsilon dot(vb(w))$ is a first-order realization if and only if its image under
    $Theta$ is $(vb(a)^+ + epsilon dot(vb(a))^+, vb(a)^- + epsilon dot(vb(a))^-)$ together with a first-order point of
    $cal(E)(cal(T))$.
  So every realization of $cal(P)$ has a neighbourhood in $R0(cal(P))$ that is homeomorphic
  to an open subset of $cal(E)(cal(T)) times bb(R)^8$, and $dim ker J$ is $8$ plus the
  dimension of the space of first-order points of $cal(E)(cal(T))$ at the corresponding
  point.
] <lem-nm-chart>

#proof[
  Recall that the facets of a point of $R0(cal(P))$ are written as ${vb(u) : vb(b) dot vb(u) = 1}$. In
  the formula for $vb(w)_i$ the point $vb(a)^+$ is the apex of $vb(w)$, not that of $vb(x)^0$.
  The point $vb(y)_i$ is the intersection of $Pi$ with the line through $vb(a)^+$ and $vb(w)_i$, and
  $s_i$ is the ratio of $vb(y)_i - vb(a)^+$ and $vb(w)_i - vb(a)^+$; so $Theta$ is smooth with a smooth
  inverse. At $vb(x)^0$ the points $vb(y)_i$ are the vertices of the vertex figure of $vb(a)^+$, which
  is a realization of $cal(T)$ because the facets at $vb(a)^+$ are the pyramids $vb(a)^+ ast Q$.

  (a) Let $vb(w)$ be the vertex set of a realization near $vb(x)^0$ and $Q$ a face of $cal(T)$.
  Let $vb(b)^+$, $vb(b)^-$ be the normals of $vb(a)^+ ast Q$, $vb(a)^- ast Q$. For $i in Q$ we have
  $vb(b)^+ dot (vb(y)_i - vb(a)^+) = s_i thin vb(b)^+ dot (vb(w)_i - vb(a)^+) = 0$, so the $vb(y)_i$ lie in the plane in
  which the hyperplane of $vb(a)^+ ast Q$ meets $Pi$. Thus all faces of $vb(y)$ are planar, and
  $vb(y) in cal(V)(cal(T))$ by (O2). Further $kappa = 1 - vb(b)^- dot vb(a)^+ > 0$, since $vb(a)^+$ is not a
  vertex of $vb(a)^- ast Q$, and $vb(b)^- dot (vb(w)_i - vb(a)^+) = kappa$. Hence
  $s_i = vb(b)^- dot (vb(y)_i - vb(a)^+) \/ kappa$ for $i in Q$, an affine function of $vb(y)_i$: $s in Lambda(vb(y))$.

  Conversely let $(vb(y), s) in cal(E)(cal(T))$ be close to the image of $vb(x)^0$, and $Q$ a face
  with $s_i = sigma_Q (vb(y)_i)$. The points $vb(w)_i$, $i in Q$, lie in the hyperplane $H$ spanned
  by $vb(a)^+$ and the plane of $Q$ in $Pi$. Since $vb(a)^+ in.not Pi$, there is a linear form
  $ell$ on $bb(R)^4$ with $ell(vb(u) - vb(a)^+) = sigma_Q (vb(u))$ for all $vb(u) in Pi$. Then
  $ell(vb(w)_i - vb(a)^+) = sigma_Q (vb(y)_i) \/ s_i = 1$ for $i in Q$. So these $vb(w)_i$ lie in the
  intersection of $H$ with a hyperplane that does not contain $vb(a)^+$, a $2$-flat, and
  together with $vb(a)^-$ they lie in a hyperplane. By (O2), $vb(w)$ is the vertex set of a
  realization.

  (b) A hyperplane that contains $vb(w)_1, ..., vb(w)_n$ does not contain $vb(a)^+$: otherwise all
  vertices but $vb(a)^-$ would lie in it, and it would support a facet with $n + 1$ vertices,
  which $cal(P)$ does not have. So it is of the form ${vb(u) : ell(vb(u) - vb(a)^+) = 1}$, and then
  $s_i = ell(vb(y)_i - vb(a)^+)$ is the restriction of an affine function on $Pi$. The converse is
  the computation in (a) with one form $ell$ for all faces.

  (c) A first-order realization is defined by the hyperplane conditions alone, and so is a
  first-order point of $cal(E)(cal(T))$. The two directions of the proof of (a), without their
  last appeals to (O2), consist of identities between rational expressions in the
  coordinates, with denominators $s_i$, $kappa$ whose reductions modulo $epsilon$ do not vanish,
  and of spans and intersections of flats that are in general position modulo $epsilon$. By (O3)
  they hold over $bb(D)$, where a hyperplane over $bb(D)$ is the zero set of an affine form whose
  linear part is not zero modulo $epsilon$.
]

A realization of $cal(P)$ is _flat_ if the vertices of $cal(T)$ lie in a hyperplane, and
it lies _over_ $vb(y) in cal(V)(cal(T))$ if $vb(y)$ is its image in @lem-nm-chart. At a flat
realization over $vb(y)$ the first-order points of $cal(E)(cal(T))$ are the
$(vb(y) + epsilon dot(vb(y)), alpha(vb(y) + epsilon dot(vb(y))) + epsilon dot(z))$ with $dot(vb(y))$ tangent to
$cal(V)(cal(T))$ and $dot(z) in Lambda(vb(y))$. With @eq-nm-ng and Euler's formula this gives
$ dim ker J = e + 14 + dim Lambda(vb(y)) quad "and" quad corank J = dim Lambda(vb(y)) - 4 + (n - f_2). $ <eq-nm-flat>
Since $Lambda(vb(y))$ contains the space $Aff(vb(y))$ of dimension $4$, a flat realization of a
bipyramid over a $3$-polytope with more vertices than faces has at least $n - f_2$ independent
incidence stresses.

The next lemma is the rigidity of a prism from the idea paragraph, in general form
(compare the necessarily flat polytopes of [RSZ20, Def. 5.3]).

#definition[
  A set $C$ of vertices of $cal(T)$ is a _cap_ if there are faces $Q_1, ..., Q_r$ with
  $C = Q_1 union dots.c union Q_r$ (as vertex sets) such that $Q_1 inter Q_2$ is an edge and each
  $Q_k$ with $k >= 3$ has at least three vertices in $Q_1 union dots.c union Q_(k-1)$.
]

#lemma(name: "caps are rigid")[
  Let $C$ be a cap of $cal(T)$.
  + In every realization of $bipyr(cal(T))$ the vertices $vb(w)_i$, $i in C$, lie in a $3$-flat.
  + For $vb(y) in cal(V)(cal(T))$ and $z in Lambda(vb(y))$ there is a unique affine function
    $alpha$ on $bb(R)^3$ with $z_i = alpha(vb(y)_i)$ for all $i in C$. The same holds for first-order
    points of $cal(E)(cal(T))$, with a unique affine function over $bb(D)$.
] <lem-nm-cap>

#proof[
  (a) By (O1) the $2$-flats $A_(Q_1) != A_(Q_2)$ share the line through the common edge, so
  they span a $3$-flat $A$. For $k >= 3$ the $2$-flat $A_(Q_k)$ contains three non-collinear
  points of $A$, so it lies in $A$.
  (b) The planes of $Q_1$ and $Q_2$ in $bb(R)^3$ are different and meet in a line $L$, and
  $sigma_(Q_1) = sigma_(Q_2)$ at the two vertices on $L$, hence on $L$. Two affine functions
  on two such planes that agree on $L$ are the restrictions of exactly one affine
  function $alpha$ on $bb(R)^3$. For $k >= 3$ the functions $alpha$ and $sigma_(Q_k)$ agree at
  three non-collinear points of the plane of $Q_k$, hence on this plane. First order: (O3).
]

If the vertex set is the union of two caps with a common vertex, then by (a) their $3$-flats
coincide, or they are different $3$-flats with a common point; these meet in a $2$-flat, which
contains the common vertices. This will prove part (a) of
@thm-nonmfd and @thm-nm-nonpure.

#lemma(name: "two sheets")[
  Let $vb(y)^0 in cal(V)(cal(T))$, let $U$ be an open neighbourhood of $vb(y)^0$ in
  $cal(V)(cal(T))$, and let $Sigma subset U$ be a smooth submanifold
  of codimension $c >= 1$ that contains $vb(y)^0$ and is closed in $U$. Suppose that
  $Lambda(vb(y)) = Aff(vb(y))$ for $vb(y) in U without Sigma$, and
  $Lambda(vb(y)) = Aff(vb(y)) plus.o bb(R) lambda_y$ for $vb(y) in Sigma$, with $lambda_y$ depending
  smoothly on $vb(y) in Sigma$. Let $vb(x)^0$ be a flat realization of $cal(P) = bipyr(cal(T))$ over
  $vb(y)^0$. Then in a neighbourhood of $vb(x)^0$ we have $R0(cal(P)) = F union B$, where $F$ is
  the set of flat realizations and $B$ the set of realizations over $Sigma$; these are
  smooth submanifolds, closed in $R0(cal(P))$, with
  $ dim F = e + 18, quad dim B = e + 19 - c, quad dim (F inter B) = e + 18 - c, $
  and $R0(cal(P))$ is not a topological manifold at $vb(x)^0$.
] <lem-nm-sheets>

#proof[
  By @lem-nm-chart it suffices to describe $cal(E)(cal(T))$ near $(vb(y)^0, s^0)$,
  $s^0 in Aff(vb(y)^0)$. It is the union of
  $F_0 = {(vb(y), alpha(vb(y))) : vb(y) in cal(V)(cal(T)), alpha "affine"}$ and
  $B_0 = {(vb(y), alpha(vb(y)) + beta lambda_y) : vb(y) in Sigma, alpha "affine", beta in bb(R)}$. Both are
  images of smooth embeddings (of $cal(V)(cal(T)) times bb(R)^4$ and of
  $Sigma times bb(R)^4 times bb(R)$), of dimensions $e + 10$ and $e + 11 - c$; they are closed
  in $cal(E)(cal(T))$, being given by $s in Aff(vb(y))$ and by $vb(y) in Sigma$; and
  $F_0 inter B_0 = {beta = 0}$ has dimension $e + 10 - c$. Adding $8$ gives the dimensions.

  The sets $F without B$ and $B without F$ are open in $R0(cal(P))$, and $vb(x)^0$ is a limit
  of points of both ($c >= 1$; $beta != 0$). Suppose that a neighbourhood $N$ of $vb(x)^0$ in
  $R0(cal(P))$ is homeomorphic to an open subset of $bb(R)^k$. Then $k = e + 18$, because
  $N$ contains a non-empty open subset of the $(e+18)$-manifold $F$. By invariance of
  domain the $(e+18)$-manifold $F inter N$ is open in $N$. This contradicts the fact that
  $vb(x)^0 in F$ is a limit of points of $B without F$.
]

#proposition(name: "the hinge")[
  Suppose that the vertex set of $cal(T)$ is the union of two caps $C$, $C'$, that every
  face has all its vertices in $C$ or all in $C'$, and that the _belt_ $W = C inter C'$ has
  $k >= 4$ elements. Let $vb(y) in cal(V)(cal(T))$.
  + If the belt points $vb(y)_i$, $i in W$, are not coplanar, then $Lambda(vb(y)) = Aff(vb(y))$. If they
    lie in a plane with equation $g_y = 0$, then $Lambda(vb(y)) = Aff(vb(y)) plus.o bb(R) lambda_y$,
    where $lambda_y$ is $g_y (vb(y)_i)$ at the vertices $i in C' without W$ and $0$ at the
    vertices of $C$.
  + Suppose that $vb(y) |-> (vb(y)_i)_(i in W)$ is a submersion from $cal(V)(cal(T))$ to
    $(bb(R)^3)^k$, and let $Sigma$ be the set of all $vb(y)$ with coplanar belt points. Then
    @lem-nm-sheets applies at every $vb(y)^0 in Sigma$, with $Sigma$ replaced by its
    intersection with a neighbourhood of $vb(y)^0$, and with $c = k - 3$, and $B$ is the set of
    realizations in which the belt vertices $vb(w)_i$, $i in W$, lie in a $2$-flat.
  + In the situation of (b), $dim ker J$ is $e + 18$ at the points of $F without B$,
    $e + 19$ at the points of $F inter B$, and $e + 22 - k = dim B$ at the points of
    $B without F$.
] <prop-nm-hinge>

#proof[
  (a) By @lem-nm-cap (b), $z in Lambda(vb(y))$ if and only if $z = alpha(vb(y))$ on $C$ and
  $z = alpha'(vb(y))$ on $C'$ for affine functions $alpha, alpha'$ that agree at the belt
  points; here we use that every face lies in $C$ or in $C'$. If the belt points are not
  coplanar, then $alpha' = alpha$. If they span the plane $g_y = 0$, then
  $alpha' = alpha + beta g_y$. The lifting $lambda_y$ is not flat, since $C$ is not
  contained in a plane and $C'$ is not contained in the plane of the belt.

  (b) The $k$-tuples of points of $bb(R)^3$ that span a plane form a smooth submanifold of
  $(bb(R)^3)^k$ of dimension $2k + 3$, so its preimage $Sigma$ is a closed smooth
  submanifold of codimension $k - 3$; normalize $g_y$ to have a unit normal, whose sign we fix
  continuously on a neighbourhood of the point under consideration (all statements are local), so
  that $g_y$ and $lambda_y$ depend smoothly on $vb(y) in Sigma$. If the belt
  vertices of a realization lie in a $2$-flat, their projections $vb(y)_i$ from $vb(a)^+$ are
  coplanar. Conversely, if the $vb(y)_i$, $i in W$, lie in a plane $E subset Pi$, then the $vb(w)_i$,
  $i in W$, lie in the $3$-flat spanned by $vb(a)^+$ and $E$, and by @lem-nm-cap (b) and the
  computation in the proof of @lem-nm-chart also in a hyperplane that does not contain
  $vb(a)^+$; so they lie in a $2$-flat.

  (c) By @lem-nm-chart (c) we have to count the first-order points
  $(vb(y) + epsilon dot(vb(y)), s + epsilon dot(s))$ of $cal(E)(cal(T))$ at a point with
  $s = alpha(vb(y))$ on $C$ and $s = alpha(vb(y)) + beta g_y (vb(y))$ on $C'$. By @lem-nm-cap (b) they are
  given by a tangent vector $dot(vb(y))$ of $cal(V)(cal(T))$ and affine functions
  $alpha + epsilon dot(alpha)$, $alpha + beta g_y + epsilon dot(alpha)'$ over $bb(D)$ that agree at
  the points $vb(y)_i + epsilon dot(vb(y))_i$, $i in W$. With $dot(gamma) = dot(alpha)' - dot(alpha)$ this
  condition is
  $ dot(gamma)(vb(y)_i) + beta thin dif g_y (dot(vb(y))_i) = 0 quad "for all" i in W. $ <eq-nm-first>
  If $beta != 0$, then @eq-nm-first says that the belt points stay coplanar to first order,
  that is, $dot(vb(y))$ is tangent to $Sigma$ (here we use the submersion), and it determines
  $dot(gamma)$ up to a multiple of $g_y$: the dimension is $dim Sigma + 4 + 1$, and with the
  apexes $e + 22 - k$. If $beta = 0$ and the belt points are not coplanar, then
  $dot(gamma) = 0$: dimension $(e + 6) + 4 + 8$. If $beta = 0$ and the belt points are
  coplanar, then $dot(gamma)$ is a multiple of $g_y$: dimension $e + 19$.
]

== Proofs of @thm-nonmfd and @thm-nm-nonpure <sec-nm-proofs>

#proof(title: [Proof of @thm-nonmfd])[
  The inequalities $plus.minus y_2 + y_3 <= 1$, $plus.minus y_1 <= 1$,
  $plus.minus y_1 - y_3 <= 1$, $plus.minus y_2 <= 1$ hold at the eight points, with equality
  at $4, 3, 4, 3$ of them. Every edge of the eight polygons cut out lies in exactly two of
  them, so they form a closed surface in the boundary of $G$, and $G$ has exactly the faces
  $ vb(q)_1 vb(q)_2 vb(s)_- vb(s)_+, quad vb(q)_3 vb(q)_4 vb(s)_+ vb(s)_-, quad vb(q)_1 vb(q)_4 vb(s)_+, quad vb(q)_2 vb(q)_3 vb(s)_-, quad
    vb(q)_1 vb(q)_4 vb(t)_- vb(t)_+, quad vb(q)_2 vb(q)_3 vb(t)_- vb(t)_+, quad vb(q)_1 vb(q)_2 vb(t)_+, quad vb(q)_3 vb(q)_4 vb(t)_-, $
  $e = 14$, and $NG = 32$ by @eq-nm-ng. The sets $C = {vb(q)_1, ..., vb(q)_4, vb(s)_+, vb(s)_-}$ and
  $C' = {vb(q)_1, ..., vb(q)_4, vb(t)_+, vb(t)_-}$ are caps (take the two quadrilaterals), every face lies in
  one of them, and $W = {vb(q)_1, ..., vb(q)_4}$. This gives (a), by @lem-nm-cap (a).

  The belt map is a submersion: let $cal(G)$ be the combinatorial type of $G$; given $vb(y) in cal(V)(cal(G))$ and points $vb(q)'_1, ..., vb(q)'_4$
  near $vb(q)_1, ..., vb(q)_4$, let $vb(s)'_+ = vb(s)_+$, let $vb(s)'_-$ be the point nearest to $vb(s)_-$ on the
  line in which the planes $vb(q)'_1 vb(q)'_2 vb(s)_+$ and $vb(q)'_3 vb(q)'_4 vb(s)_+$ meet, and define $vb(t)'_+, vb(t)'_-$
  in the same way with the planes $vb(q)'_1 vb(q)'_4 vb(t)_+$ and $vb(q)'_2 vb(q)'_3 vb(t)_+$. All faces are planar,
  so by (O2) this is a realization with the prescribed belt, depending smoothly on $vb(q)'$.
  Now (b) is @prop-nm-hinge (b) with $e = 14$, $k = 4$, and (c) is
  @prop-nm-hinge (c): $dim ker J = 32, 33, 32$. The statement on manifolds is part of
  @lem-nm-sheets.
]

*The polytopes $cal(T)_m$.* The vertices are $vb(p)_0, ..., vb(p)_(m-1)$ (the belt, indices modulo
$m$), $vb(s)_1, ..., vb(s)_(m-2)$ and $vb(t)_1, ..., vb(t)_(m-2)$. The faces are
$ U_0 = vb(p)_0 vb(p)_1 vb(s)_1, quad U_i = vb(p)_i vb(p)_(i+1) vb(s)_(i+1) vb(s)_i thick (1 <= i <= m - 3), \
  U_(m-2) = vb(p)_(m-2) vb(p)_(m-1) vb(s)_(m-2), quad U_(m-1) = vb(p)_(m-1) vb(p)_0 vb(s)_1 vb(s)_2 dots.c vb(s)_(m-2), $ <eq-nm-tm>
and $L_0, ..., L_(m-1)$, defined in the same way with $vb(t)$ in place of $vb(s)$: four triangles,
$2m - 6$ quadrilaterals and two $m$-gons. For $m = 5$ a realization is (@fig-nm-gyro)
$ vb(p)_0, ..., vb(p)_4 &= (2, -2, 0), (4, 0, 0), (0, 4, 0), (-4, 0, 0), (-2, -2, 0), \
  vb(s)_1, vb(s)_2, vb(s)_3 &= (2, 0, 2), (0, 1, 3), (-2, 0, 2), $ <eq-nm-t5>
and $vb(t)_i$ the mirror image of $vb(s)_i$ in the plane $y_3 = 0$. For $m = 4$ a realization is
$T_4 = conv{(0, plus.minus 1, plus.minus 2), (plus.minus 1, 0, plus.minus 1)}$, with belt
$(0, plus.minus 1, plus.minus 2)$. (The face lists of $G$, $T_5$, $T_4$ and of $K$ in
@sec-nm-eight were checked by an exact convex hull computation, `code/face_lists.py`.)

For general $m$ we construct a realization as follows. Let $M subset bb(R)^2$ be a convex
$m$-gon with vertices $vb(u)_0, ..., vb(u)_(m-1)$ and $vb(0)$ in its interior, $ell$ an affine
function that is positive on $M$ except on the edge $vb(u)_(m-1) vb(u)_0$, where it vanishes, and
$Y = {(vb(u), h) : vb(u) in M, 0 <= h <= ell(vb(u))}$ the wedge. The projective transformation
$tau(vb(u), h) = (vb(u), h) \/ (1 + h)$ fixes the plane $h = 0$ pointwise and maps the vertical side
planes of $Y$ to planes through the point $(0, 0, 1)$, which lies over the interior of $M$;
it maps the plane $h = ell(vb(u))$ to a plane through the foot edge. Let $Y^+ = tau(Y)$ and let
$Y^-$ be its mirror image. Every face plane of $Y^-$ other than $h = 0$ has
$M times [0, oo)$, and therefore $Y^+$, on its inner side, and meets $Y^+$ only in the edge
of $M$ that it contains. So $Y^+ union Y^-$ is the intersection of the $2m$ half-spaces of
the faces of $Y^+$ and $Y^-$ other than $M$: a convex polytope with the faces listed in @eq-nm-tm,
where $vb(p)_k = (vb(u)_k, 0)$ and $vb(s)_i = tau(vb(u)_i, ell(vb(u)_i))$. Its belt is planar.

#proof(title: [Proof of @thm-nm-nonpure])[
  The numbers: the edges are the $m$ belt edges, the edges $vb(p)_0 vb(s)_1$, $vb(p)_i vb(s)_i$
  ($1 <= i <= m - 2$), $vb(p)_(m-1) vb(s)_(m-2)$, $vb(s)_i vb(s)_(i+1)$ and the same with $vb(t)$, so
  $e = m + 2(2m - 3) = 5m - 6$; $f_2 = 2m$; $NG = 4m + 16$ by @eq-nm-ng; and
  $f(bipyr(cal(T))) = (n + 2, e + 2n, f_2 + 2e, 2 f_2)$.

  The set $C = {vb(p)_k} union {vb(s)_i}$ is a cap: $U_0$ and $U_1$ share the edge $vb(p)_1 vb(s)_1$; the face
  $U_(m-1)$ contains $vb(p)_0, vb(s)_1, vb(s)_2$ and adds $vb(p)_(m-1)$ and all $vb(s)_i$; then $U_i$ contains
  $vb(p)_i, vb(s)_i, vb(s)_(i+1)$ and adds $vb(p)_(i+1)$, for $i = 2, ..., m - 3$; and $U_(m-2)$ adds nothing.
  In the same way $C' = {vb(p)_k} union {vb(t)_i}$ is a cap; every face lies in $C$ or in $C'$, and
  the belt $W = {vb(p)_k}$ has $m$ elements. So (a) follows from @lem-nm-cap (a).

  The belt map is a submersion: given $vb(y) in cal(V)(cal(T)_m)$ and points $vb(p)'_k$ near $vb(p)_k$,
  let $U'_k$ be the plane through $vb(p)'_k$, $vb(p)'_(k+1)$ and one fixed further vertex of $U_k$ in
  $vb(y)$, and $vb(s)'_i = U'_(m-1) inter U'_(i-1) inter U'_i$. The vertex $vb(s)_i$ has degree $3$ and lies in
  the faces $U_(i-1), U_i, U_(m-1)$, so these three planes meet in one point near $vb(s)_i$, and
  every face has its vertices on its plane. The same is done for the $vb(t)_i$, and (O2) gives
  a realization with belt $vb(p)'$ that depends smoothly on $vb(p)'$.

  For $vb(x)_0$ take the realization of $cal(T)_m$ constructed above, in the hyperplane on
  which the fourth coordinate vanishes, and the apexes $plus.minus vb(e)_4$; the origin is an
  interior point of $M$, hence of this realization. Now (b) is @prop-nm-hinge (b) with
  $e = 5m - 6$ and $k = m$, and (c) is @prop-nm-hinge (c) together with $NG = 4m + 16$:
  $dim ker J$ is $5m + 12$, $5m + 13$, $4m + 16$ (on $F$ this is @eq-nm-flat with
  $n - f_2 = m - 4$). The sets $F without B$ and $B without F$
  are open in $R0(cal(D)_m)$, they are open subsets of the manifolds $F$ and $B$, and $vb(x)_0$
  is a limit of points of both.
]

== Bipyramids with ten vertices <sec-nm-eight>

There are $42$ combinatorial types of $3$-polytopes with $f = (8, 14, 8)$. Their
bipyramids have $f = (10, 30, 36, 16)$ and $NG = 32$. Besides $G$ and $cal(T)_4$ one more of
them behaves in the same way, by a mechanism that is not a hinge:
$ K = conv{(0, plus.minus 1, 2), (0, plus.minus 1, -1), (plus.minus 1, 0, 1), (plus.minus 1, 0, -2)}. $
Its faces are the four quadrilaterals in the planes $plus.minus y_1 plus.minus y_2 = 1$, the
triangles $(0, plus.minus 1, 2), (delta, 0, 1)$ and the triangles
$(plus.minus 1, 0, -2), (0, delta, -1)$, $delta = plus.minus 1$. So $K$ is a combinatorial cube in
which two opposite faces are subdivided by diagonals that cross (seen from above;
@fig-nm-k). With parallel diagonals one obtains $T_4$.

#figure(
  fig-polytope-K,
  caption: [The polytope $K$ of @lem-nm-ring. Left: $K$ with its four quadrilaterals (gray);
    the rungs (red) are the vertical edges. Right: the view from above, in which the
    quadrilaterals become the sides of a square and the rungs its corners; the upper diagonal
    is solid, the lower one dashed. The planes of $Q_1, ..., Q_4$ (here $plus.minus y_1 plus.minus y_2 = 1$) are vertical,
    so they share a point at infinity, and the rungs $r_2$, $r_4$ are parallel, hence coplanar.],
) <fig-nm-k>

#lemma(name: "four quadrilaterals in a ring")[
  Let $cal(T)$ have $8$ vertices and four quadrilateral faces $Q_1, Q_2, Q_3, Q_4$, all other
  faces being triangles, such that $Q_i$ and $Q_(i+1)$ (indices modulo $4$) share an edge
  $r_i$, the _rung_, and the four rungs are pairwise disjoint. Let $vb(y) in cal(V)(cal(T))$.
  Then $dim Lambda(vb(y)) = 5$ if the rungs $r_2$ and $r_4$ are coplanar, and
  $Lambda(vb(y)) = Aff(vb(y))$ otherwise. The rungs $r_2, r_4$ are coplanar if and only if the four
  planes of the quadrilaterals have a common point, possibly at infinity, and if and only
  if $r_1, r_3$ are coplanar. In this case $Lambda(vb(y)) = Aff(vb(y)) plus.o bb(R) lambda_y$,
  where $lambda_y$ is $g(vb(y)_i)$ at the two vertices of $r_2$, for an equation $g = 0$ of the
  plane of $Q_1$, and $0$ at the other six vertices.
] <lem-nm-ring>

#proof[
  Let $z in Lambda(vb(y))$. The faces $Q_4, Q_1$ form a cap, which contains the rungs
  $r_3, r_4, r_1$. After subtracting a flat lifting, $z = 0$ on these six vertices
  (@lem-nm-cap (b)), and $z$ is flat if and only if it vanishes also at the two vertices
  $i, i'$ of $r_2 = Q_2 inter Q_3$. On the plane of $Q_2$ the function $sigma_(Q_2)$ vanishes
  on the line of $r_1$, so it is a multiple $mu g$ of the equation $g$ of the plane of
  $Q_1$; in the same way $sigma_(Q_3) = nu h$ on the plane of $Q_3$, with $h = 0$ the plane of
  $Q_4$. The two must agree at $vb(y)_i$ and $vb(y)_(i')$. The numbers $g(vb(y)_i), g(vb(y)_(i')), h(vb(y)_i), h(vb(y)_(i'))$
  are not zero. So there is a solution $(mu, nu) != 0$ if and only if $g - c h$ vanishes at
  $vb(y)_i$ and $vb(y)_(i')$ for some $c != 0$, that is, if the line of $r_2$ lies in a plane through the
  line of $r_4 = Q_4 inter Q_1$; and then the solution is unique up to a factor. Two coplanar
  lines have a common point, possibly at infinity, and this point lies in all four planes;
  conversely a common point of the four planes lies on both lines. The condition on the
  planes is symmetric.
]

For $K$ as above the planes of the four quadrilaterals are parallel to the $y_3$-axis, so
they have a common point at infinity.

#proposition(name: "bipyramids over the 3-polytopes with 8 vertices and 8 faces")[
  Let $cal(T)$ be a $3$-polytope with $f = (8, 14, 8)$ and $cal(P) = bipyr(cal(T))$.
  + If $cal(T)$ is the type of $G$, $T_4$ or $K$, then $R0(cal(P))$ is not a topological
    manifold. Let $Sigma subset cal(V)(cal(T))$ be the set of realizations in which the
    common quadrilateral of the two prisms is planar (for $G$, $T_4$), respectively in which
    the planes of the four quadrilateral faces have a common point, possibly at infinity
    (for $K$). Then $Sigma$ is a smooth hypersurface, and near every flat realization over
    $Sigma$, $R0(cal(P))$ is the union of two smooth $32$-dimensional submanifolds (the flat
    realizations, and the realizations over $Sigma$) that meet in a $31$-dimensional one.
  + For $34$ of the other $39$ types $cal(P)$ is flag-peelable, so $R0(cal(P))$ is a smooth
    manifold of dimension $32$ and $J$ has full rank everywhere (@prop-tower-pre).
  + For the remaining $5$ types $R0(cal(P))$ is a smooth manifold of dimension $33$, and
    $corank J = 1$ at every realization.
] <prop-nm-eight>

The proof of (a) uses no computation. In (b) and (c) the following is computed, by a deterministic
enumeration (`code/bipyramids_8.py census`): the list of the $42$ types; that $34$
bipyramids are flag-peelable and the other $8$ of class $cal(C)_1$ (@sec-peel); and that each of
the $5$ types of (c) has one of the configurations (i), (ii) of the proof.

#proof(title: [Proof of @prop-nm-eight])[
  (a) For $G$ and $T_4$ this is contained in @thm-nonmfd and @thm-nm-nonpure and their
  proofs, which work at every point of $Sigma$. For $K$ let $Sigma$ be the zero set of the
  determinant $delta(vb(y))$ of the four endpoints of $r_2$ and $r_4$; by @lem-nm-ring it
  suffices to show that $delta$ is a submersion on $cal(V)(K)$; then @lem-nm-sheets
  applies with $c = 1$ and $e = 14$ (normalize $g$ in @lem-nm-ring to have a unit normal, with its sign fixed continuously near the point under consideration). Let $i$ be an endpoint of $r_4$; it lies in $Q_4$ and
  $Q_1$. Move $vb(y)_i$ to a nearby point $vb(y)'_i$, keep the other endpoint of $r_4$, both endpoints
  of $r_2$ and one endpoint of each of $r_1, r_3$, and move the second endpoint of $r_1$ to
  the nearest point of the line (through the first endpoint) in which the new plane of $Q_1$
  meets the old plane of $Q_2$; the same for $r_3$ with $Q_4$ and $Q_3$. All quadrilaterals
  stay planar, so by (O2) this is a realization depending smoothly on $vb(y)'_i$, and $delta$ is an affine function of
  $vb(y)'_i$ that is not constant, because the three fixed points are not collinear.

  (b) is @prop-tower-pre. (c) Here $corank J <= 1$ at every realization (@prop-tower-pre (3)),
  so $dim Lambda(vb(y)) <= 5$ for every $vb(y)$, by @eq-nm-flat at a flat realization over $vb(y)$. We
  show that $dim Lambda(vb(y)) >= 5$ in two cases, one of which holds for each of the $5$ types.
  (i) _Three faces pairwise share an edge, and these three edges are pairwise disjoint._
  $Lambda(vb(y))$ is the set of $z in bb(R)^n$ that are orthogonal to the affine dependencies of
  the vertices of each face. For a face with $k$ vertices these form a space of dimension
  $k - 3$, and $sum_Q (abs(Q) - 3) = 2e - 3 f_2 = n - 4$, because $n = f_2$. The six
  endpoints of the three edges span $bb(R)^3$ (two of the three faces have different planes), so
  their affine dependencies form a space of
  dimension $2$. It contains the dependencies of the four endpoints in each of the three
  faces. So these three dependencies, which belong to different faces, are linearly
  dependent. Choose for every face a basis of its affine dependencies that contains this
  dependency if the face is one of the three. The $n - 4$ vectors obtained are linearly
  dependent, so $Lambda(vb(y))$, their orthogonal complement, has dimension at least $5$.
  (ii) _The graph of $cal(T)$ contains a $3$-cycle that does not bound a face._ Let $E$ be the
  plane of its three vertices. It does not support a face: a face that contains the three edges
  of the cycle is a polygon in which three edges form a closed curve, so it is the triangle,
  and the cycle bounds no face. Hence $E$ meets the interior of the polytope $T$ with the vertices $vb(y)$, there are
  vertices strictly on both sides, and $E inter T$ is a convex polygon whose boundary
  $E inter partial T$ contains the three edges of the cycle. A simple closed curve that contains
  the boundary of the triangle is equal to it, so $E inter T$ is the triangle.
  No face has vertices strictly on both sides of $E$: it would meet $E$ in a
  segment through its relative interior, and this segment would lie in $E inter partial T$,
  hence in one edge of the triangle; but an edge of the polytope does not meet the relative
  interior of a face. So the
  function that is an equation of $E$ at the vertices on one side and $0$ at the others is a
  lifting, and it is not flat.

  So $cal(E)(cal(T))$ is a vector bundle of rank $5$ over the manifold $cal(V)(cal(T))$ of
  dimension $20$, and by @lem-nm-chart $R0(cal(P))$ is a manifold of dimension
  $20 + 5 + 8 = 33 = NG + 1$. Then $dim ker J >= 33$ gives $corank J >= 1$.
]

== At most nine vertices <sec-nm-nine>

Recall from @sec-peel that a type is of class $cal(C)_1$ if its incidence graph can be peeled
after one incidence has been removed. The next lemma says that for such a type one
realization decides between two cases.

#lemma(name: "one incidence too many")[
  Let $cal(P)$ be a type of class $cal(C)_1$.
  + $corank J <= 1$ at every realization.
  + If $dim_(vb(x)) R0(cal(P)) = NG(cal(P)) + 1$ for some realization $vb(x)$, then $R0(cal(P))$ is a
    smooth manifold of dimension $NG(cal(P)) + 1$, and $corank J = 1$ at every realization.
] <lem-nm-tower>

#proof[
  (a) is @prop-tower-pre (3), and (b) is @prop-tower-pre (4) with $k = 1$.
]

#proof(title: [Proof of @thm-nm-nine, using computation])[
  #set enum(numbering: "(1)")
  Polarity exchanges $vb(w)$ and $vb(b)$, so it suffices to treat the types with at most $9$
  vertices. There are $1 + 4 + 31 + 1294 + 274148 = 275478$ of them, with $5, ..., 9$
  vertices [AS85], [Fir20], [RSZ20, Table 1]. Computed, on the list of all these types:
  + All but $126$ types are flag-peelable (`code/flag_peeling.py`). For these the
    statement is @prop-tower-pre.
  + Each of the $126$ types is of class $cal(C)_1$ (`code/peel_minus_one.py`).
  + Each of the $126$ types has a realization $vb(x)_0$ with rational coordinates and an
    ordering $vb(v)_1, ..., vb(v)_n$ of the vertices of $vb(x)_0$ (for three types: of the vertices of
    the polar polytope; polarity is a bijection $R0(cal(P)) -> R0(cal(P)^*)$ that exchanges $vb(w)$
    and $vb(b)$, so it preserves the natural guess, $corank J$ and the class $cal(C)_1$, whose
    definition is symmetric in vertices and facets)
    with the following properties: $vb(v)_1, ..., vb(v)_5$ are affinely independent; for every
    $i > 5$ the facet hyperplanes of $P_(i-1) = conv{vb(v)_1, ..., vb(v)_(i-1)}$ that contain $vb(v)_i$
    have linearly independent normals; and their number $k_i$ satisfies
    $4n - sum_(i > 5) k_i = NG(cal(P)) + 1$ (`code/vertex_orders.py`, exact arithmetic; the
    orderings are in `code/data/vertex-orders.tsv`, the coordinates are those of the list of [Fir20]).
  The computation (1) was done with one program only. The computations (2) and (3) were repeated with a second program that shares no code with the first,
  apart from the reading of the data
  (`code/check_nine.py`), which also checks that the $126$ realizations of (3) are
  not flag-peelable; `code/check_iso.py` checks that they are pairwise
  combinatorially different. So they represent exactly the $126$ types of (1).

  An ordering as in (3) gives $dim_(vb(x)_0) R0(cal(P)) >= NG(cal(P)) + 1$: we construct
  manifolds $cal(F)_i$ of realizations of the type of $P_i$ (as sequences of labelled
  vertices) through $(vb(v)_1, ..., vb(v)_i)$ by induction on $i$. Let $cal(F)_5$ be the set of
  simplices near $(vb(v)_1, ..., vb(v)_5)$, of dimension $20$. Let $i > 5$ and $vb(q) in cal(F)_(i-1)$
  near $(vb(v)_1, ..., vb(v)_(i-1))$. The $k_i$ hyperplanes of $vb(q)$ that correspond to the facet
  hyperplanes of $P_(i-1)$ through $vb(v)_i$ are spanned by vertices of $vb(q)$, so they depend
  smoothly on $vb(q)$, and their normals stay independent; they meet in a flat $L(vb(q))$ of
  dimension $4 - k_i$. A point $vb(y) in L(vb(q))$ near $vb(v)_i$ lies on these hyperplanes, and it lies
  strictly on the same side of every other facet hyperplane of $vb(q)$ as $vb(v)_i$ does for
  $P_(i-1)$. Since $vb(v)_i in.not P_(i-1)$, $conv(vb(q) union {vb(y)})$ has the type of $P_i$
  [Grü03, Thm 5.2.1]. So the pairs $(vb(q), vb(y))$ form a manifold $cal(F)_i$ of dimension
  $dim cal(F)_(i-1) + 4 - k_i$. Then $cal(F)_n$ is a manifold of realizations of $cal(P)$
  through $vb(x)_0$ of dimension $20 + sum_(i > 5) (4 - k_i) = NG(cal(P)) + 1$; after a
  translation that puts the origin into the interior, and with the facet vectors as
  smooth functions of the vertices (O2), it lies in $R0(cal(P))$.

  By @lem-nm-tower (a) and @prop-smooth-pre (2) the local dimension is at most
  $NG(cal(P)) + 1$, so it equals $NG(cal(P)) + 1$ at $vb(x)_0$ (for the three types treated
  through the polar: at the polar of $vb(x)_0$, in $R0(cal(P)^*)$). Now @lem-nm-tower (b) gives
  the statement for the $126$ types.
]

The three types with $8$ vertices among the $126$ are the polytopes $P_1, P_2, P_3$ of
[RSZ20, Prop. 5.4]. The polytope $bipyr(G)$ is of class $cal(C)_1$ as well (computed, `code/bipyramids_8.py census`); for it
the function $phi = vb(w)_i dot vb(b)_j - 1$ of the removed incidence does not vanish identically on the tower, and $F$ and
$B$ are two branches of the hypersurface $phi = 0$ (@fig-nm-hinge (c)).

#question[
  Which $4$-polytopes with $10$ vertices have a realization space that is not a topological
  manifold? (@prop-nm-eight covers only bipyramids over $3$-polytopes with $f_0 = f_2$.) Is
  there a $4$-polytope with $10$, $11$ or $12$ vertices whose realization space is not pure?
] <q-nm-ten>

== Data and computations <sec-nm-data>

#figure(
  kind: table, supplement: [Table],
  text(size: 8.5pt)[
    #table(
      columns: (3.4cm, 2.9cm, 1.2cm, 2.5cm, 2.7cm, 1fr), align: left, inset: 3.5pt, stroke: 0.4pt,
      [*polytope*], [*$f$-vector*], [*$NG$*], [*corank of $J$*], [*local dimension*], [*how obtained*],
      [$bipyr(G)$, $cal(D)_4$], [$(10, 30, 36, 16)$], [$32$], [$0$; $1$ on $F inter B$],
      [$32$ on $F$ and on $B$], [proved (@thm-nonmfd, @thm-nm-nonpure)],
      [$bipyr(K)$], [$(10, 30, 36, 16)$], [$32$], [$0$ on $F without B$; $1$ on $F inter B$; $<= 1$ on $B without F$],
      [$32$ on $F$ and on $B$], [proved (@prop-nm-eight, @eq-nm-flat); $0$ at two points of $B without F$ computed],
      [$34$ other bipyramids over $f = (8, 14, 8)$], [$(10, 30, 36, 16)$], [$32$], [$0$], [$32$],
      [@prop-tower-pre; peeling computed],
      [$5$ other bipyramids over $f = (8, 14, 8)$], [$(10, 30, 36, 16)$], [$32$], [$1$], [$33$],
      [proved, using an enumeration (@prop-nm-eight)],
      [$cal(D)_m$, $m >= 4$], [$(3m-2, 11m-14,$ $12m-12, 4m)$; $cal(D)_5$: $(13, 41, 48, 20)$], [$4m + 16$],
      [$0$ on $B without F$; $m - 4$ on $F without B$; $m - 3$ on $F inter B$],
      [$4m + 16$ on $B without F$; $5m + 12$ on $F$ \ ($cal(D)_5$: $36$ and $37$)], [proved (@thm-nm-nonpure)],
      [$f_0 <= 9$, flag-peelable], [all types but $126$], [—], [$0$], [$NG$], [@prop-tower-pre; peeling computed],
      [$f_0 <= 9$, not flag-peelable], [$126$ types], [—], [$1$], [$NG + 1$], [proved using computation (@thm-nm-nine)],
    )
  ],
  caption: [The polytopes of this section. Rows 1, 2, 5: near a flat realization with planar
    belt (for $K$: over $Sigma$). Modulo projective transformations all dimensions drop by $24$.],
) <tab-nm>

*Computations.* All are exact (rational arithmetic) or combinatorial.
- `code/bipyramids_8.py census`: the $3$-connected planar graphs with $8$ vertices and
  $14$ edges ($42$, from `nauty geng`), flag peeling of their bipyramids, and class $cal(C)_1$
  for the $8$ that are not peelable. In graph6 notation the types of $G$, $T_4$, $K$ are
  #raw("GEhbtg"), #raw("GEhf`w"), #raw("G?zTrg"), and the five types of @prop-nm-eight (c) are
  #raw("GCZVDw") (case (ii) only), #raw("GQjRa[") (case (i) only), #raw("GCZVBs"),
  #raw("GCZLbw"), #raw("GQjRfO") (both).
- `code/bipyramids_8.py gyro`: the polytope with the vertices
  $(plus.minus 1, plus.minus 1, 0, 0)$, $(plus.minus 1, 0, 1, 0)$, $(0, plus.minus 1, 0, 1)$ and
  apexes $plus.minus (0, 0, 3, 3)$ is a realization of $bipyr(G)$ with $rk J = 72$. It lies in
  $B$, and its two prisms lie in the orthogonal $3$-flats on which the fourth, respectively the
  third, coordinate vanishes.
- `code/bipyramid_K.py`: $rk J = 72$ at two points of $B without F$ for $bipyr(K)$.
- The computations in the proof of @thm-nm-nine.
The proofs of @thm-nonmfd and @thm-nm-nonpure use no computation. Their rank statements
were also checked at sample points (`code/bipyramids_8.py gyro`, `code/bipyramids_Dm.py`
for $m = 4, 5, 8$).

