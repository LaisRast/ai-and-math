#import "notation.typ": *

= Preliminaries <p1-sec-prelim>

We fix the notation of the whole text and collect the facts on realization spaces that all parts use. Every fact is
proved here or cited. For polytopes we follow [Zie95]; the centered realization space and
the natural guess go back to Ziegler [Zie11], and we use them in the form of [RSZ20]. Numbers of statements in [RSZ20] are those of the arXiv version.

== Polytopes and face numbers <p1-sec-faces>

A _$d$-polytope_ is the convex hull $P subset bb(R)^d$ of finitely many points, with
non-empty interior. Its faces, ordered by inclusion, form the _face lattice_ $L(P)$; the
faces of dimension $0$, $1$, $d-2$, $d-1$ are the _vertices_, _edges_, _ridges_ and
_facets_. Two polytopes are _combinatorially equivalent_ if their face lattices are
isomorphic.

A _combinatorial type_ $cal(P)$ is a class of combinatorially equivalent $d$-polytopes
together with a labelling of the vertices by $1, ..., n$ and of the facets by
$F_1, ..., F_m$. We identify a facet with the set of its vertices and write $i in F_j$ if
the vertex $i$ lies on the facet $F_j$. Every face of a polytope is the intersection of
the facets that contain it [Zie95, Thm 2.7], so the sets $F_1, ..., F_m$ determine the
face lattice. A _realization_ of $cal(P)$ is a $d$-polytope $P$ with vertices
$vb(w)_1, ..., vb(w)_n$ whose facets are exactly the sets $conv{vb(w)_i : i in F_j}$, $j = 1, ..., m$.
Combinatorial types are written in calligraphic letters and realizations in roman
letters. Quantities that depend only on the type take the type as argument, as in
$NG(cal(P))$; quantities that depend on the realization take a realization, or a point $vb(x)$
of the realization space, as argument, as in $c(P)$ or $c(vb(x))$.

We write $f_k$ for the number of $k$-faces and $f(cal(P)) = (f_0, ..., f_(d-1))$ for the
_$f$-vector_. For a set $S = {k_1 < dots.c < k_r} subset {0, ..., d-1}$ the _flag number_
$f_S$ is the number of chains $G_1 subset dots.c subset G_r$ of faces with
$dim G_s = k_s$; we write $f_(0 3)$ for $f_({0,3})$. If no other meaning is given, we put

$ n = f_0, wide m = f_(d-1), wide mu = f_(0,d-1) = sum_(j=1)^m abs(F_j), $

so $mu$ is the number of vertex–facet incidences.

*Constructions.* We write $pyr(Q)$ for the pyramid over a polytope $Q$ and $bipyr(Q)$ for
a bipyramid: the convex hull of $Q$ and two apexes $vb(a)^+$, $vb(a)^-$ on different sides of the
hyperplane of $Q$ such that the segment $vb(a)^+ vb(a)^-$ meets the relative interior of $Q$; its
facets are the pyramids over the facets of $Q$ with apex $vb(a)^+$ or $vb(a)^-$. A _prism_ is a product $Q times Delta_1$ with a segment;
$Delta_k$ is the $k$-simplex. To _stack_ a facet $F$ of $P$ is to pass to the convex hull of $P$ and a point that lies beyond $F$
and beneath all other facets, that is, outside the half-space of $F$ and in the interior of the half-spaces of all other facets; this replaces $F$ by the pyramids over its facets. A _stacked_ polytope is obtained from a simplex by stacking facets repeatedly.
A polytope is
_simplicial_ if all its facets are simplices, and _simple_ if every vertex lies on exactly
$d$ facets; a vertex on exactly $d$ facets is a _simple vertex_. For a $k$-face $G$ the _quotient_ $P \/ G$ is a $(d-k-1)$-polytope whose face
lattice is the interval $[G, P]$ of $L(P)$ [Zie95, Thm 2.7]; for a vertex $v$ this is the
_vertex figure_ $P \/ v$, whose $k$-faces correspond to the $(k+1)$-faces of $P$ through
$v$ [Zie95, Prop. 2.4]. If $vb(0)$ is an interior point of $P$, the _polar_
$P^* = {vb(y) : vb(x) dot vb(y) <= 1 "for all" vb(x) in P}$ is a $d$-polytope with $vb(0)$ in its interior,
$P^(**) = P$, and the face lattice of $P^*$ is that of $P$ turned upside down
[Zie95, Thm 2.11, Cor. 2.14]. We write $cal(P)^*$ for the type of $P^*$; its vertices are
labelled by the facets of $cal(P)$ and its facets by the vertices of $cal(P)$.

*Homogeneous coordinates and joins.* To a point $vb(w) in bb(R)^d$ we assign the vector
$vb(V) = (vb(w), 1) in bb(R)^(d+1)$. The vectors $vb(V)_1, ..., vb(V)_n$ of the vertices of a $d$-polytope
span $bb(R)^(d+1)$. A polytope is a _join_ if its vertices can be divided into two
non-empty sets $I_1, I_2$ such that the $vb(V)_i$, $i in I_1$, and the $vb(V)_i$, $i in I_2$, span
complementary subspaces $W_1, W_2$ of $bb(R)^(d+1)$. Then the cone spanned by all $vb(V)_i$ is
the product of the cones spanned by the two parts, so $I_1$ and $I_2$ are the vertex sets of
two faces $G_1, G_2$ with $dim G_1 + dim G_2 = d - 1$. Conversely, two faces that together
contain all vertices and satisfy $dim G_1 + dim G_2 = d - 1$ have vertex sets that span
complementary subspaces. So being a join is a property of the combinatorial type. A pyramid
is a join of its apex and its base. For $d <= 4$ every join is a pyramid: if neither face is
a vertex, then one of them is a segment and the other one a segment ($d = 3$, a tetrahedron)
or a polygon ($d = 4$, a pyramid over a pyramid over the polygon). The join of two squares
is a $5$-polytope that is a join and not a pyramid.

We use the following two properties of polytopes that are not joins. For a facet $F_j$ of
a $d$-polytope $P$ let $H_j$ be a linear form on $bb(R)^(d+1)$ that vanishes on the $vb(V)_i$ with
$i in F_j$ and is positive on the other $vb(V)_i$.

#lemma(name: "joins")[
  Let $P$ be a $d$-polytope that is not a join.
  + If every $vb(V)_i$ is an eigenvector of a matrix $A in bb(R)^((d+1) times (d+1))$, then $A$
    is a scalar matrix. The same holds for the vectors $lambda_i g vb(V)_i$ in place of the
    $vb(V)_i$, for $g in "GL"_(d+1)(bb(R))$ and numbers $lambda_i != 0$.
  + The bipartite graph on the vertices and the facets of $P$ in which $i$ and $j$ are joined
    iff $i in.not F_j$ is connected.
] <p1-lem-join>

#proof[
  (1) The $vb(V)_i$ span $bb(R)^(d+1)$, so $A$ is diagonalizable. Suppose that $A$ has more than
  one eigenvalue. Divide the eigenvalues into two non-empty sets, and the vertices
  accordingly. The two sets of vectors $vb(V)_i$ lie in complementary sums of eigenspaces and
  together span $bb(R)^(d+1)$; so each set spans its sum of eigenspaces, both sets are
  non-empty, and $P$ is a join. For the vectors $lambda_i g vb(V)_i$ apply this to $g^(-1) A g$.

  (2) Every vertex misses a facet and every facet misses a vertex, so every node has a
  neighbour. Suppose that the graph is not connected. Then the vertices are divided into
  $I_1, I_2$ and the facets into $J_1, J_2$, all four non-empty, such that $i in F_j$ whenever
  $i in I_1, j in J_2$ or $i in I_2, j in J_1$. So the $vb(V)_i$, $i in I_1$, lie in the common
  kernel $Y_1$ of the $H_j$, $j in J_2$, and the $vb(V)_i$, $i in I_2$, in the common kernel $Y_2$
  of the $H_j$, $j in J_1$. Now $Y_1 inter Y_2$ is the common kernel of all $H_j$. It is
  contained in the cone ${H_j >= 0 "for all" j}$ over $P$, which contains no line; so
  $Y_1 inter Y_2 = 0$. Since the $vb(V)_i$ span $bb(R)^(d+1)$, the two sets of vectors span
  complementary subspaces, and $P$ is a join.
]

== Realization spaces and the natural guess <p1-sec-rs>

Let $cal(P)$ be a combinatorial type of $d$-polytopes with $n$ vertices and $m$ facets.

#definition(name: "cf. [RG96]; in this form [RSZ20, Def. 5.1]")[
  The _realization space_ of $cal(P)$ is the set

$ RR(cal(P)) = {(vb(w)_1, ..., vb(w)_n) in bb(R)^(d n) : vb(w)_1, ..., vb(w)_n "are the vertices of a realization of" cal(P)} . $
]

We work with a model that treats vertices and facets alike.

#definition(name: "Ziegler [Zie11]; [RSZ20, Def. 2.1]")[
  The _centered realization space_ $R0(cal(P)) subset bb(R)^(d n) times bb(R)^(d m)$ is the
  set of all $vb(x) = (vb(w), vb(b)) = (vb(w)_1, ..., vb(w)_n, vb(b)_1, ..., vb(b)_m)$ such that $vb(w)_1, ..., vb(w)_n$ are the
  vertices of a realization $P$ of $cal(P)$ with $vb(0)$ in its interior, and
  $F_j = P inter {vb(y) : vb(b)_j dot vb(y) = 1}$ for all $j$. We call $vb(w)_i$ the
  _vertex vectors_ and $vb(b)_j$ the _facet vectors_ of $P$, and we write $P = P(vb(x))$.
]

The facet vectors are the vertices of the polar polytope $P^*$. So $(vb(w), vb(b)) |-> (vb(b), vb(w))$ is
a bijection from $R0(cal(P))$ to $R0(cal(P)^*)$ [RSZ20, Prop. 2.3]. The _incidence map_ is the
polynomial map

$ Phi = Phi_(cal(P)) : bb(R)^(d n) times bb(R)^(d m) -> bb(R)^mu, wide
  Phi(vb(w), vb(b)) = (vb(w)_i dot vb(b)_j - 1)_(i in F_j) . $

#proposition(name: "[RSZ20, Prop. 2.2]")[
  $ R0(cal(P)) = {(vb(w), vb(b)) : vb(w)_i dot vb(b)_j = 1 "if" i in F_j, quad vb(w)_i dot vb(b)_j < 1 "if" i in.not F_j}. $
  In particular $R0(cal(P))$ is an open subset of the real algebraic set $Phi^(-1)(0)$, and a
  semialgebraic set.
] <p1-prop-rzero-pre>

We include a proof, different from that of [RSZ20], for completeness.

#proof[
  A point of $R0(cal(P))$ satisfies the conditions, because $P$ lies in the half-space
  $vb(b)_j dot vb(y) <= 1$ and meets its boundary in $F_j$. Conversely, let $(vb(w), vb(b))$ satisfy them. The
  matrix $M = (1 - vb(w)_i dot vb(b)_j) in bb(R)^(n times m)$ is non-negative, and $M_(i j) = 0$ iff
  $i in F_j$. Choose faces $G_0 subset dots.c subset G_d$ of $cal(P)$ with $dim G_k = k$,
  vertices $i_0 in G_0$ and $i_k in G_k without G_(k-1)$, a facet $F_(j_0)$ that does not
  contain $i_0$, and facets $F_(j_k)$ that contain $G_(k-1)$ and not $i_k$, for
  $k = 1, ..., d$. Then $(M_(i_l j_k))_(l, k)$ is triangular with non-zero diagonal, so
  $rk M >= d + 1$. On the other hand the columns of $M$ lie in the span of the $d + 1$
  columns of the matrix $(W | vb(1))$ with rows $(vb(w)_i, 1)$. So $rk M = d + 1$, the vector
  $vb(1)$ is in the column space of $M$, and the vectors $(vb(w)_i, 1)$ span $bb(R)^(d+1)$. By
  [GGKPRT13, Thm 22, Cor. 8], applied to $M$ and the vertex–facet incidences of $cal(P)$, the
  convex hull of the rows of $M$ is the intersection of their affine hull with
  $bb(R)^m_(>= 0)$. The affine map $vb(y) |-> (1 - vb(b)_j dot vb(y))_j$ maps $vb(w)_i$ to the $i$-th row
  of $M$ and $bb(R)^d$ onto the affine hull of the rows. This affine hull has dimension $d$:
the rows span the $(d+1)$-dimensional row space, and they lie on an affine hyperplane that
misses $vb(0)$, because $vb(1)$ is in the column space. So the $vb(b)_j$ span $bb(R)^d$, and the map
is bijective. Taking preimages,
  $ Q := conv{vb(w)_1, ..., vb(w)_n} = {vb(y) : vb(b)_j dot vb(y) <= 1 "for all" j}, $
  a $d$-polytope with $vb(0)$ in its interior. Every facet of $Q$ is one of the faces
  $Q_j = Q inter {vb(b)_j dot vb(y) = 1} = conv{vb(w)_i : i in F_j}$. Every $Q_j$ lies in a facet
  $Q_k$; then $F_j subset F_k$ and $j = k$. So the $Q_j$ are the facets of $Q$. The face
  $inter.big_(j : i in F_j) Q_j$ contains only those $vb(w)_k$ with $k$ in all facets through
  $i$, that is, $k = i$; so the $vb(w)_i$ are pairwise different vertices of $Q$. Hence $Q$ is
  a realization of $cal(P)$ with facet vectors $vb(b)_j$.
]

*The usual realization space.* The projection $(vb(w), vb(b)) |-> vb(w)$
maps $R0(cal(P))$ diffeomorphically onto the open subset of $RR(cal(P))$ of the realizations
with $vb(0)$ in the interior: the vectors $vb(w)_i$, $i in F_j$, span $bb(R)^d$, so $vb(b)_j$ is the
unique solution of the linear equations $vb(w)_i dot vb(b)_j = 1$, $i in F_j$, and is a rational
function of $vb(w)$. Every realization has a translate with $vb(0)$ in the interior, so $RR(cal(P))$
is covered by the open sets of realizations with a given point $vb(z)$ in the interior, each a
translate of the image of $R0(cal(P))$. So every statement about $R0(cal(P))$
near a point is a statement about $RR(cal(P))$ near the corresponding realization, and
conversely [RSZ20, Rem. 5.2].

*The natural guess.* The set $R0(cal(P))$ is defined by $mu$ equations in $d(n + m)$
unknowns, up to open conditions.

#definition(name: "[Zie11], there called the naive guess; [RSZ20, Def. 3.2]")[
  The _natural guess_ for the dimension of $R0(cal(P))$ is the number of unknowns minus the
  number of equations,
  $ NG(cal(P)) = d (n + m) - mu = d (f_0 + f_(d-1)) - f_(0,d-1) . $ <p1-eq-ng>
]

Polar types have the same natural guess.

The count is exact for $d = 3$: at every realization the incidence equations are
independent, and $R0(cal(P))$ is a smooth manifold of dimension $NG(cal(P)) = f_1 + 6$
(Legendre–Steinitz; see [RSZ20, Cor. 4.10] and @p1-lem-elem-ls below); here
$NG = 3 (f_0 + f_2) - 2 f_1 = f_1 + 6$ by $mu = f_(0 2) = 2 f_1$ and Euler's relation. For
$d >= 4$ it is not: for the bipyramid over the triangular prism, with $8$ vertices, $10$ facets and
$4 dot 4 + 6 dot 5 = 46$ incidences, $NG = 4 dot 18 - 46 = 26$,
and $R0(cal(P))$ is a smooth manifold of dimension $27$ [RSZ20, Prop. 5.4, the polytope $P_2$].

*Projective transformations.* A matrix $g in "GL"_(d+1)(bb(R))$ defines the projective
transformation $vb(y) |-> pi(g (vb(y), 1))$ of $bb(R)^d$, where $pi(vb(z), t) = vb(z) \/ t$. It is
_admissible_ for a polytope $P$ if the last coordinate of $g(vb(y), 1)$ is positive for all
$vb(y) in P$, for $g$ or for $-g$; we then choose $g$ with this property. Then the image $g(P)$ is a polytope, and $g$ maps the faces of $P$ to the faces of
$g(P)$ [Zie95, §2.6]. Proportional matrices define the same transformation, so the
projective transformations form the group $"PGL"_(d+1)(bb(R))$ of dimension
$(d+1)^2 - 1 = d(d+2)$. Two realizations $P, P'$ of $cal(P)$ are _projectively equivalent_ if
there is a projective transformation, admissible for $P$, that maps $vb(w)_i$ to $vb(w)'_i$ for all
$i$. The type $cal(P)$ is _projectively unique_ if any two of its realizations are
projectively equivalent. The set of realizations modulo projective equivalence, with the
quotient topology of $RR(cal(P))$, is the _projective realization space_ $Rpr(cal(P))$.
Since the labelling is part of a realization, a type is projectively unique iff
$Rpr(cal(P))$ is a point. If the labels are ignored, as in [PS74] and [AZ15], then two
realizations are also identified if a projective transformation maps one to the other after
a combinatorial automorphism of $cal(P)$, and the space of realizations modulo projective
transformations is the quotient of $Rpr(cal(P))$ by the finite group of these automorphisms.
So a type that is projectively unique with labels is projectively unique without them, and a
type that is projectively unique without labels has a finite set $Rpr(cal(P))$.

Let $vb(x) = (vb(w), vb(b)) in R0(cal(P))$ and $P = P(vb(x))$, and let

$ vb(V)_i = (vb(w)_i, 1) in bb(R)^(d+1), wide H_j (vb(y), t) = t - vb(b)_j dot vb(y), $

so that $H_j$ is a linear form on $bb(R)^(d+1)$ with $H_j (vb(V)_i) = 0$ for $i in F_j$ and
$H_j (vb(V)_i) > 0$ for $i in.not F_j$. If $g$ is admissible for $P$ and $vb(0)$ is an interior point
of $g(P)$, then $g(P)$ is given by a point $g dot vb(x) = (vb(w)', vb(b)') in R0(cal(P))$, and

$ vb(V)'_i = lambda_i g vb(V)_i, wide H'_j = kappa_j H_j compose g^(-1) wide "with" lambda_i > 0, thick kappa_j > 0 . $ <p1-eq-proj-pre>

For $vb(V)'_i$ this is the definition of $g(vb(w)_i)$. The form $H_j compose g^(-1)$ vanishes on the
$vb(V)'_i$ with $i in F_j$ and is positive on the others, and $H'_j$ is the form with these
properties and with coefficient $1$ at $t$. The set $cal(N)_(vb(x))$ of all such classes
$[g] in "PGL"_(d+1)(bb(R))$ is an open semialgebraic neighbourhood of the identity, and
$[g] |-> g dot vb(x)$ is a continuous semialgebraic map $cal(N)_(vb(x)) -> R0(cal(P))$, the _orbit map_.

Realizations that are projectively equivalent to $P(vb(x))$ and centered are exactly the images
of the orbit map, so $cal(P)$ is projectively unique iff the orbit map of one (and then every)
point of $R0(cal(P))$ is onto. To compare $R0(cal(P))$ with $Rpr(cal(P))$ we therefore need the
size of the orbits. The next lemma shows that, except for joins, different elements of
$cal(N)_(vb(x))$ give different realizations.

#lemma[
  Let $vb(x) in R0(cal(P))$. If $cal(P)$ is not a join, then the orbit map
  $cal(N)_(vb(x)) -> R0(cal(P))$ is injective. If $cal(P)$ is a join, then there is a one-parameter group
  of projective transformations that fix all vertices of $P(vb(x))$.
] <p1-lem-orbit-pre>

#proof[
  If $g dot vb(x) = g' dot vb(x)$, then by @p1-eq-proj-pre every $vb(V)_i$ is an eigenvector of
  $h = g^(-1) g'$. If $cal(P)$ is not a join, then $h$ is a scalar matrix by @p1-lem-join (1),
  and $[g] = [g']$. If $P$ is a join
  with subspaces $W_1, W_2$, then the maps that are the identity on $W_1$ and $eta > 0$ times
  the identity on $W_2$ are admissible and fix all vertices.
]

So for a type that is not a join the orbit map is an injective semialgebraic map from the open
subset $cal(N)_(vb(x))$ of $"PGL"_(d+1)(bb(R))$, and its image, the set of centered realizations
projectively equivalent to $P(vb(x))$, has dimension $d(d+2)$ [BCR98, Thm 2.8.8] (applied in an
affine chart of $"PGL"_(d+1)(bb(R))$). In particular $dim R0(cal(P)) >= d(d+2)$, with equality if
$cal(P)$ is projectively unique, since then $R0(cal(P))$ is this image. The infinitesimal form
of the lemma gives the count @p1-eq-maxwell below, and @p1-lem-join is used in
@p1-sec-elem-rs to show that $Rpr(cal(P))$ is a manifold for elementary polytopes (@p1-cor-intro-proj). For a join
the one-parameter group of the lemma fixes the realization, so the orbits are smaller; this is
why joins are excluded in @p1-eq-maxwell and in @p1-thm-proj and @p1-cor-intro-proj.

== The Jacobian and incidence stresses <p1-sec-jac>

Let $vb(x) = (vb(w), vb(b)) in R0(cal(P))$. The _Jacobian_ $J = J_(vb(x))$ is the derivative of $Phi$ at $vb(x)$, a
matrix with $mu$ rows and $d(n + m)$ columns. The row of the incidence $i in F_j$ is the
linear form

$ (dot(vb(w)), dot(vb(b))) |-> dot(vb(w))_i dot vb(b)_j + vb(w)_i dot dot(vb(b))_j . $ <p1-eq-jac-pre>

Here a tangent vector $(dot(vb(w)), dot(vb(b))) in (bb(R)^d)^n times (bb(R)^d)^m = bb(R)^(d(n+m))$ (the domain of $J$, which
contains $ker J$) is a family of velocities of the vertices and of the facet vectors, as along a curve $(vb(w) + epsilon dot(vb(w)), vb(b) + epsilon dot(vb(b)))$; the form is the derivative of $vb(w)_i dot vb(b)_j - 1$ in this direction.

The elements of $ker J_(vb(x))$ are the _infinitesimal motions_ of $vb(x)$, and we call $ker J_(vb(x))$ the
_tangent space of the incidence equations_ at $vb(x)$. It contains the Zariski tangent space at $vb(x)$
of the real algebraic set defined by $Phi = 0$, and it can be larger (see @p1-prop-smooth-pre). An _incidence stress_
(for short: a _stress_) of $vb(x)$ is a linear dependency of the rows of $J_(vb(x))$: a vector
$omega = (omega_(i j))_(i in F_j) in bb(R)^mu$ with $omega^top J_(vb(x)) = 0$. We write $Omega(vb(x))$
for the space of stresses and

$ c(vb(x)) = dim Omega(vb(x)) = mu - rk J_(vb(x)) = corank J_(vb(x)), quad "so that" quad dim ker J_(vb(x)) = NG(cal(P)) + c(vb(x)) . $ <p1-eq-kernel-pre>

The realization $vb(x)$ is _unobstructed_ if $c(vb(x)) = 0$, that is, if the incidence equations
are independent at $vb(x)$, and _obstructed_ otherwise.

#lemma[
  A vector $omega in bb(R)^mu$ is a stress of $vb(x) = (vb(w), vb(b))$ iff

  $ sum_(j : i in F_j) omega_(i j) vb(b)_j = 0 "for every vertex" i, wide
    sum_(i in F_j) omega_(i j) vb(w)_i = 0 "for every facet" j. $ <p1-eq-stress>

  A stress satisfies $sum_j omega_(i j) = 0$ for every $i$ and $sum_i omega_(i j) = 0$ for
  every $j$. Hence @p1-eq-stress is equivalent to the homogeneous form

  $ sum_(j : i in F_j) omega_(i j) H_j = 0 "for every vertex" i, wide
    sum_(i in F_j) omega_(i j) vb(V)_i = 0 "for every facet" j. $ <p1-eq-hom-pre>
] <p1-lem-stress-pre>

#proof[
  By @p1-eq-jac-pre,
  $omega^top J_(vb(x)) (dot(vb(w)), dot(vb(b))) = sum_i dot(vb(w))_i dot (sum_j omega_(i j) vb(b)_j) + sum_j dot(vb(b))_j dot (sum_i omega_(i j) vb(w)_i)$.
  This vanishes for all $(dot(vb(w)), dot(vb(b)))$ iff @p1-eq-stress holds. If it holds, then
  $sum_j omega_(i j) = vb(w)_i dot sum_j omega_(i j) vb(b)_j = 0$, because $vb(w)_i dot vb(b)_j = 1$ on the
  incidences, and in the same way $sum_i omega_(i j) = 0$. These sums are the coefficient of
  $t$ in $sum_j omega_(i j) H_j$ and the last coordinate of $sum_i omega_(i j) vb(V)_i$.
]

So the $i$-th row of a stress is a linear dependency of the forms of the facets through
the vertex $i$, and its $j$-th column is a linear dependency of the vertices of $F_j$. In
particular a stress vanishes on the incidences of a simple vertex and of a simplex facet.

#lemma[
  (1) Let $vb(V)'_i = lambda_i g vb(V)_i$ and $H'_j = kappa_j H_j compose g^(-1)$ with
  $g in "GL"_(d+1)(bb(R))$ and non-zero numbers $lambda_i, kappa_j$. Then
  $omega |-> (omega_(i j) \/ (lambda_i kappa_j))$ maps the solutions of @p1-eq-hom-pre for $(vb(V), H)$
  bijectively to the solutions for $(vb(V)', H')$. In particular $c(g dot vb(x)) = c(vb(x))$:
  projectively equivalent realizations have the same number of stresses.
  (2) Transposition $omega |-> omega^top$ is an isomorphism from $Omega(vb(w), vb(b))$ to
  $Omega(vb(b), vb(w))$, the stresses of the polar polytope.
] <p1-lem-inv-pre>

#proof[
  (1) $sum_j (omega_(i j) \/ (lambda_i kappa_j)) H'_j = lambda_i^(-1) (sum_j omega_(i j) H_j) compose g^(-1)$
  and $sum_i (omega_(i j) \/ (lambda_i kappa_j)) vb(V)'_i = kappa_j^(-1) g (sum_i omega_(i j) vb(V)_i)$. The
  statement on $g dot vb(x)$ follows from @p1-eq-proj-pre. (2) The system @p1-eq-stress is symmetric
  in $vb(w)$ and $vb(b)$.
]

By (1), the space of solutions of @p1-eq-hom-pre is defined, up to isomorphism, for every
realization $P$ of $cal(P)$, centered or not, with any linear forms $H_j$ that vanish on
$F_j$ and are positive on the other vertices. We write $Omega(P)$ for it and
$c(P) = dim Omega(P)$.

#proposition(name: "[RSZ20, Thm 3.8, Rem. 3.9]")[
  Let $vb(x) in R0(cal(P))$.
  + If $c(vb(x)) = 0$, then $R0(cal(P))$ is near $vb(x)$ a smooth manifold of dimension $NG(cal(P))$.
  + In general, near $vb(x)$ the set $R0(cal(P))$ is contained in a smooth manifold of dimension
    $dim ker J_(vb(x)) = NG(cal(P)) + c(vb(x))$.
] <p1-prop-smooth-pre>

#proof[
  (1) is the implicit function theorem, since $R0(cal(P))$ is open in $Phi^(-1)(0)$
  (@p1-prop-rzero-pre). (2) Choose $r = rk J_(vb(x))$ incidences whose rows are independent. Near
  $vb(x)$ their common zero set is a manifold of dimension $d(n + m) - r = NG(cal(P)) + c(vb(x))$
  that contains $R0(cal(P))$.
]

@p1-fig-kerJ illustrates this. If $vb(x)(t)$ is a smooth curve in $R0(cal(P))$ with $vb(x)(0) = vb(x)$,
then differentiating $Phi(vb(x)(t)) = 0$ gives $J_(vb(x)) vb(x)'(0) = 0$: velocities of curves
in $R0(cal(P))$ lie in $ker J_(vb(x))$. At an unobstructed point, $R0(cal(P))$ is a manifold with
tangent space $ker J_(vb(x))$; at an obstructed point, $ker J_(vb(x))$ can be larger than the set
of directions in which $R0(cal(P))$ leaves $vb(x)$.

#figure(
  grid(columns: 2, column-gutter: 1.6cm, align: bottom,
    cetz.canvas(length: 1.0cm, {
      import cetz.draw: *
      let f(t) = (t, 0.32 * t * t - 0.05 * t * t * t)
      line(..range(0, 41).map(i => f(-2.0 + i * 0.1)), stroke: 1.1pt)
      line((-2.2, 0), (2.4, 0), stroke: (paint: blue.darken(20%), dash: "dashed", thickness: 0.8pt))
      line((0, 0), (1.1, 0), stroke: 1pt + acc, mark: (end: ">", fill: acc))
      content((0.75, -0.12), text(size: 8pt, fill: acc)[$(dot(vb(w)), dot(vb(b)))$], anchor: "north")
      content((-2.2, -0.08), text(size: 8pt, fill: blue.darken(20%))[$vb(x) + ker J_(vb(x))$], anchor: "north-west")
      content(f(-1.9), text(size: 8pt)[$R0(cal(P))$], anchor: "south-west", padding: 0.12)
      vtx((0, 0), name: $vb(x)$, anchor: "south")
      content((0.1, -1.3), text(size: 8pt)[(a) $c(vb(x)) = 0$])
    }),
    cetz.canvas(length: 1.0cm, {
      import cetz.draw: *
      rect((-2.0, -1.0), (2.0, 1.5), fill: blue.lighten(88%), stroke: none)
      let g(t, s) = (t, s * 0.55 * t + 0.12 * t * t)
      line((-1.9, -0.55 * 1.9 * 1.0), (1.9, 0.55 * 1.9), stroke: (paint: gray, dash: "dashed", thickness: 0.6pt))
      line((-1.9, 0.55 * 1.9), (1.9, -0.55 * 1.9), stroke: (paint: gray, dash: "dashed", thickness: 0.6pt))
      line(..range(0, 37).map(i => g(-1.8 + i * 0.1, 1)), stroke: 1.1pt)
      line(..range(0, 37).map(i => g(-1.8 + i * 0.1, -1)), stroke: 1.1pt)
      content((0, -0.92), text(size: 8pt, fill: blue.darken(20%))[$vb(x) + ker J_(vb(x))$], anchor: "south")
      content(g(-1.7, -1), text(size: 8pt)[$R0(cal(P))$], anchor: "south-west", padding: 0.15)
      vtx((0, 0), name: $vb(x)$, anchor: "north", r: 0.06)
      content((0, -1.3), text(size: 8pt)[(b) $c(vb(x)) > 0$])
    }),
  ),
  caption: [Schematic, with $R0(cal(P))$ drawn as a curve in the plane. (a) $c(vb(x)) = 0$:
    $vb(x) + ker J_(vb(x))$ is the tangent line. Note that
    $R0(cal(P))$ itself is not contained in $ker J_(vb(x))$: even $J_(vb(x)) vb(x) = (2, ..., 2)$. (b) $c(vb(x)) > 0$: two branches meet at $vb(x)$,
    their tangent lines are dashed, and $vb(x) + ker J_(vb(x))$ is the whole plane (shaded).],
) <p1-fig-kerJ>

*Trivial motions.* Differentiating the orbit map at the identity gives infinitesimal
motions. For a matrix $A in bb(R)^((d+1) times (d+1))$ let
$tau_(vb(x)) (A) = (dot(vb(w)), dot(vb(b)))$ be defined by

$ (dot(vb(w))_i, 0) = A vb(V)_i - lambda_i vb(V)_i, wide
  dot(H)_j = - H_j compose A + kappa_j H_j, wide "where" dot(H)_j (vb(y), t) = - dot(vb(b))_j dot vb(y), $

and where $lambda_i$ is the last coordinate of $A vb(V)_i$ and $kappa_j$ the coefficient of
$t$ in $H_j compose A$. On an incidence,
$dot(H)_j (vb(V)_i) + H_j (dot(vb(w))_i, 0) = -H_j (A vb(V)_i) + H_j (A vb(V)_i) = 0$, and the left hand side
is minus the form @p1-eq-jac-pre; so $tau_(vb(x)) (A) in ker J_(vb(x))$. The elements of
$triv_(vb(x)) = tau_(vb(x)) (bb(R)^((d+1) times (d+1)))$ are the _trivial motions_. If $tau_(vb(x)) (A) = 0$,
then every $vb(V)_i$ is an eigenvector of $A$, and by @p1-lem-join (1) $A$ is a
scalar matrix if $cal(P)$ is not a join. So for a type that is not a join
$dim triv_(vb(x)) = d(d+2)$, and with @p1-eq-kernel-pre we get the count

$ dim (ker J_(vb(x)) \/ triv_(vb(x))) - dim Omega(vb(x)) = NG(cal(P)) - d(d+2) . $ <p1-eq-maxwell>

We call $dim (ker J_(vb(x)) \/ triv_(vb(x)))$ the number of _infinitesimal moduli_ of $vb(x)$. The
identity @p1-eq-maxwell has the form of Maxwell's rule for bar frameworks: moduli minus
stresses is a number that depends only on the combinatorial type. In particular
$c(vb(x)) >= d(d+2) - NG(cal(P))$ at every realization of a type that is not a join.

== Flag peeling <p1-sec-peel>

The Degeneracy Criterion of [RSZ20, Thm 3.17] shows that the Jacobian has full rank by
making it block triangular along an ordering of the vertices and facets. Its hypotheses ask
that certain vertex and facet vectors be linearly independent in every realization. We use it
in a special case in which these hypotheses follow from the face lattice alone
(@p1-lem-flag-pre), so that they can be checked combinatorially, for instance by a computer. The
conclusion is the same as in [RSZ20]; only the hypothesis is stronger. Let $d >= 3$.

#definition[
  A set $N$ of vertices of a facet of $cal(P)$ is _flag-independent_ if $abs(N) <= 3$, or if
  $N = N' union {i}$, where $N'$ is flag-independent and $i$ does not lie in the smallest
  face that contains $N'$. A set $N$ of facets through a vertex is _flag-independent_ if
  $abs(N) <= 3$, or if $N = N' union {F}$, where $N'$ is flag-independent and $F$ does not
  contain the intersection of the facets in $N'$.

  The _incidence graph_ $I(cal(P))$ is the bipartite graph on the vertices and facets
  of $cal(P)$ with the incidences as edges. A _peeling order_ is an ordering
  $z_1, ..., z_(n+m)$ of its nodes such that for every $l$ the set $N_l$ of the neighbours of
  $z_l$ among $z_1, ..., z_(l-1)$ is flag-independent. The type $cal(P)$ is _flag-peelable_
  if $I(cal(P))$ has a peeling order.
] <p1-def-flag>

In other words, the graph can be emptied by deleting, one at a time, a node whose
remaining neighbours form a flag-independent set; the peeling order is the reverse order.

#lemma[
  Let $(vb(w), vb(b)) in R0(cal(P))$. If $N$ is a flag-independent set of vertices of a facet, then
  the vectors $vb(w)_i$, $i in N$, are linearly independent. If $N$ is a flag-independent set
  of facets through a vertex, then the vectors $vb(b)_j$, $F_j in N$, are linearly independent.
] <p1-lem-flag-pre>

#proof[
  The vertices of a facet lie in a hyperplane that does not contain $vb(0)$, so they are
  linearly independent iff they are affinely independent. Three vertices of a polytope are
  not collinear. If $N = N' union {i}$ and $G$ is the smallest face that contains $N'$, then
  $G$ is the intersection of $P$ with its affine hull, which contains the affine hull of
  $N'$ and not $vb(w)_i$. The statement for facets is the statement for the vertices of the
  polar polytope.
]

#proposition(name: [flag peeling; a special case of [RSZ20, Thm 3.17]])[
  If $cal(P)$ is flag-peelable, then every realization of $cal(P)$ is unobstructed, and
  $R0(cal(P))$ is a smooth manifold of dimension $NG(cal(P))$.
] <p1-prop-peel>

#proof[
  Let $vb(x) in R0(cal(P))$, and assign every incidence to its later node in the peeling order.
  Order the columns of $J_(vb(x))$ by the nodes, the $d$ coordinates of $vb(w)_i$ or $vb(b)_j$ for each
  node, and the rows by the nodes to which the incidences are assigned. By @p1-eq-jac-pre the
  row of an incidence assigned to $z_l$ has, in the columns of $z_l$, the vector of the
  other node of the incidence, which lies in $N_l$, and it vanishes in the columns of all
  later nodes. So $J_(vb(x))$ is block triangular, and the diagonal block of $z_l$ is the matrix
  whose rows are the vectors of the nodes in $N_l$. These are linearly independent by
  @p1-lem-flag-pre, so every diagonal block has full row rank, and so has $J_(vb(x))$. Hence
  $c(vb(x)) = 0$, and @p1-prop-smooth-pre (1) applies.
]

#example[
  For a $3$-polytope the incidence graph is planar: place a node in every face and
  join it to the vertices of the face. A planar bipartite graph with $v >= 3$ nodes has at most
  $2v - 4$ edges, so every subgraph has a node of degree at most $3$ [RSZ20, Prop. 4.9]. Since
  every set of at most three nodes is flag-independent, every $3$-polytope is flag-peelable.
  The bipyramid over the triangular prism is not flag-peelable: it has a stress at every
  realization (@p1-prop-elem-tube).
] <p1-ex-peel-three>
