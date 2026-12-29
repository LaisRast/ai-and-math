#import "../preamble.typ": *

= Preliminaries <sec-prelim>

For polytopes we follow [Zie95]. Statement numbers of [BGT22], [GMTW19], [GMTW20] and [RSZ20] refer to the
arXiv versions; we could not compare them with the published versions. Vectors and points are bold upright; scalars, matrices and
linear forms are italic.

== Combinatorial types and projective uniqueness <sec-faces>

A _$d$-polytope_ is the convex hull $P subset bb(R)^d$ of finitely many points, with
non-empty interior. A _combinatorial type_ $cal(P)$ is a class of $d$-polytopes with
isomorphic face lattices, together with a labelling of the vertices by $1, ..., n$ and of the
facets by $F_1, ..., F_m$. We identify a facet with the set of its vertices and write
$i in F_j$ if the vertex $i$ lies on the facet $F_j$; the facets determine the face lattice,
since every face is the intersection of the facets that contain it [Zie95, Thm 2.7]. A
_realization_ of $cal(P)$ is a $d$-polytope $P$ with vertices $vb(w)_1, ..., vb(w)_n$ whose
facets are exactly the sets $conv{vb(w)_i : i in F_j}$. We write $mu = sum_j abs(F_j)$ for the
number of vertex–facet incidences, and $vb(V)_i = (vb(w)_i, 1) in bb(R)^(d+1)$.

For every facet $F_j$ of $P$ we choose a linear form $H_j$ on $bb(R)^(d+1)$ such that
$H_j (vb(y), 1) >= 0$ for $vb(y) in P$, with equality exactly for $vb(y) in F_j$; it is unique up
to a positive factor. The cone over $P times {1}$ is
${vb(u) in bb(R)^(d+1) : H_j (vb(u)) >= 0 "for all" j}$, and the forms $H_j$ span the dual space of
$bb(R)^(d+1)$.

A matrix $Psi in "GL"_(d+1)(bb(R))$ defines the projective transformation
$vb(y) |-> pi(Psi (vb(y), 1))$, where $pi(vb(z), t) = vb(z) \/ t$. It is _admissible_ for $P$ if
the last coordinate of $Psi(vb(y), 1)$ is positive for all $vb(y) in P$; then $Psi(P)$ is a
polytope, and $Psi$ maps the faces of $P$ to the faces of $Psi(P)$ [Zie95, §2.6]. The
projective transformations form the group $"PGL"_(d+1)(bb(R))$ of dimension $d(d+2)$.

#definition[
  A combinatorial type $cal(P)$ is _projectively unique_ if for any two realizations $P$, $P'$
  there is a projective transformation, admissible for $P$, that maps the $i$-th vertex of $P$ to
  the $i$-th vertex of $P'$ for all $i$. A polytope is projectively unique if its type is.
]

Bogart, Gouveia and Torres [BGT22, Def. 2.2] call a polytope projectively unique if every
polytope combinatorially equivalent to it is its image under a projective transformation; no
labelling is fixed. Projective uniqueness in the labelled sense implies it in this
_unlabelled_ sense.

A polytope is a _join_ if its vertices can be divided into two non-empty sets whose vectors
$vb(V)_i$ span complementary subspaces $W_1, W_2$ of $bb(R)^(d+1)$. Then the cone over
$P times {1}$ is the product of the cones spanned by the two parts. A facet of a product of two
cones is the product of a facet of one factor with the other factor; so every form $H_j$
vanishes on $W_1$ or on $W_2$. A combinatorial type is a _join_ if one of its realizations is
a join. An admissible projective transformation maps the vectors $vb(V)_i$ to positive multiples
of their images under a linear isomorphism, so the image of a join is a join; hence a
projectively unique type is a join iff one (equivalently, every) realization is.

== Realization spaces and the natural guess <sec-rs>

#definition(name: "Ziegler [Zie11]; [RSZ20, Def. 2.1]")[
  The _centered realization space_ $R0(cal(P)) subset bb(R)^(d n) times bb(R)^(d m)$ is the set of
  all pairs $(vb(w), vb(b)) = (vb(w)_1, ..., vb(w)_n, vb(b)_1, ..., vb(b)_m)$ such that $vb(w)_1, ..., vb(w)_n$ are the
  vertices of a realization $P$ of $cal(P)$ with $vb(0)$ in its interior, and
  $conv{vb(w)_i : i in F_j} = P inter {vb(y) : vb(b)_j dot vb(y) = 1}$ for all $j$.
]

So $(vb(w), vb(b))$ satisfies the $mu$ equations $vb(w)_i dot vb(b)_j = 1$, $i in F_j$, in $d(n + m)$
unknowns, and $R0(cal(P))$ is an open subset of their real zero set [RSZ20, Prop. 2.2]. The
projection to $vb(w)$ identifies $R0(cal(P))$ with the open set of realizations that have $vb(0)$ in
the interior [RSZ20, Rem. 5.2].

#definition(name: "[Zie11], there called the naive guess; [RSZ20, Def. 3.2]")[
  The _natural guess_ for the dimension of $R0(cal(P))$ is $NG(cal(P)) = d (n + m) - mu$.
]

*Projective transformations.* Let $(vb(w), vb(b)) in R0(cal(P))$ and $P$ its polytope; then
$H_j (vb(y), t) = t - vb(b)_j dot vb(y)$ are forms of its facets. If $Psi$ is admissible for $P$ and
$vb(0)$ is an interior point of $Psi(P)$, then $Psi(P)$ is given by a point
$Psi dot (vb(w), vb(b)) in R0(cal(P))$. The set of such classes $[Psi]$ is an open neighbourhood of the
identity in $"PGL"_(d+1)(bb(R))$, and $[Psi] |-> Psi dot (vb(w), vb(b))$ is the _orbit map_.

Centered realizations that are projectively equivalent to a given one are exactly the images of
its orbit map, so to compare $R0(cal(P))$ with the realizations modulo projective
transformations we need the size of the orbits. The next lemma shows that, except for joins,
different classes $[Psi]$ give different realizations.

#lemma[
  If $cal(P)$ is not a join, then the orbit map of every point of $R0(cal(P))$ is injective. If
  moreover $cal(P)$ is projectively unique, then $dim R0(cal(P)) = d(d+2)$.
] <lem-orbit-pre>

#proof[
  If $Psi dot (vb(w), vb(b)) = Psi' dot (vb(w), vb(b))$, then every $vb(V)_i$ is an eigenvector of
  $Psi^(-1) Psi'$, since the vertices are fixed. If this matrix had more than one eigenvalue,
  we could divide the eigenvalues into two non-empty sets, and the vertices accordingly; the
  two sets of vectors $vb(V)_i$ would lie in complementary sums of eigenspaces and together span
  $bb(R)^(d+1)$, so $P$ would be a join. Hence $Psi^(-1) Psi'$ is a scalar matrix. If $cal(P)$ is
  projectively unique, then $R0(cal(P))$ is the image of the orbit map of any of its points.
  This is an injective map from an open subset of $"PGL"_(d+1)(bb(R))$. The group is covered by
  finitely many charts with values in $bb(R)^(d(d+2))$ (one entry of the matrix is $1$), and in each
  chart the map is semialgebraic. An injective semialgebraic map preserves dimension
  [BCR98, Thm 2.8.8].
]

*Stresses and the Maxwell count.* The _Jacobian_ $J$ at $(vb(w), vb(b)) in R0(cal(P))$ is the
derivative of the map $(vb(w), vb(b)) |-> (vb(w)_i dot vb(b)_j - 1)_(i in F_j)$, a matrix with $mu$ rows and
$d(n+m)$ columns; the row of the incidence $i in F_j$ is the form
$(dot(vb(w)), dot(vb(b))) |-> dot(vb(w))_i dot vb(b)_j + vb(w)_i dot dot(vb(b))_j$, where
$dot(vb(w))_i, dot(vb(b))_j in bb(R)^d$ are velocities of the vertices and of the facet vectors. An _incidence stress_ is a linear
dependency of the rows; the stresses form a space of dimension $corank J$, and

$ corank J = mu - rk J, wide dim ker J = NG(cal(P)) + corank J . $ <eq-kernel-pre>

 For a matrix $Theta in bb(R)^((d+1) times (d+1))$ let
$tau(Theta) = (dot(vb(w)), dot(vb(b)))$ be defined by
$(dot(vb(w))_i, 0) = Theta vb(V)_i - nu_i vb(V)_i$ and $dot(H)_j = - H_j compose Theta + kappa_j H_j$, where
$dot(H)_j (vb(y), t) = - dot(vb(b))_j dot vb(y)$, $nu_i$ is the last coordinate of $Theta vb(V)_i$ and
$kappa_j$ is the coefficient of $t$ in $H_j compose Theta$; this is the derivative of the orbit map
at the identity in the direction $Theta$. On an incidence,
$dot(H)_j (vb(V)_i) + H_j (dot(vb(w))_i, 0) = -H_j (Theta vb(V)_i) + H_j (Theta vb(V)_i) = 0$, which is minus
the row of $J$ applied to $tau(Theta)$; so $tau(Theta) in ker J$. If $tau(Theta) = 0$, then every
$vb(V)_i$ is an eigenvector of $Theta$, and as in the proof of @lem-orbit-pre $Theta$ is a scalar
matrix if $cal(P)$ is not a join. So for a type that is not a join $ker J$ contains a subspace
of dimension $d(d+2)$, and by @eq-kernel-pre

$ corank J >= d(d+2) - NG(cal(P)) "at every realization." $ <eq-maxwell>

This is analogous to Maxwell's count for bar frameworks: the dimension of the space $ker J$ of infinitesimal
motions modulo the $d(d+2)$ trivial ones, minus the number of independent stresses, is $NG(cal(P)) - d(d+2)$.

== Slack ideals <sec-slack>

Let $P$ be a realization of $cal(P)$. Its _slack matrix_ is the $n times m$ matrix
$(H_j (vb(V)_i))$; its entries are non-negative and vanish exactly at the incidences, and it is
determined up to positive scalings of the columns by $P$. The _symbolic slack matrix_ is
obtained by replacing each non-zero entry by a variable $y_(i j)$, and the _slack ideal_ $I_cal(P)$
is the ideal of its $(d+2)$-minors, saturated by the product of the variables
[GMTW19, §2, eq. (4)]. It depends only on $cal(P)$. The _non-incidence graph_ is the bipartite graph on
the vertices and facets with an edge $i j$ for every pair with $i in.not F_j$; its toric ideal
$T_cal(P)$ is the kernel of the ring homomorphism $y_(i j) |-> r_i s_j$, with new variables $r_i$ for
the vertices and $s_j$ for the facets. The slack ideal is _graphic_ if
$I_cal(P) = T_cal(P)$ [GMTW20, Def. 4.3], and then we call the polytope graphic, as in [BGT22]. Graphic polytopes are projectively unique; more
precisely, a polytope is graphic iff it is projectively unique and its slack ideal is toric
[GMTW20, Thm 4.4]. The slack matrix of every realization of a graphic polytope arises from the one of $P$ by
multiplying rows and columns with positive numbers; since the labels are kept, graphic polytopes are
projectively unique in the labelled sense of @sec-faces.

== Order polytopes <sec-ord-def>

A _poset_ $Pi$ is a finite set with a partial order $<$. We write $x cov y$ if $y$ _covers_ $x$,
that is, $x < y$ and no element lies strictly between them; the _Hasse diagram_ is the graph on
$Pi$ whose edges are the cover relations. A _chain_ is a totally ordered subset, an _antichain_
a set of pairwise incomparable elements, and the _width_ of $Pi$ is the size of a largest
antichain. The poset is _ranked_ if there is a function $r: Pi -> bb(Z)$ with $r(y) = r(x) + 1$
whenever $x cov y$. A _filter_ is a subset $U subset.eq Pi$ such that $x in U$ and $x < y$ imply
$y in U$. The _dual_ poset has the reversed order.

#definition(name: "Stanley [Sta86, Def. 1.1]")[
  The _order polytope_ of $Pi$ is
  $ OO(Pi) = {vb(t) in [0,1]^Pi : t_x <= t_y "whenever" x < y}. $
]

It has dimension $d = abs(Pi)$. Its vertices are the indicator vectors $vb(1)_U$ of the filters
$U$ of $Pi$, and it has one facet for each cover relation, each minimal element and each maximal
element [Sta86, p. 10 and Cor. 1.3]:

$ t_x <= t_y thick (x cov y), quad t_x >= 0 thick (x "minimal"), quad
  t_x <= 1 thick (x "maximal"). $ <eq-ord-facets>

The vertex $vb(1)_U$ lies on the facet of $x cov y$ unless $x in.not U$ and $y in U$; it lies on
the facet of a minimal element $x$ unless $x in U$, and on the facet of a maximal element $x$
unless $x in.not U$. The order polytope of a chain with $d$ elements is a $d$-simplex, and the
order polytope of an antichain with $d$ elements is the $d$-cube.

For order polytopes the labelled and the unlabelled sense of projective uniqueness (@sec-faces)
agree. By @eq-ord-facets the slack matrix $S$ of $OO(Pi)$, with the forms given there, has entries $0$ and $1$.
Let $OO(Pi)$ be projectively unique in the unlabelled sense, and let $P'$ be a realization of its
labelled type. Then $P'$ is a projective image of $OO(Pi)$ that may permute the labels, so the slack
matrix of $P'$ is $D_1 S' D_2$ with diagonal matrices $D_1, D_2$ with positive entries and a $0\/1$ matrix $S'$,
which arises from $S$ by permuting rows and columns. The matrices $S$ and $S'$ have their zeros at the same places, namely
at the incidences of the labelled type, so $S' = S$. Hence the slack matrices of $P'$ and $OO(Pi)$ agree up to positive factors
of the rows and columns, and there is a projective transformation from $OO(Pi)$ to $P'$ that
respects the labels.

More generally, an antichain $A$ of $Pi$ gives a face of $OO(Pi)$ that is a cube of dimension
$abs(A)$. Let $U$ be the set of elements that are greater than some element of $A$, and consider
the face on which $t_x = 1$ for $x in U$ and $t_x = 0$ for $x in.not U union A$. The coordinates
$t_a$, $a in A$, are free in $[0,1]$ on this face, since an element below $a in A$ is neither in
$U$ nor in $A$, and every element above $a$ is in $U$. Its vertices are the indicator vectors of the filters $U union B$ with $B subset.eq A$.
