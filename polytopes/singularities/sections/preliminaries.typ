#import "../preamble.typ": *
#import "../figures/gale-diagram.typ": fig-gale-diagram

#set enum(numbering: "(1)")

= Preliminaries <sec-prelim>

We fix the notation and collect the facts on realization spaces that we use. Every fact is
proved here or cited. For polytopes we follow [Zie95]; the centered realization space and
the natural guess are taken from [RSZ20].

== Polytopes and face numbers <sec-faces>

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
$dim G_s = k_s$; we write $f_(0,3)$ for $f_({0,3})$. Throughout this text

$ n = f_0, wide m = f_(d-1), wide mu = f_(0,d-1) = sum_(j=1)^m abs(F_j), $

so $mu$ is the number of vertex–facet incidences.

*Constructions.* We write $pyr(Q)$ for the pyramid over a polytope $Q$ and $bipyr(Q)$ for
a bipyramid: the convex hull of $Q$ and two apexes $vb(a)^+$, $vb(a)^-$ on different sides of the
hyperplane of $Q$ such that the segment $vb(a)^+ vb(a)^-$ meets the relative interior of $Q$; its
facets are the pyramids over the facets of $Q$ with apex $vb(a)^+$ or $vb(a)^-$. A polytope is
_simplicial_ if all its facets are simplices, and _simple_ if every vertex lies on exactly
$d$ facets. For a $k$-face $G$ the _quotient_ $P \/ G$ is a $(d-k-1)$-polytope whose face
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

== Realization spaces and the natural guess <sec-rs>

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
] <prop-rzero-pre>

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
  $bb(R)^m_(>= 0)$. The affine map $vb(y) |-> (1 - vb(b)_j dot vb(y))_j$ maps $vb(w)_i$ to the #box[$i$-th] row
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
  $ NG(cal(P)) = d (n + m) - mu = d (f_0 + f_(d-1)) - f_(0,d-1) . $ <eq-ng>
]

Polar types have the same natural guess.

The count is exact for $d = 3$: at every realization the incidence equations are
independent, and $R0(cal(P))$ is a smooth manifold of dimension $NG(cal(P)) = f_1 + 6$
(Legendre–Steinitz; see [RSZ20, Cor. 4.10] and @ex-peel-three below); here
$NG = 3 (f_0 + f_2) - 2 f_1 = f_1 + 6$ by $mu = f_(0,2) = 2 f_1$ and Euler's formula. For
$d >= 4$ it is not: for the bipyramid over the triangular prism, with $8$ vertices, $10$ facets and
$4 dot 4 + 6 dot 5 = 46$ incidences, $NG = 4 dot 18 - 46 = 26$,
and $R0$ is a smooth manifold of dimension $27$ [RSZ20, Prop. 5.4, the polytope $P_2$]. It can also
be smaller (@sec-ng), although every irreducible component of the complex zero set of the
incidence equations has dimension at least $NG(cal(P))$ (@prop-smooth-pre).

*Projective transformations.* A matrix $Psi in "GL"_(d+1)(bb(R))$ defines the projective
transformation $vb(y) |-> pi(Psi (vb(y), 1))$ of $bb(R)^d$, where $pi(vb(z), t) = vb(z) \/ t$. It is
_admissible_ for a polytope $P$ if the last coordinate of $Psi(vb(y), 1)$ is positive for all
$vb(y) in P$. Then the image $Psi(P)$ is a polytope, and $Psi$ maps the faces of $P$ to the faces of
$Psi(P)$ [Zie95, §2.6]. Proportional matrices define the same transformation, so the
projective transformations form the group $"PGL"_(d+1)(bb(R))$ of dimension
$(d+1)^2 - 1 = d(d+2)$. Two realizations $P, P'$ of $cal(P)$ are _projectively equivalent_ if
there is a projective transformation, admissible for $P$, that maps $vb(w)_i$ to $vb(w)'_i$ for all
$i$. The type $cal(P)$ is _projectively unique_ if any two of its realizations are
projectively equivalent. The set of realizations modulo projective equivalence, with the
quotient topology of $RR(cal(P))$, is the _projective realization space_ $Rpr(cal(P))$.
Since the labelling is part of a realization, a type is projectively unique iff
$Rpr(cal(P))$ is a point.

Let $vb(x) = (vb(w), vb(b)) in R0(cal(P))$ and $P = P(vb(x))$, and let

$ vb(V)_i = (vb(w)_i, 1) in bb(R)^(d+1), wide H_j (vb(y), t) = t - vb(b)_j dot vb(y), $

so that $H_j$ is a linear form on $bb(R)^(d+1)$ with $H_j (vb(V)_i) = 0$ for $i in F_j$ and
$H_j (vb(V)_i) > 0$ for $i in.not F_j$. If $Psi$ is admissible for $P$ and $vb(0)$ is an interior point
of $Psi(P)$, then $Psi(P)$ is given by a point $Psi dot vb(x) = (vb(w)', vb(b)') in R0(cal(P))$, and

$ vb(V)'_i = lambda_i Psi vb(V)_i, wide H'_j = kappa_j H_j compose Psi^(-1) wide "with" lambda_i > 0, thick kappa_j > 0 . $ <eq-proj-pre>

For $vb(V)'_i$ this is the definition of $Psi(vb(w)_i)$. The form $H_j compose Psi^(-1)$ vanishes on the
$vb(V)'_i$ with $i in F_j$ and is positive on the others, and $H'_j$ is the form with these
properties and with coefficient $1$ at $t$. The set $cal(N)_x$ of all such classes
$[Psi] in "PGL"_(d+1)(bb(R))$ is an open semialgebraic neighbourhood of the identity, and
$[Psi] |-> Psi dot vb(x)$ is a continuous semialgebraic map $cal(N)_x -> R0(cal(P))$, the _orbit map_.

Centered realizations that are projectively equivalent to a given one are exactly the images of
its orbit map, so to compare $R0(cal(P))$ with the realizations modulo projective
transformations we need the size of the orbits. The next lemma shows that, except for joins,
different elements of $cal(N)_x$ give different realizations.

#lemma[
  Let $vb(x) in R0(cal(P))$. If $cal(P)$ is not a join, then the orbit map
  $cal(N)_x -> R0(cal(P))$ is injective. If $cal(P)$ is a join, then there is a one-parameter group
  of projective transformations that fix all vertices of $P(vb(x))$.
] <lem-orbit-pre>

#proof[
  If $Psi dot vb(x) = Psi' dot vb(x)$, then by @eq-proj-pre every $vb(V)_i$ is an eigenvector of
  $Psi^(-1) Psi'$. Suppose that this matrix has more than one eigenvalue. Divide the eigenvalues
  into two non-empty sets, and the vertices accordingly. The two sets of vectors $vb(V)_i$ lie
  in complementary sums of eigenspaces and together span $bb(R)^(d+1)$, so $P$ is a join.
  Hence, if $cal(P)$ is not a join, $Psi^(-1) Psi'$ is a scalar matrix and $[Psi] = [Psi']$. If $P$ is a join
  with subspaces $W_1, W_2$, then the maps that are the identity on $W_1$ and $s > 0$ times
  the identity on $W_2$ are admissible and fix all vertices.
]

For a type that is not a join, the orbits are therefore semialgebraic sets of dimension
$d(d+2)$, and we call the number $dim_(vb(x)) R0(cal(P)) - d(d+2)$ the _dimension of the
realization space modulo projective transformations_ at $vb(x)$: the local dimension of
$R0(cal(P))$ at $vb(x)$ minus the dimension of the orbits, that is, the number of parameters
of the realizations near $vb(x)$ that are not accounted for by projective transformations. If $cal(P)$ is projectively unique and not a join, then the orbit
map of any point is a semialgebraic bijection from $cal(N)_x$ onto $R0(cal(P))$, and therefore
[BCR98, Thm 2.8.8]

$ dim R0(cal(P)) = d(d+2). $ <eq-pu-dim>

In this case $R0(cal(P))$ is a smooth submanifold of $bb(R)^(d(n+m))$ of dimension $d(d+2)$. Indeed,
a semialgebraic set of dimension $k$ is a smooth submanifold of dimension $k$ near some of
its points [BCR98, §2.9]. For $vb(x), vb(x)' in R0(cal(P))$ there is a projective transformation
$Psi$ with $Psi dot vb(x) = vb(x)'$, and by @eq-proj-pre the map $vb(y) |-> Psi dot vb(y)$ is a
diffeomorphism between neighbourhoods of $vb(x)$ and $vb(x)'$ in $bb(R)^(d(n+m))$ that maps
$R0(cal(P))$ to itself. So $R0(cal(P))$ is a smooth submanifold near every point.

== The Jacobian and incidence stresses <sec-jac>

Let $vb(x) = (vb(w), vb(b)) in R0(cal(P))$. The _Jacobian_ $J = J_x$ is the derivative of $Phi$ at $vb(x)$, a
matrix with $mu$ rows and $d(n + m)$ columns. The row of the incidence $i in F_j$ is the
linear form

$ (dot(vb(w)), dot(vb(b))) |-> dot(vb(w))_i dot vb(b)_j + vb(w)_i dot dot(vb(b))_j . $ <eq-jac-pre>

Here a tangent vector $(dot(vb(w)), dot(vb(b))) in (bb(R)^d)^n times (bb(R)^d)^m = bb(R)^(d(n+m))$ (the domain of $J$, which
contains $ker J$) is a family of velocities of the vertices and of the facet vectors, as along a curve $(vb(w) + epsilon dot(vb(w)), vb(b) + epsilon dot(vb(b)))$; the form is the derivative of $vb(w)_i dot vb(b)_j - 1$ in this direction.

The elements of $ker J_x$ are the _infinitesimal motions_ of $vb(x)$, and we call $ker J_x$ the
_tangent space of the incidence equations_ at $vb(x)$. It contains the Zariski tangent space at $vb(x)$
of the real algebraic set defined by $Phi = 0$, and it can be larger. An _incidence stress_
(for short: a _stress_) of $vb(x)$ is a linear dependency of the rows of $J_x$: a vector
$omega = (omega_(i j))_(i in F_j) in bb(R)^mu$ with $omega^top J_x = 0$. We write $Omega(vb(x))$
for the space of stresses and

$ c(vb(x)) = dim Omega(vb(x)) = mu - rk J_x = corank J_x, \
  "so that" quad dim ker J_x = NG(cal(P)) + c(vb(x)) . $ <eq-kernel-pre>

The realization $vb(x)$ is _unobstructed_ if $c(vb(x)) = 0$, that is, if the incidence equations
are independent at $vb(x)$.

#lemma[
  A vector $omega in bb(R)^mu$ is a stress of $vb(x) = (vb(w), vb(b))$ iff

  $ sum_(j : i in F_j) omega_(i j) vb(b)_j = 0 "for every vertex" i, wide
    sum_(i in F_j) omega_(i j) vb(w)_i = 0 "for every facet" j. $ <eq-stress>

  A stress satisfies $sum_j omega_(i j) = 0$ for every $i$ and $sum_i omega_(i j) = 0$ for
  every $j$. Hence @eq-stress is equivalent to the homogeneous form

  $ sum_(j : i in F_j) omega_(i j) H_j = 0 "for every vertex" i, wide
    sum_(i in F_j) omega_(i j) vb(V)_i = 0 "for every facet" j. $ <eq-hom-pre>
] <lem-stress-pre>

#proof[
  By @eq-jac-pre,
  $omega^top J_x (dot(vb(w)), dot(vb(b))) = sum_i dot(vb(w))_i dot (sum_j omega_(i j) vb(b)_j) + sum_j dot(vb(b))_j dot (sum_i omega_(i j) vb(w)_i)$.
  This vanishes for all $(dot(vb(w)), dot(vb(b)))$ iff @eq-stress holds. If it holds, then
  $sum_j omega_(i j) = vb(w)_i dot sum_j omega_(i j) vb(b)_j = 0$, because $vb(w)_i dot vb(b)_j = 1$ on the
  incidences, and in the same way $sum_i omega_(i j) = 0$. These sums are the coefficient of
  $t$ in $sum_j omega_(i j) H_j$ and the last coordinate of $sum_i omega_(i j) vb(V)_i$.
]

So the #box[$i$-th] row of a stress is a linear dependency of the forms of the facets through
the vertex $i$, and its #box[$j$-th] column is a linear dependency of the vertices of $F_j$. In
particular a stress vanishes on the incidences of a vertex that lies on exactly $d$ facets and of a simplex facet.

#lemma[
  (1) Let $vb(V)'_i = lambda_i Psi vb(V)_i$ and $H'_j = kappa_j H_j compose Psi^(-1)$ with
  $Psi in "GL"_(d+1)(bb(R))$ and non-zero numbers $lambda_i, kappa_j$. Then
  $omega |-> (omega_(i j) \/ (lambda_i kappa_j))$ maps the solutions of @eq-hom-pre for $(vb(V), H)$
  bijectively to the solutions for $(vb(V)', H')$. In particular $c(Psi dot vb(x)) = c(vb(x))$:
  projectively equivalent realizations have the same number of stresses.
  (2) Transposition $omega |-> omega^top$ is an isomorphism from $Omega(vb(w), vb(b))$ to
  $Omega(vb(b), vb(w))$, the stresses of the polar polytope.
] <lem-inv-pre>

#proof[
  (1) $sum_j (omega_(i j) \/ (lambda_i kappa_j)) H'_j = lambda_i^(-1) (sum_j omega_(i j) H_j) compose Psi^(-1)$
  and $sum_i (omega_(i j) \/ (lambda_i kappa_j)) vb(V)'_i = kappa_j^(-1) Psi (sum_i omega_(i j) vb(V)_i)$. The
  statement on $Psi dot vb(x)$ follows from @eq-proj-pre. (2) The system @eq-stress is symmetric
  in $vb(w)$ and $vb(b)$.
]

By (1), the space of solutions of @eq-hom-pre is defined, up to isomorphism, for every
realization $P$ of $cal(P)$, centered or not, with any linear forms $H_j$ that vanish on
$F_j$ and are positive on the other vertices. We write $Omega(P)$ for it and
$c(P) = dim Omega(P)$.

#proposition[
  Let $vb(x) in R0(cal(P))$, $N = d(n + m)$, and let $Z subset bb(C)^N$ be the complex zero set
  of $Phi$.
  + If $c(vb(x)) = 0$, then $R0(cal(P))$ is near $vb(x)$ a smooth manifold of dimension $NG(cal(P))$
    [RSZ20, Thm 3.8].
  + In general $dim_(vb(x)) R0(cal(P)) <= dim ker J_x = NG(cal(P)) + c(vb(x))$ [RSZ20, Rem. 3.9].
  + Every irreducible component of $Z$ has dimension at least $NG(cal(P))$. If $Z$ is a
    complex submanifold of $bb(C)^N$ near $vb(x)$, then $R0(cal(P))$ is near $vb(x)$ a real analytic
    manifold of dimension $dim_(vb(x)) Z >= NG(cal(P))$.
  Consequently, if $dim_(vb(x)) R0(cal(P)) < NG(cal(P))$, then $c(vb(x)) >= 1$ and $Z$ is not a
  submanifold near $vb(x)$: every such realization is a singular point of the complex incidence
  variety.
] <prop-smooth-pre>

#proof[
  (1) is the implicit function theorem, since $R0(cal(P))$ is open in $Phi^(-1)(0)$
  (@prop-rzero-pre). (2) Choose $r = rk J_x$ incidences whose rows are independent. Near
  $vb(x)$ their common zero set is a manifold of dimension $N - r$ that contains $R0(cal(P))$.
  (3) The first statement is the affine dimension theorem [Har77, Prop. I.7.1], applied to
  the $mu$ hypersurfaces $vb(w)_i dot vb(b)_j = 1$. Let $Z$ be a submanifold of dimension $k$ near
  $vb(x)$. Since $Phi$ has real coefficients, $Z$ and its tangent space at $vb(x)$ are invariant
  under complex conjugation; so the tangent space is the complexification of a real
  subspace of dimension $k$, and near $vb(x)$ the set $Z$ is the graph of a holomorphic map $G$
  from $k$ of the coordinates to the other $N - k$. The conjugate of $G(overline(vb(u)))$ has the
  same graph, so $G$ is real on real points, and $Z inter bb(R)^N = Phi^(-1)(0)$ is near
  $vb(x)$ the graph of $G$ over $bb(R)^k$.
]

*Trivial motions.* Differentiating the orbit map at the identity gives infinitesimal
motions. For a matrix $A in bb(R)^((d+1) times (d+1))$ let
$tau_x (A) = (dot(vb(w)), dot(vb(b)))$ be defined by

$ (dot(vb(w))_i, 0) = A vb(V)_i - lambda_i vb(V)_i, wide
  dot(H)_j = - H_j compose A + kappa_j H_j, wide "where" dot(H)_j (vb(y), t) = - dot(vb(b))_j dot vb(y), $

and where $lambda_i$ is the last coordinate of $A vb(V)_i$ and $kappa_j$ the coefficient of
$t$ in $H_j compose A$. On an incidence,
$dot(H)_j (vb(V)_i) + H_j (dot(vb(w))_i, 0) = -H_j (A vb(V)_i) + H_j (A vb(V)_i) = 0$, and the left-hand side
is minus the form @eq-jac-pre; so $tau_x (A) in ker J_x$. The elements of
$triv_x = tau_x (bb(R)^((d+1) times (d+1)))$ are the _trivial motions_. If $tau_x (A) = 0$,
then every $vb(V)_i$ is an eigenvector of $A$, and as in the proof of @lem-orbit-pre $A$ is a
scalar matrix if $cal(P)$ is not a join. So for a type that is not a join
$dim triv_x = d(d+2)$, and with @eq-kernel-pre we get the count

$ dim (ker J_x \/ triv_x) - dim Omega(vb(x)) = NG(cal(P)) - d(d+2) . $ <eq-maxwell>

We call $dim (ker J_x \/ triv_x)$ the number of _infinitesimal moduli_ of $vb(x)$. The
identity @eq-maxwell has the form of Maxwell's rule for bar frameworks: moduli minus
stresses is a number that depends only on the combinatorial type. In particular
$c(vb(x)) >= d(d+2) - NG(cal(P))$ at every realization of a type that is not a join.

== Second order <sec-second>

Let $vb(x) in R0(cal(P))$, $K = ker J_x$ and $omega in Omega(vb(x))$. The _second-order form_ of
$omega$ is the quadratic form

$ Q_omega (dot(vb(w)), dot(vb(b))) = sum_(i in F_j) omega_(i j) thin dot(vb(w))_i dot dot(vb(b))_j $

on $bb(R)^(d n) times bb(R)^(d m)$, with symmetric bilinear form $B_omega$. The _tangent cone_
of a set $X subset bb(R)^N$ at $vb(x) in X$ is the set of all limits $lim t_k (vb(x)_k - vb(x))$ with
$vb(x)_k in X$, $vb(x)_k -> vb(x)$ and $t_k > 0$; it is a closed cone, and the tangent space if $X$ is a
$C^1$ submanifold near $vb(x)$.

#proposition[
  Let $vb(x) in R0(cal(P))$ and $K = ker J_x$.
  + $Q_omega (vb(x)' - vb(x)) = 0$ for all $vb(x)' in Phi^(-1)(0)$ and all $omega in Omega(vb(x))$.
  + The tangent cone of $R0(cal(P))$ at $vb(x)$ is contained in
    $ hat(C)_x = {vb(u) in K : Q_omega (vb(u)) = 0 "for all" omega in Omega(vb(x))}. $
  + $B_omega (vb(u), vb(v)) = 0$ for all $vb(u) in K$, $vb(v) in triv_x$ and $omega in Omega(vb(x))$. So
    the forms $Q_omega |_K$ are defined on $K \/ triv_x$.
  + Let $vb(u) in hat(C)_x$ be such that the linear map
    $K -> Omega(vb(x))^*$, $vb(v) |-> (omega |-> B_omega (vb(u), vb(v)))$, is onto. Then there is an analytic
    arc $epsilon |-> vb(x) + epsilon vb(u) + O(epsilon^2)$ in $R0(cal(P))$. In particular $vb(u)$ lies in
    the tangent cone.
  Consequently the tangent cone at $vb(x)$ equals $hat(C)_x$ if the vectors $vb(u)$ as in (4) are
  dense in $hat(C)_x$.
] <prop-second-pre>

#proof[
  The map $Phi$ is quadratic: $Phi(vb(x) + vb(h)) = J_x vb(h) + beta(vb(h))$ for all $vb(h) = (dot(vb(w)), dot(vb(b)))$,
  where $beta(vb(h)) = (dot(vb(w))_i dot dot(vb(b))_j)_(i in F_j)$.
  (1) Pair this identity for $vb(h) = vb(x)' - vb(x)$ with $omega$; then $omega^top J_x = 0$ and
  $omega^top beta(vb(h)) = Q_omega (vb(h))$.

  (2) Let $vb(u) = lim t_k vb(h)_k$ with $vb(x) + vb(h)_k in R0(cal(P))$, $vb(h)_k -> vb(0)$. Then
  $Q_omega (t_k vb(h)_k) = 0$ by (1), so $Q_omega (vb(u)) = 0$. The map $beta$ is the restriction of
  a bilinear map $beta(vb(h), vb(h)')$ to the diagonal, and
  $J_x (t_k vb(h)_k) = - t_k beta(vb(h)_k) = - beta(t_k vb(h)_k, vb(h)_k) -> - beta(vb(u), vb(0)) = vb(0)$.

  (3) Write $vb(u) = (dot(vb(w)), dot(vb(b)))$, $dot(vb(V))_i = (dot(vb(w))_i, 0)$,
  $dot(H)_j (vb(y), t) = - dot(vb(b))_j dot vb(y)$, and $vb(v) = tau_x (A)$ with $lambda_i, kappa_j$ as above.
  Then
  $ -2 B_omega (vb(u), vb(v)) = sum_(i in F_j) omega_(i j) (dot(H)_j (A vb(V)_i) - lambda_i dot(H)_j (vb(V)_i)
    - H_j (A dot(vb(V))_i) + kappa_j H_j (dot(vb(V))_i)). $
  The first and the third term vanish after summation over $i$, respectively $j$, by
  @eq-hom-pre. Since $vb(u) in K$, $dot(H)_j (vb(V)_i) = - H_j (dot(vb(V))_i)$ on incidences, and the two
  other terms give $sum omega_(i j) (lambda_i + kappa_j) H_j (dot(vb(V))_i)$. Here
  $sum_j omega_(i j) H_j = 0$, and
  $sum_i omega_(i j) H_j (dot(vb(V))_i) = - dot(H)_j (sum_i omega_(i j) vb(V)_i) = 0$.

  (4) Let $pi$ be a linear projection of $bb(R)^mu$ onto the image of $J_x$; its kernel is a
  complement of $im J_x = Omega(vb(x))^perp$, so $omega^top vb(z) = 0$ for all $omega in Omega(vb(x))$ and
  $vb(z) in ker pi$ imply $vb(z) = vb(0)$. Near $vb(x)$ the
  zero set of $pi Phi$ is a manifold with tangent space $K$; we parametrize it by
  $vb(k) |-> vb(y)(vb(k)) = vb(x) + vb(k) + psi(vb(k))$, $vb(k) in K$, with $psi$ analytic and
  $psi(vb(k)) = O(abs(vb(k))^2)$. By (1), a point $vb(y)(vb(k))$ near $vb(x)$ lies in $Phi^(-1)(0)$ iff
  $phi(vb(k)) := (omega |-> Q_omega (vb(k) + psi(vb(k)))) in Omega(vb(x))^*$ vanishes, and
  $phi(vb(k)) = q(vb(k)) + O(abs(vb(k))^3)$ with $q(vb(k)) = (omega |-> Q_omega (vb(k)))$. The map
  $F(epsilon, vb(v)) = epsilon^(-2) phi(epsilon (vb(u) + vb(v)))$ is analytic with $F(0, vb(v)) = q(vb(u) + vb(v))$,
  $F(0, vb(0)) = 0$, and its derivative in $vb(v)$ at $(0, vb(0))$ is $2 B(vb(u), dot)$, which is onto. By
  the implicit function theorem, applied on a complement of the kernel of this derivative in $K$, there is an analytic $vb(v)(epsilon)$ with $vb(v)(0) = vb(0)$ and
  $F(epsilon, vb(v)(epsilon)) = 0$, and $epsilon |-> vb(y)(epsilon (vb(u) + vb(v)(epsilon)))$ is the arc. The
  last statement holds because the tangent cone is closed.
]

The map $q = (Q_omega)_omega : K -> Omega(vb(x))^*$ is the quadratic obstruction of Brysiewicz
and Sinn, who use it for upper bounds on local dimensions [BS26, Thm 2.1, Cor. 2.2]. We
use (2)–(4) in @sec-cell for the tangent cone at the regular $24$-cell.

== Flag peeling and towers <sec-peel>

The Degeneracy Criterion of [RSZ20, Thm 3.17] shows that the Jacobian has full rank by
making it block triangular. We use it in the following combinatorial form. Let $d >= 3$.

#definition[
  A set $N$ of vertices of a facet of $cal(P)$ is _flag-independent_ if $abs(N) <= 3$, or if
  $N = N' union {i}$, where $N'$ is flag-independent and $i$ does not lie in the smallest
  face that contains $N'$. A set $N$ of facets through a vertex is _flag-independent_ if
  $abs(N) <= 3$, or if $N = N' union {F}$, where $N'$ is flag-independent and $F$ does not
  contain the intersection of the facets in $N'$.

  The _incidence graph_ $I(cal(P))$ is the bipartite graph on the vertices and facets of
  $cal(P)$ with the incidences as edges. Let $E$ be a set of incidences. A _peeling order_ of
  $I(cal(P)) - E$ is an ordering $z_1, ..., z_(n+m)$ of the nodes such that for every $l$ the
  set $N_l$ of the neighbours of $z_l$ in $I(cal(P)) - E$ among $z_1, ..., z_(l-1)$ is
  flag-independent. The type $cal(P)$ is _flag-peelable_ if $I(cal(P))$ has a peeling order,
  and _of class $cal(C)_k$_ if $I(cal(P)) - E$ has one for some set $E$ of $k$ incidences.
]

In other words, the graph can be emptied by deleting, one at a time, a node whose
remaining neighbours form a flag-independent set; the peeling order is the reverse order.
Subsets of flag-independent sets are flag-independent, so $cal(C)_0 subset cal(C)_1 subset dots.c$,
and $cal(C)_0$ is the class of flag-peelable types.

#lemma[
  Let $(vb(w), vb(b)) in R0(cal(P))$. If $N$ is a flag-independent set of vertices of a facet, then
  the vectors $vb(w)_i$, $i in N$, are linearly independent. If $N$ is a flag-independent set
  of facets through a vertex, then the vectors $vb(b)_j$, $F_j in N$, are linearly independent.
] <lem-flag-pre>

#proof[
  The vertices of a facet lie in a hyperplane that does not contain $vb(0)$, so they are
  linearly independent iff they are affinely independent. Three vertices of a polytope are
  not collinear. If $N = N' union {i}$ and $G$ is the smallest face that contains $N'$, then
  $G$ is the intersection of $P$ with its affine hull, which contains the affine hull of
  $N'$ and not $vb(w)_i$. The statement for facets is the statement for the vertices of the
  polar polytope.
]

#proposition[
  Let $cal(P)$ be of class $cal(C)_k$, with a set $E$ of $k$ incidences and a peeling order of
  $I(cal(P)) - E$. Let $Z_E subset bb(C)^(d n) times bb(C)^(d m)$ be the set of all complex
  $(vb(w), vb(b))$ that satisfy the incidence equations $vb(w)_i dot vb(b)_j = 1$ not in $E$ and for which,
  for every $l$, the vectors of the nodes in $N_l$ are linearly independent. Then:
  + $Z_E$ is a smooth irreducible quasi-affine variety of dimension $NG(cal(P)) + k$, and
    the Jacobian of the incidence equations not in $E$ has full rank at every point of
    $Z_E$.
  + $R0(cal(P))$ is contained in the set $Z_E (bb(R))$ of real points, which is a real
    manifold of dimension $NG(cal(P)) + k$, and $R0(cal(P))$ is an open subset of the common
    zero set in $Z_E (bb(R))$ of the $k$ functions $vb(w)_i dot vb(b)_j - 1$, $(i, j) in E$.
  + $c(vb(x)) <= k$ for every $vb(x) in R0(cal(P))$.
  + If $dim_(vb(x)) R0(cal(P)) = NG(cal(P)) + k$ for some realization $vb(x)$, then $R0(cal(P))$ is an
    open subset of $Z_E (bb(R))$: a smooth manifold of dimension $NG(cal(P)) + k$, and
    $c(vb(x)) = k$ at every realization.
  In particular, if $cal(P)$ is flag-peelable, then every realization of $cal(P)$ is
  unobstructed, and $R0(cal(P))$ is a smooth manifold of dimension $NG(cal(P))$.
] <prop-tower-pre>

We call $Z_E$ the _tower_ of the peeling order.

#proof[
  Assign every incidence not in $E$ to its later node in the peeling order. An equation
  assigned to $z_l$ reads $vb(y) dot vb(z) = 1$, where $vb(y)$ is the vector of $z_l$ and $vb(z)$ the
  vector of a node in $N_l$. Let $Z^l$ be the set of all values of the vectors of
  $z_1, ..., z_l$ that satisfy the equations assigned to these nodes and the independence
  conditions for $N_1, ..., N_l$. Then $Z^l$ is the set of pairs $(vb(z), vb(y))$, where $vb(z)$ lies in
  the Zariski open subset of $Z^(l-1)$ on which the vectors of $N_l$ are independent, and
  $vb(y)$ solves an inhomogeneous linear system with these vectors as rows. Where a fixed
  maximal minor of the system is not zero, Cramer's rule identifies the solutions with
  $("open subset of" Z^(l-1)) times bb(C)^(d - abs(N_l))$. These open sets cover $Z^l$, each of them is irreducible, and any two of them meet, because
  they are the preimages of non-empty open subsets of the irreducible variety $Z^(l-1)$. By induction $Z^l$ is smooth and
  irreducible of dimension $sum_(l' <= l) (d - abs(N_(l')))$, or empty. For $l = n + m$ we get
  $Z_E$, of dimension $d(n + m) - (mu - k) = NG(cal(P)) + k$. It is not empty, because it
  contains $R0(cal(P))$ by @lem-flag-pre. With the nodes and the equations in this order
  the Jacobian of the equations not in $E$ is block triangular, and the diagonal block of
  $z_l$ has the vectors of $N_l$ as rows; so it has full rank on $Z_E$. This proves (1), and
  (2) follows with the implicit function theorem and @prop-rzero-pre. For (3), $J_x$ has
  $mu - k$ independent rows. The last statement is the case $k = 0$ of (2) and (3).

  (4) By hypothesis the common zero set in $Z_E (bb(R))$ of the $k$ functions of (2) has the
  dimension of $Z_E (bb(R))$ at $vb(x)$. A semialgebraic subset of full dimension of a manifold
  contains a non-empty open subset $U$ of it [BCR98, §2.8]. The $k$ functions are polynomials;
  they vanish on $U$, hence on an open subset of the complex manifold $Z_E$ (in local
  holomorphic coordinates that are real on $Z_E (bb(R))$, a holomorphic function that vanishes
  on an open subset of $bb(R)^N$ vanishes on an open subset of $bb(C)^N$), and therefore on
  $Z_E$, because a smooth irreducible variety is connected. Hence $R0(cal(P))$ is an open
  subset of $Z_E (bb(R))$, and $dim ker J_x >= NG(cal(P)) + k$ gives $c(vb(x)) >= k$ at every
  realization.
]

#example[
  For a $3$-polytope the incidence graph is planar: place a node in every face and
  join it to the vertices of the face. A planar bipartite graph with $v >= 3$ nodes has at most
  $2v - 4$ edges, so every subgraph has a node of degree at most $3$ [RSZ20, Prop. 4.9]. Since
  every set of at most three nodes is flag-independent, every $3$-polytope is flag-peelable.

  Let $cal(P)$ be the bipyramid over the triangular prism, with prism vertices
  $vb(A)_r, vb(B)_r$, $r in bb(Z) \/ 3$, quadrilaterals $G_r = vb(A)_r vb(A)_(r+1) vb(B)_(r+1) vb(B)_r$ and apexes
  $vb(a)^(plus.minus)$. The four tetrahedral facets can be deleted, and then the two apexes, which
  have three remaining neighbours each. Of the remaining nodes, each facet
  $F_r^(plus.minus) = conv(G_r union {vb(a)^(plus.minus)})$ has the four vertices of $G_r$ as neighbours, and
  each prism vertex has four facets that all contain the edge $vb(A)_r vb(B)_r$; these sets are not
  flag-independent, and no node can be deleted. After deleting the incidence
  $(vb(A)_1, F_1^+)$ one can delete $vb(A)_1$, then $F_1^(plus.minus)$ and $F_3^(plus.minus)$, then $vb(A)_2$, then
  $F_2^(plus.minus)$, and then the remaining vertices. So $cal(P)$ is of class $cal(C)_1$, and
  $c(vb(x)) <= 1$ at every realization. Since $R0(cal(P))$ is a manifold of dimension $27 > 26 = NG(cal(P))$
  [RSZ20, Prop. 5.4], @prop-smooth-pre (2) gives $c(vb(x)) = 1$ at every realization.
] <ex-peel-three>

== Gale diagrams <sec-gale>

Let $P$ be a $d$-polytope with vertices $vb(w)_1, ..., vb(w)_n$ and $vb(V)_i = (vb(w)_i, 1)$. The linear
dependencies $alpha in bb(R)^n$, $sum_i alpha_i vb(V)_i = 0$, form a space of dimension
$n - d - 1$. A _Gale transform_ of $P$ is a sequence $vb(g)_1, ..., vb(g)_n in bb(R)^(n-d-1)$ of
vectors, the rows of a matrix whose columns form a basis of this space
[Grü03, §5.4], [Zie95, Lect. 6]. It is determined by $P$ up to a linear automorphism of
$bb(R)^(n-d-1)$, and $sum_i vb(g)_i = 0$. Since the row space of the matrix $(vb(V)_1, ..., vb(V)_n)$ is
the orthogonal complement of the space of dependencies, we have for $alpha in bb(R)^n$:

$ sum_i alpha_i vb(g)_i = 0 quad <==> quad "there is a linear form" H "on" bb(R)^(d+1) "with" alpha_i = H(vb(V)_i) "for all" i. $ <eq-gale-pre>

A _coface_ of $P$ is the complement of the vertex set of a face, and a _cofacet_ is the
complement of a facet. A _positive circuit_ of $(vb(g)_i)$ is a minimal non-empty set $S$ of
indices with $0 in relint conv{vb(g)_i : i in S}$. We use the following four facts.

- *(G1)* A non-empty set $S$ of indices is a coface of a proper face of $P$ iff $0 in relint conv{vb(g)_i : i in S}$. The
  cofacets are the positive circuits. The vertex $i$ is the apex of a pyramid iff $vb(g)_i = 0$.
- *(G2)* The set of cofacets determines the labelled face lattice of $P$ (@sec-faces).
- *(G3)* A sequence $vb(g)_1, ..., vb(g)_n in bb(R)^(n-d-1)$ with $sum_i vb(g)_i = 0$ is a Gale transform
  of a $d$-polytope with $n$ vertices iff every open linear half-space contains at least
  two of the $vb(g)_i$ (counted with repetition).
- *(G4)* Let $(vb(g)_i)$ and $(vb(g)'_i)$ be Gale transforms of polytopes $P$ and $P'$. Then $P$
  and $P'$ are projectively equivalent, with $vb(w)_i |-> vb(w)'_i$, iff there are a linear
  automorphism $T$ and numbers $rho_i > 0$ with $vb(g)'_i = rho_i T vb(g)_i$ for all $i$.

#proof[
  (G1) $[n] without S$ is the vertex set of a face iff there is a form $H$ with
  $H(vb(V)_i) = 0$ for $i in.not S$ and $H(vb(V)_i) > 0$ for $i in S$. By @eq-gale-pre this means
  that the $vb(g)_i$, $i in S$, have a linear dependency with positive coefficients. Facets are
  the maximal proper faces, and ${i}$ is a coface iff $vb(g)_i = 0$.

  (G2) is the statement of @sec-faces that the facets determine the face lattice.

  (G3) Let $(vb(g)_i)$ be a Gale transform of $P$ and fix $i$. If a linear form $ell$ vanishes
  on all $vb(g)_k$, $k != i$, then $(ell(vb(g)_k))_k$ is a dependency supported on $i$, so
  $ell = 0$. So the $vb(g)_k$, $k != i$, span, and by (G1) they have a dependency with positive
  coefficients; hence every non-zero $ell$ is positive on one of them. So every open
  half-space contains a vector $vb(g)_k$ with $k != i$, for every $i$. Conversely, under the
  half-space condition the $vb(g)_i$ span $bb(R)^(n-d-1)$. Choose a matrix with $d + 1$ rows whose
  row space is the orthogonal complement of the column space of the matrix $(vb(g)_i)$, with
  last row $(1, ..., 1)$, and let $vb(V)_i = (vb(w)_i, 1)$ be its columns. For every $i$ the vectors
  $vb(g)_k$, $k != i$, lie in no closed half-space, so they have a dependency with positive
  coefficients, and by @eq-gale-pre there is a form that vanishes on $vb(V)_i$ and is positive on
  the other $vb(V)_k$. So the $vb(w)_i$ are $n$ different vertices of a $d$-polytope with Gale
  transform $(vb(g)_i)$.

  (G4) If $vb(V)'_i = lambda_i Psi vb(V)_i$ with $lambda_i > 0$, then the dependencies of the $vb(V)'_i$ are
  the vectors $(lambda_i^(-1) alpha_i)$ for the dependencies $alpha$ of the $vb(V)_i$, so
  $vb(g)'_i = lambda_i^(-1) T vb(g)_i$. Conversely, if $vb(g)'_i = rho_i T vb(g)_i$, then the matrices
  $(vb(V)'_i)$ and $(rho_i^(-1) vb(V)_i)$ have the same dependencies, hence the same row space, and
  $vb(V)'_i = rho_i^(-1) Psi vb(V)_i$ for some $Psi in "GL"_(d+1)(bb(R))$. The last coordinate of $Psi vb(V)_i$
  is $rho_i > 0$, so $Psi$ is admissible for $P$ and maps $vb(w)_i$ to $vb(w)'_i$.
]

We call every sequence $(rho_i T vb(g)_i)$ as in (G4) a _Gale diagram_ of $P$. By (G1)–(G4), a
type that is not a pyramid is projectively unique iff any two sequences of vectors that
satisfy (G3) and whose positive circuits are exactly its cofacets differ as in (G4).

*Polytopes with $d + 4$ vertices.* Here the Gale vectors lie in $bb(R)^3$, and we draw them
in a plane. Suppose that no $vb(g)_i$ is $0$, and choose a linear form $ell$ with
$ell(vb(g)_i) != 0$ for all $i$. The _affine Gale diagram_ consists of the points
$vb(p)_i = vb(g)_i \/ ell(vb(g)_i)$ in the plane ${ell = 1}$; the point $vb(p)_i$ is _black_ if
$ell(vb(g)_i) > 0$ and _white_ if $ell(vb(g)_i) < 0$ [Zie95, Lect. 6]. Dividing a positive
dependency of the $vb(g)_i$, $i in S$, by the sum of its coefficients at the black points
shows: $S$ is a coface iff the relative interior of the convex hull of the black points of
$S$ meets the relative interior of the convex hull of the white points of $S$. So a
positive circuit is one of the following (@fig-gale-pre): a black and a white point at the
same place; a point in the relative interior of the segment between two points of the other
colour; a point in the interior of a triangle of the other colour; or two black and two
white points whose segments cross. There are no others, since a positive circuit in $bb(R)^3$ has at
most $4$ elements (@lem-positive (1)).

#figure(
  fig-gale-diagram,
  caption: [An affine Gale diagram of a $3$-polytope with $7 = d + 4$ vertices: a triangular
    prism with a pyramid over one quadrilateral (vertex $7$ is the apex). Red: the black
    point $7$ lies between the white points $2$ and $5$, so ${2, 5, 7}$ is a cofacet, and
    its complement ${1, 3, 4, 6}$ is a facet. Gray: the segments $1 7$ and $2 3$ cross, so ${1, 2, 3, 7}$ is
    a cofacet. There are five more cofacets of this kind, ${1,2,3,4}$, ${1,2,4,5}$,
    ${1,3,4,6}$ (so ${2, 5, 7}$ is a facet as well), ${1,4,5,6}$, ${4,5,6,7}$, and one more of the first kind, ${3, 6, 7}$.],
) <fig-gale-pre>

#lemma(name: "the natural guess for d + 4 vertices")[
  Let $cal(P)$ be a type with $n = d + 4$ vertices that is not a pyramid, with $t_2$ cofacets
  of size $2$ and $t_3$ cofacets of size $3$. Then
  $ NG(cal(P)) - d(d+2) = 2n - 8 - t_3 - 2 t_2. $
] <lem-naive>

#proof[
  A facet with cofacet $S$ has $d + 4 - abs(S)$ vertices, and $2 <= abs(S) <= 4$. So
  $NG(cal(P)) = d n + sum_j (d - abs(F_j)) = d(d+4) + sum_S (abs(S) - 4) = d(d+2) + 2d - t_3 - 2 t_2$,
  and $2 d = 2n - 8$.
]

In the affine Gale diagram a cofacet of size $3$ is a collinear triple and one of size
$2$ a double point, and $2n - 8$ is the dimension of the space of $n$ points in the plane
modulo projective transformations. So $NG(cal(P)) - d(d+2)$ counts parameters minus
conditions for a planar configuration. The next lemma says how many cofacets a line with
many points produces.

#lemma[
  Let $vb(g)_1, ..., vb(g)_k$ be non-zero vectors in a $2$-dimensional linear subspace of
  $bb(R)^3$, repetitions allowed, such that no $vb(g)_i$ is a negative multiple of another one,
  and suppose that some three of them form a positive circuit. Then at least $k - 2$
  triples of indices are positive circuits.
] <lem-circuits>

#proof[
  Induction on $k$; the case $k = 3$ is clear. Let $k >= 4$, let $vb(a), vb(b), vb(c)$ be the
  vectors of a positive circuit of size $3$ and $vb(v)$ one of the other vectors. The three closed
  cones spanned by two of the vectors $vb(a), vb(b), vb(c)$ cover the plane, so, say,
  $-vb(v) = alpha vb(a) + beta vb(b)$ with $alpha, beta >= 0$. Both are positive, because $vb(v)$ is not
  a negative multiple of $vb(a)$ or $vb(b)$. So the indices of $vb(v), vb(a), vb(b)$ form the support of
  a positive dependency, and it is minimal, because no two of the vectors are positively
  dependent. By induction there are $k - 3$ positive circuits of size $3$ that do not contain
  the index of $vb(v)$.
]

The last lemma is used to pass from the facets of a polytope to linear relations of its Gale vectors.

#lemma(name: "positive circuits")[
  Let $S$ be a positive circuit of a sequence $(vb(g)_i)$ of vectors in $bb(R)^3$, with $abs(S) >= 2$.
  + The linear dependencies of the vectors $vb(g)_i$, $i in S$, form a space of dimension $1$, spanned by a
    dependency with positive coefficients. Every proper subset of these vectors is linearly
    independent, and $abs(S) <= 4$.
  + If $abs(S) = 2$, the two vectors are negative multiples of each other. If $abs(S) = 3$, the three
    vectors span a plane, and any two of them are linearly independent. If $abs(S) = 4$, any three of the
    four vectors are linearly independent.
] <lem-positive>

#proof[
  (1) Since $vb(0)$ is in the relative interior of the convex hull, there is a dependency
  $sum_(i in S) c_i vb(g)_i = vb(0)$ with all $c_i > 0$. Let $(c'_i)$ be a dependency that is not a multiple of
  $(c_i)$. We may assume that some $c'_i$ is positive. Let $t$ be the smallest of the
  numbers $c_i \/ c'_i$ with $c'_i > 0$. Then all $c_i - t c'_i$ are non-negative, some of them are zero and not all of them are zero. So
  $vb(0)$ is in the relative interior of the convex hull of a proper non-empty subset of the
  vectors, and $S$ is not minimal. Hence every dependency is a multiple of $(c_i)$, whose
  coefficients are all different from zero, so every proper subset is independent. The $abs(S)$ vectors
  have rank $abs(S) - 1 <= 3$. (2) follows from (1).
]
