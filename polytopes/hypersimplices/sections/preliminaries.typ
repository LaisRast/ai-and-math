#import "../preamble.typ": *

= Preliminaries <sec-prelim>

We collect the facts on realization spaces that we use. For polytopes we follow [Zie95]. In
this section a polytope has $N$ vertices and $M$ facets; from @sec-hyp on, $n$ is the
parameter of the hypersimplex $Delta(n,k)$.

== Combinatorial types and joins <sec-faces>

A _$d$-polytope_ is the convex hull $P subset bb(R)^d$ of finitely many points, with
non-empty interior. A _combinatorial type_ $cal(P)$ is a class of $d$-polytopes with
isomorphic face lattices, together with a labelling of the vertices by $1, ..., N$ and of
the facets by $F_1, ..., F_M$. We identify a facet with the set of its vertices and write
$i in F_j$ if the vertex $i$ lies on the facet $F_j$; the facets determine the face lattice,
since every face is the intersection of the facets that contain it [Zie95, Thm 2.7]. A
_realization_ of $cal(P)$ is a $d$-polytope $P$ with vertices $vb(w)_1, ..., vb(w)_N$ whose
facets are exactly the sets $conv{vb(w)_i : i in F_j}$. We write

$ mu = sum_(j=1)^M abs(F_j) $

for the number of vertex–facet incidences. Vectors and points are bold upright; scalars,
matrices and linear forms are italic.

To a point $vb(w) in bb(R)^d$ we assign the vector $vb(V) = (vb(w), 1) in bb(R)^(d+1)$. The vectors
$vb(V)_1, ..., vb(V)_N$ of the vertices of a $d$-polytope $P$ span $bb(R)^(d+1)$, and they
generate the _cone over_ $P$. A polytope is a
_join_ if its vertices can be divided into two non-empty sets $I_1, I_2$ such that the
$vb(V)_i$, $i in I_1$, and the $vb(V)_i$, $i in I_2$, span complementary subspaces of
$bb(R)^(d+1)$. Then the cone over $P$ is the product of the cones spanned by the
two parts. A facet of a product of two cones is the product of a facet of one factor with
the other factor, so it contains all $vb(V)_i$ of one of the two parts. Hence, if $P$ is a join,
every facet contains $I_1$ or $I_2$. A combinatorial type is a join if one of its realizations is.

== Realization spaces and the natural guess <sec-rs>

Let $cal(P)$ be a combinatorial type of $d$-polytopes with $N$ vertices and $M$ facets.

#definition(name: "cf. [RG96]; in this form [RSZ20, Def. 5.1]")[
  The _realization space_ of $cal(P)$ is the set
  $ RR(cal(P)) = {(vb(w)_1, ..., vb(w)_N) in bb(R)^(d N) : vb(w)_1, ..., vb(w)_N "are the vertices of a realization of" cal(P)} . $
]

#definition(name: "Ziegler [Zie11]; [RSZ20, Def. 2.1]")[
  The _centered realization space_ $R0(cal(P)) subset bb(R)^(d N) times bb(R)^(d M)$ is the
  set of all pairs $(vb(w), vb(b)) = (vb(w)_1, ..., vb(w)_N, vb(b)_1, ..., vb(b)_M)$ such that
  $vb(w)_1, ..., vb(w)_N$ are the vertices of a realization $P$ of $cal(P)$ with $vb(0)$ in its
  interior, and $conv{vb(w)_i : i in F_j} = P inter {vb(y) : vb(b)_j dot vb(y) = 1}$ for all $j$.
  We call the $vb(w)_i$ the _vertex vectors_ and the $vb(b)_j$ the _facet vectors_.
]

The _incidence map_ is the polynomial map

$ Phi : bb(R)^(d N) times bb(R)^(d M) -> bb(R)^mu, wide
  Phi(vb(w), vb(b)) = (vb(w)_i dot vb(b)_j - 1)_(i in F_j) . $

#known("Proposition", "[RSZ20, Prop. 2.2]")[
  $ R0(cal(P)) = {(vb(w), vb(b)) : vb(w)_i dot vb(b)_j = 1 "if" i in F_j, quad vb(w)_i dot vb(b)_j < 1 "if" i in.not F_j}. $
] <prop-rzero-pre>

In particular $R0(cal(P))$ is an open subset of the real algebraic set $Phi^(-1)(0)$, and a
semialgebraic set.

The projection $(vb(w), vb(b)) |-> vb(w)$ maps $R0(cal(P))$ diffeomorphically onto the open subset
of $RR(cal(P))$ of the realizations with $vb(0)$ in the interior: the vectors $vb(w)_i$,
$i in F_j$, span $bb(R)^d$, so $vb(b)_j$ is the unique solution of the linear equations
$vb(w)_i dot vb(b)_j = 1$, $i in F_j$, and a rational function of $vb(w)$. Every realization has a
translate with $vb(0)$ in its interior. So every local statement about $R0(cal(P))$ is a local
statement about $RR(cal(P))$, and conversely [RSZ20, Rem. 5.2]. The set $R0(cal(P))$ is defined by
$mu$ equations in $d(N + M)$ unknowns, up to open conditions.

#definition(name: "[Zie11], there called the naive guess; [RSZ20, Def. 3.2]")[
  The _natural guess_ for the dimension of $R0(cal(P))$ is
  $ NG(cal(P)) = d (N + M) - mu . $ <eq-ng>
]

== Projective transformations <sec-proj>

A matrix $Psi in "GL"_(d+1)(bb(R))$ defines the projective transformation
$vb(y) |-> pi(Psi (vb(y), 1))$ of $bb(R)^d$, where $pi(vb(y), t) = vb(y) \/ t$. It is _admissible_
for a polytope $P$ if the last coordinate of $Psi(vb(y), 1)$ is positive for all $vb(y) in P$.
Then the image $Psi(P)$ is a polytope, $Psi$ maps the faces of $P$ to the faces of
$Psi(P)$ [Zie95, §2.6], and the linear map $Psi$ takes the cone over $P$ to the cone over
$Psi(P)$. Proportional matrices define the same transformation, so the
projective transformations form the group $"PGL"_(d+1)(bb(R))$, of dimension $d(d+2)$.

Let $(vb(w), vb(b)) in R0(cal(P))$ and $P$ its polytope, and let

$ vb(V)_i = (vb(w)_i, 1) in bb(R)^(d+1), wide H_j (vb(y), t) = t - vb(b)_j dot vb(y), $

so that $H_j (vb(V)_i) = 0$ for $i in F_j$ and $H_j (vb(V)_i) > 0$ for $i in.not F_j$. If $Psi$ is
admissible for $P$ and $vb(0)$ is an interior point of $Psi(P)$, then $Psi(P)$ is given by a
point $Psi dot (vb(w), vb(b)) = (vb(w)', vb(b)') in R0(cal(P))$ with

$ vb(V)'_i = lambda_i Psi vb(V)_i, wide H'_j = lambda'_j H_j compose Psi^(-1) wide "for some" lambda_i > 0, thick lambda'_j > 0 . $ <eq-proj-pre>

For $vb(V)'_i$ this is the definition of $Psi(vb(w)_i)$; the form $H_j compose Psi^(-1)$ vanishes
on the $vb(V)'_i$ with $i in F_j$ and is positive on the others, and $H'_j$ is the form with
these properties and with coefficient $1$ at $t$. The set of all such classes
$[Psi]$ is an open neighbourhood of the identity in $"PGL"_(d+1)(bb(R))$, and $[Psi] |-> Psi dot (vb(w), vb(b))$
is a semialgebraic map from it to $R0(cal(P))$, the _orbit map_.

The centered realizations that are projectively equivalent to a given one are exactly the points in
the image of its orbit map, so to compare $R0(cal(P))$ with the realizations modulo projective
transformations we need the size of the orbits. The next lemma shows that, except for joins,
different classes $[Psi]$ give different realizations.

#lemma[
  If $cal(P)$ is not a join, then the orbit map of every point of $R0(cal(P))$ is injective.
] <lem-orbit-pre>

#proof[
  If $Psi dot (vb(w), vb(b)) = Psi' dot (vb(w), vb(b))$, then by @eq-proj-pre every $vb(V)_i$ is an
  eigenvector of $Psi^(-1) Psi'$. If this matrix had more than one eigenvalue, we could divide
  the eigenvalues into two non-empty sets, and the vertices accordingly; the two sets of
  vectors $vb(V)_i$ would lie in complementary sums of eigenspaces and together span
  $bb(R)^(d+1)$, so $P$ would be a join. Hence $Psi^(-1) Psi'$ is a scalar matrix.
]

So for a type that is not a join the orbits are semialgebraic sets of dimension $d(d+2)$ in
$R0(cal(P))$. At a point $(vb(w), vb(b))$ we call

$ dim_((vb(w), vb(b))) R0(cal(P)) - d(d+2) $

the _dimension of the realization space modulo projective transformations_ there; here
$dim_((vb(w), vb(b)))$ is the local dimension of a semialgebraic set [BCR98, §2.8].

== The Jacobian and incidence stresses <sec-jac>

Let $(vb(w), vb(b)) in R0(cal(P))$. The _Jacobian_ $J = J_((vb(w), vb(b)))$ is the derivative of $Phi$
at $(vb(w), vb(b))$, a matrix with $mu$ rows and $d(N + M)$ columns. The row of the incidence
$i in F_j$ is the linear form

$ (dot(vb(w)), dot(vb(b))) |-> dot(vb(w))_i dot vb(b)_j + vb(w)_i dot dot(vb(b))_j $ <eq-jac-pre>

on the pairs $(dot(vb(w)), dot(vb(b))) in bb(R)^(d N) times bb(R)^(d M)$ of velocities of the vertex
vectors and the facet vectors. The elements of $ker J$ are the _infinitesimal motions_ of
$(vb(w), vb(b))$. An _incidence stress_ is a linear dependency of the rows of $J$. The number of
independent stresses is

$ corank J = mu - rk J, wide "so that" wide dim ker J = NG(cal(P)) + corank J . $ <eq-kernel-pre>

#known("Proposition", "[RSZ20, Thm 3.8, Rem. 3.9]")[
  Let $(vb(w), vb(b)) in R0(cal(P))$.

  (1) If $corank J = 0$, then $R0(cal(P))$ is near $(vb(w), vb(b))$ a smooth manifold of dimension
    $NG(cal(P))$.

  (2) In general, near $(vb(w), vb(b))$ the set $R0(cal(P))$ is contained in a smooth manifold of
    dimension $NG(cal(P)) + corank J$.
] <prop-smooth-pre>

#proof[
  (1) is the implicit function theorem, since $R0(cal(P))$ is open in $Phi^(-1)(0)$. (2) Choose
  $r = rk J$ incidences whose rows are independent. Near $(vb(w), vb(b))$ their common zero set is
  a manifold of dimension $d(N + M) - r$ that contains $R0(cal(P))$.
]

*Trivial motions and the Maxwell count.* For a matrix
$Theta in bb(R)^((d+1) times (d+1))$ let $triv(Theta) = (dot(vb(w)), dot(vb(b)))$ be defined by

$ (dot(vb(w))_i, 0) = Theta vb(V)_i - lambda_i vb(V)_i, wide
  dot(H)_j = - H_j compose Theta + lambda'_j H_j, wide "where" dot(H)_j (vb(y), t) = - dot(vb(b))_j dot vb(y), $

and where $lambda_i$ is the last coordinate of $Theta vb(V)_i$ and $lambda'_j$ the coefficient
of $t$ in $H_j compose Theta$; this is the derivative of the orbit map at the identity in
the direction $Theta$. On an incidence,
$dot(H)_j (vb(V)_i) + H_j (dot(vb(w))_i, 0) = -H_j (Theta vb(V)_i) + H_j (Theta vb(V)_i) = 0$, and the
left hand side is minus the form @eq-jac-pre; so $triv(Theta) in ker J$. The space of
_trivial motions_ is the image $triv$ of the linear map $Theta |-> triv(Theta)$. If $triv(Theta) = vb(0)$, then
every $vb(V)_i$ is an eigenvector of $Theta$, and as in the proof of @lem-orbit-pre $Theta$ is a
scalar matrix if $cal(P)$ is not a join. So for a type that is not a join
$dim triv = d(d+2)$, and with @eq-kernel-pre

$ dim (ker J \/ triv) - corank J = NG(cal(P)) - d(d+2) . $ <eq-maxwell>

We call $dim (ker J \/ triv)$ the number of _infinitesimal moduli_ at $(vb(w), vb(b))$. By
@prop-smooth-pre (2) it is an upper bound for the dimension modulo projective
transformations. The identity @eq-maxwell has the form of Maxwell's rule for bar frameworks:
moduli minus stresses depends only on the combinatorial type. In particular
$corank J >= d(d+2) - NG(cal(P))$ at every realization of a type that is not a join.
