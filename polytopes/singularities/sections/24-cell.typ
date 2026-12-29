#import "../preamble.typ": *
#import "../figures/24-cell.typ": fig-cone

#set enum(numbering: "(1)")


#let Fix = math.op("Fix")
#let ip(a, b) = $lr(chevron.l #a, #b chevron.r)$
#let Ztwo = $bb(Z) \/ 2$

= The 24-cell <sec-cell>

The $24$-cell is the regular $4$-polytope with $24$ octahedral facets. Its realization
space has been studied in [RSZ20, §5]: $48 <= dim R0 <= 52$ [RSZ20, Thm 5.7]; at a regular
realization the Jacobian has rank $140$, that is, corank $4$ [RSZ20, Prop. 5.8 (1)]; an open
subset of $R0$ is a smooth manifold of dimension $48$ [RSZ20, Cor. 5.9]; and $R0$ is not
smooth at a regular realization [RSZ20, Thm 5.10]. Brysiewicz and Sinn proved that the
local dimension at the regular realization is $48$ [BS26, Thm 1.2]. The upper bound is their result, by a bound on the complex local
dimension of the incidence variety; the lower bound follows from [RSZ20, Prop. 5.8 (3)], because
the regular realization is a limit of realizations with a Jacobian of full rank. We give another proof of this value, by means of the
tangent cone (@thm-c24 (2)). The topology was left
open: "We doubt that the realization space is a topological manifold, and indeed we are
not sure that it is pure (has the same local dimension everywhere), but this is left open"
[RSZ20, end of §1]. We answer the first question and describe the
singularity to second order. Purity remains open.

Throughout this section $cal(P)$ is the type of the $24$-cell, $R0 = R0(cal(P)) subset bb(R)^192$,
and $vb(x)_0 = (vb(w), vb(b))$ is the regular realization with

$ vb(w)_i : thick "the permutations of" (plus.minus 1, plus.minus 1, 0, 0), wide
  vb(b)_j : thick plus.minus vb(e)_1, ..., plus.minus vb(e)_4 "and" 1/2 (plus.minus 1, plus.minus 1, plus.minus 1, plus.minus 1), $ <eq-c24-x0>

where $i in F_j$ iff $vb(w)_i dot vb(b)_j = 1$. Every facet has $6$ vertices and every vertex lies
on $6$ facets, so $f(cal(P)) = (24, 96, 96, 24)$, $mu = 144$ and
$NG(cal(P)) = 4 dot 48 - 144 = 48$. The type is not a pyramid, hence not a join
(@sec-faces), and $d(d+2) = 24$.

#theorem[
  + The point $vb(x)_0$ has no neighbourhood in $R0(cal(P))$ that is homeomorphic to an open
    subset of a Euclidean space. The class of $vb(x)_0$ has no such neighbourhood in
    $Rpr(cal(P))$.
  + Let $K = ker J_(x_0)$, of dimension $52$, and let $M = K inter triv_(x_0)^perp$, of
    dimension $28$. The tangent cone of $R0(cal(P))$ at $vb(x)_0$ is $triv_(x_0) + C$, where
    $C subset M$ is, in suitable linear coordinates
    $(X, Y, vb(v)) in bb(R)^(4 times 2) times bb(R)^(4 times 2) times (bb(R)^2)^6$ on $M$, the
    set of solutions of the matrix equation
    $ X^top Y + sum_(r=1)^6 (g_r vb(v)_r) (sigma vb(v)_r)^top = 0 $ <eq-c24-cone>
    with the $2 times 2$ matrices $sigma, g_1, ..., g_6$ of @prop-c24-nf. The cone $C$ is
    the set of real points of an irreducible complex cone of dimension $24$ and degree
    $16$, it has dimension $24$, and it contains no linear subspace of dimension greater
    than $14$. Consequently every $C^1$ submanifold $N$ of $bb(R)^192$ with
    $vb(x)_0 in N subset R0(cal(P))$ has dimension at most $38$, while
    $dim_(vb(x)_0) R0(cal(P)) = 48$ (this last equality is [BS26, Thm 1.2]).
] <thm-c24>

Part (1) is proved without a computer (@lem-c24-sym), using the local conic structure of
semialgebraic sets and Floyd's inequality from Smith theory, which we cite. Part (2) uses two exact computations over $bb(Q)$: $rk J = 140$ at $vb(x)_0$
([RSZ20, Prop. 5.8 (1)], reproduced by `code/cell24_check_cone.py`) and the change of coordinates of
@prop-c24-nf; the rest of the proof uses no computer. The last sentence of (2) implies that
$R0(cal(P))$ is not a $C^1$ submanifold near $vb(x)_0$, which is [RSZ20, Thm 5.10]; what is new
is part (1), the tangent cone, and the bound $38$. Part (1) holds at every realization that
is projectively equivalent to $vb(x)_0$, because $vb(x) |-> Psi dot vb(x)$ is a homeomorphism between
neighbourhoods of $vb(x)_0$ and $Psi dot vb(x)_0$ in $R0(cal(P))$.

*Idea.* The four stresses of $vb(x)_0$ give four quadratic forms on the $28$ infinitesimal
moduli, and by part (2) of the theorem the realizations leave $vb(x)_0$ exactly in the directions of their common
zero set $C$. One of the forms has signature $(14, 14)$. The simplest cone of this kind is
the double cone $x^2 + y^2 = z^2$ in $bb(R)^3$ (@fig-c24), which is not a manifold at the
apex. For $R0(cal(P))$ this cannot be read off from $C$: we do not know whether
$R0(cal(P))$ is homeomorphic near $vb(x)_0$ to its tangent cone (compare @lem-c24-cone (d) and the paragraph _Open_ in @sec-c24-global), and we do
not know the topology of $C$. A symmetry removes both problems. In @fig-c24 the reflection
in a plane through the axis maps the cone to itself, and its fixed points on the cone form
two lines that cross in the apex. Let $L$ be the _link_, the intersection of the cone with
a small sphere around the apex. If the apex had a neighbourhood homeomorphic to
$bb(R)^k$, then $L$ would have the homology of a sphere, with Betti numbers adding up to
$2$. Floyd's inequality says that for a finite $2$-group acting on $L$ the Betti numbers
with coefficients $bb(Z)\/2$ of the fixed point set add up to at most the sum for $L$. But
the reflection fixes four points of $L$: a contradiction. For the $24$-cell we use a group $Gamma$ of order
$16$ of symmetries of $vb(x)_0$. It is large enough that the equations of the symmetric realizations can be
solved explicitly, and small enough that two families of such realizations remain. The $Gamma$-symmetric realizations near $vb(x)_0$ can be determined
explicitly: up to five parameters of projective transformations they form two curves that
cross in $vb(x)_0$ (@lem-c24-sym). On one of them the two octahedra formed by the vertices
with $y_4 = 1$ and with $y_4 = -1$ are scaled by $1 - s$ and $1 + s$.

#figure(
  fig-cone,
  caption: [A schematic picture of the tangent cone of $R0(cal(P))$ at the regular $24$-cell,
    modulo projective transformations. It is not a drawing of $C$; only the two crossing
    red lines have a counterpart in the $24$-cell. Look at the four red points, where the
    fixed lines meet the two circles that represent the link: a fixed point set with total
    Betti number $4$, which is impossible on a homology sphere.],
) <fig-c24>

== The regular realization and its stresses <sec-c24-stress>

The lines spanned by the $24$ vertex vectors of @eq-c24-x0 form three orthogonal frames
of $bb(R)^4$, and so do the lines spanned by the facet vectors. Let $cal(A)_1$, $cal(A)_2$,
$cal(A)_3$ be the sets of the eight vertices with support ${1,2}$ or ${3,4}$, with support
${1,3}$ or ${2,4}$, and with support ${1,4}$ or ${2,3}$; let $cal(B)_1$ be the set of the
facets $plus.minus vb(e)_k$, and $cal(B)_2$, $cal(B)_3$ the sets of the facets
$(plus.minus 1/2, ..., plus.minus 1/2)$ with an even, respectively odd, number of minus
signs. We write $a(i)$ and $b(j)$ for the index of the set that contains the vertex $i$,
respectively the facet $j$. (The $cal(A)_a$ are the vertex sets of three regular
cross-polytopes.) The following lemma names the four stresses of $vb(x)_0$.

#lemma(name: "stresses of the regular 24-cell")[
  $Omega(vb(x)_0)$, which has dimension $4$ [RSZ20, Prop. 5.8 (1)], consists of the vectors
  $ omega_(i j) = theta_(a(i), b(j)) quad (i in F_j), $
  where $theta in bb(R)^(3 times 3)$ is a matrix with all row sums and all column sums
  equal to $0$. Consequently $c(vb(x)_0) = 4$, $rk J_(x_0) = 140$, $dim ker J_(x_0) = 52$,
  $dim triv_(x_0) = 24$, and $vb(x)_0$ has $28$ infinitesimal moduli.
] <lem-c24-stress>

#proof[
  We use two facts, which one checks for $vb(b)_j = vb(e)_1$, $vb(b)_j = (1/2, 1/2, 1/2, 1/2)$ and
  $vb(w)_i = (1, 1, 0, 0)$; the other cases follow by permutations and sign changes of the
  coordinates. (i) The facet $F_j$ is an octahedron with centre $vb(b)_j$: its vertices form
  three _diagonals_ ${vb(w), 2 vb(b)_j - vb(w)}$, one in each of $cal(A)_1, cal(A)_2, cal(A)_3$. (ii) The
  six facet vectors at a vertex $vb(w)_i$ form three _pairs_ ${vb(b), vb(w)_i - vb(b)}$, one in each of
  $cal(B)_1, cal(B)_2, cal(B)_3$. Let $theta$ be as in the lemma and
  $omega_(i j) = theta_(a(i), b(j))$. By (i),
  $sum_(i in F_j) omega_(i j) vb(w)_i = sum_a theta_(a, b(j)) dot 2 vb(b)_j = vb(0)$, and by (ii),
  $sum_(j : i in F_j) omega_(i j) vb(b)_j = sum_b theta_(a(i), b) vb(w)_i = vb(0)$. So $omega$ is a stress
  (@lem-stress-pre). The matrices $theta$ form a space of dimension $4$, and
  $theta |-> omega$ is injective, because all nine combinations $(a(i), b(j))$ occur among
  the incidences. Since $c(vb(x)_0) = 4$ [RSZ20, Prop. 5.8 (1)], these are all stresses. The
  other numbers follow from @eq-kernel-pre and @eq-maxwell.
]

So the second-order form of the stress with matrix $theta$ is
$Q_theta (dot(vb(w)), dot(vb(b))) = sum_(a, b) theta_(a b) sum dot(vb(w))_i dot dot(vb(b))_j$, where the inner
sum is over the $16$ incidences $i in F_j$ with $i in cal(A)_a$, $j in cal(B)_b$.

== Symmetric realizations and the proof of part (1) <sec-c24-top>

A linear isometry $Psi$ of $bb(R)^4$ that maps the regular $24$-cell $P(vb(x)_0)$ to itself
permutes its vertices and facets, $Psi vb(w)_i = vb(w)_(pi(i))$ and $Psi vb(b)_j = vb(b)_(rho(j))$. It acts on
$bb(R)^192$ by $(Psi dot vb(x))_(pi(i)) = Psi vb(w)_i$, $(Psi dot vb(x))_(rho(j)) = Psi vb(b)_j$ for $vb(x) = (vb(w), vb(b))$.
This is the action of @sec-rs followed by the relabelling by $pi$ and $rho$; for symmetries of
$P(vb(x)_0)$ we always mean the action with relabelling. It is linear and orthogonal, it fixes $vb(x)_0$, and it maps $Phi^(-1)(0)$ and
$R0(cal(P))$ to themselves, because $pi$, $rho$ preserve incidences and
$Psi vb(w) dot Psi vb(b) = vb(w) dot vb(b)$. Let $Gamma$ be the group of order $16$ generated by the three
reflections $y_k |-> -y_k$, $k = 1, 2, 3$, and the transposition of $y_1$ and $y_3$. Let
$Fix$ be the space of fixed points of $Gamma$ in $bb(R)^192$; the points of
$R0^Gamma = R0(cal(P)) inter Fix$ are the realizations on which $Gamma$ acts by symmetries with
the same permutations as on $vb(x)_0$.

#lemma(name: "symmetric realizations")[
  There is a neighbourhood of $vb(x)_0$ in $R0^Gamma$ that is homeomorphic to
  $bb(R)^5 times {(h, f) in bb(R)^2 : h f = 0}$, with $vb(x)_0$ corresponding to the origin. The
  two branches are the images under the projective transformations
  $ vb(y) |-> ((lambda y_1, thick mu y_2, thick lambda y_3, thick alpha y_4 + gamma)) / (delta y_4 + 1) $ <eq-c24-z>
  close to the identity of the two curves of realizations with the following vertices
  ($epsilon = plus.minus 1$ and $s$ close to $0$; all signs $plus.minus$ are independent):
  #align(center, text(size: 9pt, table(
    columns: 4, align: left, stroke: 0.4pt, inset: 4pt,
    [vertices of $vb(x)_0$], [number], [curve I ($h = s$, $f = 0$)], [curve II ($h = 0$, $f = s$)],
    [$(plus.minus 1, 0, plus.minus 1, 0)$], [$4$], [unchanged], [unchanged],
    [$(plus.minus 1, plus.minus 1, 0, 0)$, $(0, plus.minus 1, plus.minus 1, 0)$], [$8$],
    [$(plus.minus (1 - s^2), plus.minus 1, 0, s)$, $(0, plus.minus 1, plus.minus (1 - s^2), s)$], [unchanged],
    [$(plus.minus 1, 0, 0, epsilon)$, $(0, 0, plus.minus 1, epsilon)$], [$4 + 4$],
    [$(plus.minus (1 - epsilon s), 0, 0, epsilon)$, $(0, 0, plus.minus (1 - epsilon s), epsilon)$], [as in curve I],
    [$(0, plus.minus 1, 0, epsilon)$], [$2 + 2$], [unchanged], [$(0, plus.minus (1 - epsilon s), 0, epsilon)$],
  )))
] <lem-c24-sym>

#proof[
  _Parameters._ In a point of $Fix$ the vector of a vertex or facet is fixed by the
  stabilizer of that vertex or facet in $Gamma$, and it determines the vectors of the whole
  orbit. The orbits of vertices are the four rows of the table (the third and the fourth
  row are two orbits each). So the points of $Fix$ are given by $25$ parameters:
  #text(size: 9.5pt)[$ & "vertices:" quad (plus.minus p, 0, plus.minus p, q); quad (plus.minus a, plus.minus b, 0, h), (0, plus.minus b, plus.minus a, h); \
    & quad (plus.minus a_epsilon, 0, 0, h_epsilon), (0, 0, plus.minus a_epsilon, h_epsilon); quad (0, plus.minus b_epsilon, 0, h'_epsilon); \
    & "facets:" quad (plus.minus c, 0, 0, k), (0, 0, plus.minus c, k); quad (0, plus.minus e, 0, f); \
    & quad (0, 0, 0, k_epsilon); quad (plus.minus c_epsilon, plus.minus e_epsilon, plus.minus c_epsilon, k'_epsilon), $]
  where the facet vectors are listed in the order $plus.minus vb(e)_1, plus.minus vb(e)_3$;
  $plus.minus vb(e)_2$; $epsilon vb(e)_4$; $(plus.minus 1/2, plus.minus 1/2, plus.minus 1/2, epsilon/2)$.
  On $Fix$ the $144$ incidence equations reduce to $19$ equations, one for each orbit of
  incidences. With the facets in this order they are
  $ & p c + q k = 1, quad a c + h k = 1, quad a_epsilon c + h_epsilon k = 1; \
    & b e + h f = 1, quad b_epsilon e + h'_epsilon f = 1; wide
    h_epsilon k_epsilon = 1, quad h'_epsilon k_epsilon = 1; \
    & 2 p c_epsilon + q k'_epsilon = 1, quad a c_epsilon + b e_epsilon + h k'_epsilon = 1, \
    & a_epsilon c_epsilon + h_epsilon k'_epsilon = 1, quad b_epsilon e_epsilon + h'_epsilon k'_epsilon = 1. $

  _Normalization._ The transformations @eq-c24-z commute with $Gamma$, so they map
  $Gamma$-symmetric realizations to $Gamma$-symmetric realizations. We call a point of $R0^Gamma$
  _normalized_ if $p = b = 1$, $q = 0$, $k_+ = 1$ and $k_- = -1$. Let $vb(x) in R0^Gamma$ be close
  to $vb(x)_0$. The transformation @eq-c24-z maps the fourth coordinate $q$ of the first orbit
  and the hyperplanes $y_4 = 1\/k_(plus.minus)$ of the two facets $plus.minus vb(e)_4$ by
  $t |-> (alpha t + gamma) \/ (delta t + 1)$. There is exactly one such map that sends the
  three numbers $q, 1\/k_+, 1\/k_-$, which are close to $0, 1, -1$, to $0, 1, -1$; then
  $lambda$ and $mu$ are determined by $p = 1$ and $b = 1$. So there is a unique
  transformation $Psi_x$ of the form @eq-c24-z close to the identity such that $Psi_x dot vb(x)$ is
  normalized, and it depends continuously on $vb(x)$. Hence $vb(x) |-> (Psi_x, Psi_x dot vb(x))$ is a
  homeomorphism from a neighbourhood of $vb(x)_0$ in $R0^Gamma$ to the product of an open subset of
  $bb(R)^5$ and a neighbourhood of $vb(x)_0$ in the set of normalized points.

  _Solution._ Let $vb(x) in Fix$ be normalized, close to $vb(x)_0$, with $Phi(vb(x)) = vb(0)$. The
  equations give, in this order: $h_epsilon = h'_epsilon = epsilon$; $c = 1$ and
  $c_epsilon = 1\/2$ (first orbit); $a = 1 - h k$, $a_epsilon = 1 - epsilon k$,
  $e = 1 - h f$; $k'_epsilon = (k + epsilon)\/2$; $e_epsilon = (1 - epsilon h)\/2$; and
  $b_epsilon = (1 - epsilon k)\/(1 - epsilon h)$ from the last equation. The only
  equations not yet used are $b_epsilon e + epsilon f = 1$, that is,
  $ (1 - epsilon k)(1 - h f) = (1 - epsilon f)(1 - epsilon h), wide epsilon = plus.minus 1 . $
  Their sum is $h f = 0$, and then their difference is $k = h + f$. So the normalized
  solutions close to $vb(x)_0$ are parametrized by the pairs $(h, f)$ with $h f = 0$, and all
  other parameters are rational functions of $(h, f)$. By @prop-rzero-pre the solutions
  close to $vb(x)_0$ are realizations. For $f = 0$, $h = s$ and for $h = 0$, $f = s$ we get
  the two curves of the table.
]

We need two results from topology. Homology is singular homology with coefficients
$Ztwo$, and $tilde(H)$ is reduced homology.

#known("Theorem", "local conic structure; [BCR98, Thm 9.3.6]")[
  Let $E subset bb(R)^N$ be a closed semialgebraic set and $vb(x)$ a point of $E$ that is not
  isolated. Then for all sufficiently small $r > 0$ there is a homeomorphism from the
  intersection of $E$ with the closed ball of radius $r$ around $vb(x)$ to the cone over the
  intersection of $E$ with the sphere of radius $r$ around $vb(x)$, which maps $vb(x)$ to the apex.
]

#known("Theorem", "Floyd's inequality; [KL24, (1.3)]; for groups of prime order [Flo52, Thm 4.4], [Bre72, Thm III.4.1]")[
  Let $Gamma$ be a finite $p$-group and $L$ a finite-dimensional $Gamma$-CW complex such that
  $H_* (L; bb(Z)\/p)$ has finite dimension. Then
  $dim H_* (L^Gamma; bb(Z)\/p) <= dim H_* (L; bb(Z)\/p)$.
]

#proof(title: [Proof of @thm-c24 (1)])[
  Let $E = Phi^(-1)(0)$ and $E^Gamma = E inter Fix$. These are real algebraic sets, and by
  @prop-rzero-pre they agree with $R0(cal(P))$ and $R0^Gamma$ near $vb(x)_0$. Choose $r > 0$ such
  that the conic structure theorem holds for $E$ and for $E^Gamma$ at $vb(x)_0$, and let $L$ be
  the intersection of $E$ with the sphere of radius $r$ around $vb(x)_0$. Then $L$ is a compact
  semialgebraic set, $Gamma$ acts on it by orthogonal maps, and its fixed point set $L^Gamma$ is
  the corresponding intersection for $E^Gamma$. By excision and the conic structure,
  $ H_k (E, E without {vb(x)_0}) tilde.equiv tilde(H)_(k-1) (L), wide
    H_k (E^Gamma, E^Gamma without {vb(x)_0}) tilde.equiv tilde(H)_(k-1) (L^Gamma) quad "for all" k. $
  By @lem-c24-sym, $E^Gamma$ is near $vb(x)_0$ the product of $bb(R)^5$ and the cone over four
  points. So $H_k (E^Gamma, E^Gamma without {vb(x)_0})$ is $(Ztwo)^3$ for $k = 6$ and $0$ otherwise,
  $tilde(H)_* (L^Gamma)$ is $(Ztwo)^3$ in degree $5$, and $dim H_* (L^Gamma) = 4$.

  Suppose that $vb(x)_0$ has a neighbourhood in $R0(cal(P))$ homeomorphic to an open subset of
  $bb(R)^n$. Then $H_* (E, E without {vb(x)_0})$ is $Ztwo$ in degree $n$ and $0$ otherwise, so
  $dim tilde(H)_* (L) = 1$ and $dim H_* (L) = 2$. The compact semialgebraic set $L$ with
  the linear action of $Gamma$ is a finite $Gamma$-CW complex [PS98, Thm 5.2]. Floyd's inequality
  for the $2$-group $Gamma$ gives $4 <= 2$, a contradiction.

  For $Rpr(cal(P))$, choose six vertices of $vb(x)_0$ that form a projective frame, for instance
  $(1,1,0,0)$, $(1,-1,0,0)$, $(-1,1,0,0)$, $(1,0,1,0)$, $(1,0,0,1)$, $(0,0,1,1)$: any five
  of the six vectors $vb(V)_i$ are linearly independent. Let $cal(S)$ be the set of all
  $vb(y) in R0(cal(P))$ in which these six vertices are the same as in $vb(x)_0$. For $vb(x)$ close to
  $vb(x)_0$ there is a unique projective transformation $Psi_x$ that maps the six vertices of
  $P(vb(x))$ to those of $P(vb(x)_0)$; it is close to the identity and depends continuously on
  $vb(x)$. So $vb(x) |-> (Psi_x, Psi_x dot vb(x))$ is a homeomorphism from a neighbourhood of $vb(x)_0$ in
  $R0(cal(P))$ to the product of an open subset of $bb(R)^24$ and a neighbourhood of $vb(x)_0$
  in $cal(S)$, and $vb(x)_0$ has no Euclidean neighbourhood in $cal(S)$. The map
  $cal(S) -> Rpr(cal(P))$ is continuous, and it is injective, since a projective
  transformation that fixes a frame is the identity. The quotient map
  $RR(cal(P)) -> Rpr(cal(P))$ is open, because every projective transformation is a
  homeomorphism from the open set of realizations for which it is admissible onto its
  image. So the image of an open neighbourhood $O$ of $vb(x)_0$ in $cal(S)$, which is the image
  of the open set ${vb(x) : Psi_x dot vb(x) in O}$, is open. Hence a neighbourhood of the class of
  $vb(x)_0$ in $Rpr(cal(P))$ is homeomorphic to a neighbourhood of $vb(x)_0$ in $cal(S)$.
]

== The tangent cone and the proof of part (2) <sec-c24-cone>

By @prop-second-pre (3) the forms $Q_omega$, restricted to $K = ker J_(x_0)$, are defined
on $K \/ triv_(x_0)$, which we identify with $M = K inter triv_(x_0)^perp$. For matrices
$A, B$ of the same size, $ip(A, B) = sum_(k l) A_(k l) B_(k l)$.

#proposition(name: "normal form; computed")[
  There are linear coordinates
  $(X, Y, vb(v)) in bb(R)^(4 times 2) times bb(R)^(4 times 2) times (bb(R)^2)^6$ on $M$, defined
  over $bb(Q)$, and a linear isomorphism $Xi : Omega(vb(x)_0) -> bb(R)^(2 times 2)$ such that
  for all $omega in Omega(vb(x)_0)$ and all $vb(u) = (X, Y, vb(v)) in M$
  $ Q_omega (vb(u)) = 2 ip(Xi(omega), psi(vb(u))), wide
    psi(X, Y, vb(v)) = X^top Y + sum_(r=1)^6 (g_r vb(v)_r) (sigma vb(v)_r)^top, $ <eq-c24-nf>
  where $sigma = mat(1, 0; 0, -1)$ and
  $ g_1 = mat(1, -2; -1, 0), quad g_2 = mat(-1, 2; -1, 0), quad g_3 = mat(2, -1; 0, 1), \
    g_4 = mat(1, 1; 1, -1), quad g_5 = mat(-2, 1; 0, 1), quad g_6 = mat(-1, -1; 1, -1) . $
  The central symmetry $-1$ of $P(vb(x)_0)$ acts on $M$ by $(X, Y, vb(v)) |-> (-X, -Y, vb(v))$.
] <prop-c24-nf>

_What is computed._ The program `code/cell24_cone.py` computes, in exact rational
arithmetic, a basis of $M$ in which the four forms have this shape; it finds the basis
from the decomposition of $M$ under the symmetries that act trivially on $Omega(vb(x)_0)$.
The identity @eq-c24-nf does not depend on how the basis was found: a second program,
`code/cell24_check_cone.py`, takes as input only the $28$ basis vectors in $bb(Q)^192$ (written by
`code/cell24_basis.py` to the file `code/data/cell24-basis.json`), checks
that they lie in $K$ and span a complement of $triv_(x_0)$, evaluates the forms $Q_omega$
from their definition, and compares them with the right-hand side of @eq-c24-nf (the
matrix of $Xi$ is invertible; in the basis of $Omega(vb(x)_0)$ used by the program its
determinant is $-82944$), and checks the statement on $-1$. We do not print the basis.

The set $C = {vb(u) in M : psi(vb(u)) = 0}$ is the cone of @eq-c24-cone: a sum of ten matrices of
rank at most one, $X_k^top Y_k$ for the rows $X_k, Y_k$ of $X, Y$, and $(g_r vb(v)_r)(sigma vb(v)_r)^top$,
vanishes. The following lemma collects what we use; it is proved from
@eq-c24-nf without further computation. We write $d psi_u$ for the derivative of $psi$ at $vb(u)$.

#lemma[
  #set enum(numbering: "(a)")
  + The quadratic form $tr psi$ on $M$ is non-degenerate of signature $(14, 14)$. Hence
    $C$ contains no linear subspace of dimension greater than $14$. It contains the
    $8$-dimensional subspaces ${Y = 0, vb(v) = vb(0)}$ and ${X = 0, vb(v) = vb(0)}$, and it is not a linear
    subspace.
  + If $vb(u) = (X, Y, vb(v)) in C$ and $rk X = 2$ or $rk Y = 2$, then
    $d psi_u : M -> bb(R)^(2 times 2)$ is onto. These points are dense in $C$. So $C$ is the
    closure of a smooth manifold of dimension $24$.
  + The complex zero set of $psi$ in $bb(C)^28$ is irreducible of dimension $24$ and of
    degree $16$, and the four entries of $psi$ generate a prime ideal.
  + At the points $vb(u) = (X, 0, vb(0)) in C$ with $rk X = 1$ the rank of $d psi_u$ is $2$.
] <lem-c24-cone>

#proof[
  (a) $tr X^top Y = sum_(k l) X_(k l) Y_(k l)$ has signature $(8, 8)$, and
  $tr (g_r vb(v))(sigma vb(v))^top = vb(v)^top sigma g_r vb(v)$ is a binary quadratic form with
  symmetric matrix of determinant $-1\/4$, $-9\/4$, $-9\/4$, $1$, $7\/4$, $-2$
  for $r = 1, ..., 6$; it is indefinite for $r = 1, 2, 3, 6$, equal to $v_1^2 + v_2^2$ for
  $r = 4$, and negative definite for $r = 5$. This gives $(8 + 4 + 2, 8 + 4 + 2)$. A
  subspace on which a non-degenerate form of signature $(14, 14)$ vanishes has dimension at
  most $14$. If $X^top Y != 0$, then $(X, 0, vb(0))$ and $(0, Y, vb(0))$ lie in $C$ and their sum
  does not.

  (b) The derivative of $psi$ in the direction $(0, Y', vb(0))$ is $X^top Y'$, and
  $Y' |-> X^top Y'$ is onto if $rk X = 2$; in the same way for $Y$. Let $vb(u) in C$ with
  $rk X <= 1$ and $rk Y <= 1$. The columns of $Y$ span at most a line, so there is a matrix
  $X_1$ of rank $2$ with $X_1^top Y = 0$. Then $(X + t X_1, Y, vb(v)) in C$ for all $t$, and
  $rk (X + t X_1) = 2$ for all but at most two values of $t$, because a $2 times 2$ minor
  that does not vanish on $X_1$ is a polynomial of degree $2$ in $t$.

  (c) Every irreducible component of the complex zero set $C_bb(C)$ has dimension at least
  $28 - 4 = 24$ [Har77, Prop. I.7.1]. On the open set ${rk X = 2}$ the equation
  $psi = 0$ is an inhomogeneous linear system of rank $4$ for $Y$, so this part of
  $C_bb(C)$ is smooth and irreducible of dimension $8 + 12 + 4 = 24$; the same holds for
  ${rk Y = 2}$, and the two parts have a common point, for example $X = (vb(e)_1, vb(e)_2)$,
  $Y = (vb(e)_3, vb(e)_4)$, $vb(v) = vb(0)$. The rest of $C_bb(C)$ lies in
  ${rk X <= 1, rk Y <= 1}$, and for fixed $X, Y$ the points $vb(v)$ form a proper closed
  subset of $bb(C)^12$; so it has dimension at most $5 + 5 + 11 = 21$ and contains no
  component. Hence $C_bb(C)$ is irreducible of dimension $24$. Four forms whose zero set
  has codimension $4$ in a polynomial ring form a regular sequence (localize at the irrelevant ideal and use
  [BH93, Thm 2.1.2(c)]), so the quotient ring is a complete intersection, Cohen–Macaulay by
  [Eis95, Prop. 18.13], with Hilbert series
  $(1 - t^2)^4 \/ (1 - t)^28 = (1 + t)^4 \/ (1 - t)^24$, of degree $16$, and without embedded
  primes [Eis95, Cor. 18.14]. Its zero set is irreducible, so the ideal is primary to the
  ideal $frak(p)$ of $C_bb(C)$; and it is radical at the points where $d psi$ is onto, so its
  localization at $frak(p)$ is $frak(p)$. So it equals $frak(p)$ and is prime, and $C_bb(C)$ has degree $16$. (Cross-check: `code/cell24_check_cone.py --groebner`
  finds this dimension and Hilbert series over the field with $32003$ elements.)

  (d) The image of $d psi_u$ is ${X^top Y'}$, of dimension $2 rk X$.
]

#proof(title: [Proof of @thm-c24 (2)])[
  Let $hat(C) = {vb(u) in K : Q_omega (vb(u)) = 0 "for all" omega}$ as in @prop-second-pre. By
  @prop-second-pre (3) and @eq-c24-nf, $hat(C) = triv_(x_0) + C$, and the tangent cone lies
  in $hat(C)$ by @prop-second-pre (2). For the other inclusion we check the hypothesis of
  @prop-second-pre (4). For $vb(u) = vb(tau) + vb(m)$ with $vb(tau) in triv_(x_0)$, $vb(m) in C$ and for
  $vb(v) in M$ we have $B_omega (vb(u), vb(v)) = ip(Xi(omega), d psi_m (vb(v)))$. Since $Xi$ is an
  isomorphism, the map $vb(v) |-> (omega |-> B_omega (vb(u), vb(v)))$ is onto $Omega(vb(x)_0)^*$ iff
  $d psi_m$ is onto. By @lem-c24-cone (b) this holds on a dense subset of $hat(C)$. So the
  tangent cone is $hat(C)$. The properties of $C$ are @lem-c24-cone (a)–(c).

  Let $N$ be a $C^1$ submanifold with $vb(x)_0 in N subset R0(cal(P))$. Its tangent space at
  $vb(x)_0$ is its tangent cone, so it is a linear subspace of $triv_(x_0) + C$. Its image in
  $K \/ triv_(x_0) = M$ is a linear subspace of $C$, of dimension at most $14$, and
  $dim N <= 24 + 14$.

  Finally, $dim_(vb(x)_0) R0(cal(P)) <= 48$. Let $Z subset bb(C)^192$ be the complex zero set
  of $Phi$. The initial forms at $vb(x)_0$ of the incidence equations are the rows of $J_(x_0)$,
  and $omega^top Phi(vb(x)_0 + vb(h)) = Q_omega (vb(h))$ for $omega in Omega(vb(x)_0)$, because $Phi$ is
  quadratic. So the tangent cone of $Z$ at $vb(x)_0$, the common zero set of the initial forms of
  all elements of the ideal generated by the incidence equations, lies in the set of all
  $vb(u)$ in the complexification of $K$ with $Q_omega (vb(u)) = 0$ for all $omega$. As above
  (@prop-second-pre (3) and @eq-c24-nf are polynomial identities) this set is the sum of the
  complexification of $triv_(x_0)$ and the complex zero set of $psi$, of dimension $24 + 24$ by
  @lem-c24-cone (c). The dimension of a variety at a point is the dimension of its tangent
  cone there [Har92, Lecture 20, p. 253], and the real local dimension is at most the complex
  one. (The bound is also [BS26, Thm 1.2 and its proof]; the method is that of
  [BS26], with the dimension of the cone from @lem-c24-cone.) For the other inequality let
  $vb(u) in hat(C)$ be as in @prop-second-pre (4), with the arc
  $vb(x)(epsilon) = vb(x)_0 + epsilon vb(u) + O(epsilon^2)$ in $R0(cal(P))$. We show that
  $c(vb(x)(epsilon)) = 0$ for small $epsilon > 0$; then $R0(cal(P))$ is a manifold of dimension
  $48$ near $vb(x)(epsilon)$ by @prop-smooth-pre (1). Since $Phi$ is quadratic,
  $omega^top Phi(vb(x)_0 + vb(h)) = Q_omega (vb(h))$ for all $vb(h)$ and all $omega in Omega(vb(x)_0)$, hence
  $omega^top J_(x_0 + h) = 2 B_omega (vb(h), dot)$, and $J_(x_0 + h) - J_(x_0)$ is linear in $vb(h)$.
  Suppose that there are $epsilon_k -> 0$ and stresses $rho_k$ of $vb(x)(epsilon_k)$ of norm
  $1$. We may assume $rho_k -> rho$; then $rho in Omega(vb(x)_0)$. Write
  $rho_k = omega_k + eta_k$ with $omega_k in Omega(vb(x)_0)$ and $eta_k -> 0$. For $vb(v) in K$,
  $ 0 = rho_k^top J_(x(epsilon_k)) vb(v) = 2 epsilon_k B_(omega_k) (vb(u), vb(v)) + O(epsilon_k^2)
    + eta_k^top (J_(x(epsilon_k)) - J_(x_0)) vb(v) , $
  and the last term is $o(epsilon_k)$. Dividing by $epsilon_k$ gives $B_rho (vb(u), vb(v)) = 0$ for
  all $vb(v) in K$, which contradicts the choice of $vb(u)$.
]

In particular $vb(x)_0$ is a limit of unobstructed realizations, near which $R0(cal(P))$ is a
smooth manifold of dimension $48 = NG(cal(P))$; this is also contained in [RSZ20, Prop. 5.8 (3) and Cor. 5.9]. By
@lem-c24-cone (d) the quadratic map $psi$ is degenerate at some real points of $C$ other
than $vb(0)$, so the theorems that identify the germ of a zero set with its quadratic cone do
not apply.

== All realizations <sec-c24-global>

#proposition[
  Let $E$ be the set of the four incidences of the vertex $(-1, 0, -1, 0)$ with the facets
  $-vb(e)_3$ and $(-1/2, -1/2, -1/2, 1/2)$, and of the vertex $(-1, 0, 0, -1)$ with the facets
  $-vb(e)_1$ and $(-1/2, 1/2, -1/2, -1/2)$. Then $I(cal(P)) - E$ has a peeling order
  (computed), so $cal(P)$ is of class $cal(C)_4$ and not of class $cal(C)_3$. Consequently
  $c(vb(x)) <= 4$ at every realization $vb(x)$ of the $24$-cell, every local dimension of
  $R0(cal(P))$ is at most $51$, and
  $ 48 <= dim R0(cal(P)) <= 51 . $
] <prop-c24-global>

#proof[
  A peeling order is found by deleting nodes greedily (`code/cell24_peel.py`;
  $sum_l (4 - abs(N_l)) = 52$). The type is not of class $cal(C)_3$, since $c(vb(x)_0) = 4$
  (@prop-tower-pre (3)). By @prop-tower-pre the tower $Z_E$ is a smooth irreducible
  variety of dimension $NG(cal(P)) + 4 = 52$, its set $Z_E (bb(R))$ of real points is a
  manifold of dimension $52$ that contains $R0(cal(P))$, and $R0(cal(P))$ is open in the
  zero set in $Z_E (bb(R))$ of the four functions $f_e = vb(w)_i dot vb(b)_j - 1$, $e = (i, j) in E$;
  moreover $c(vb(x)) <= 4$. If $dim_(vb(y)) R0(cal(P)) = 52$ for some $vb(y)$, then by @prop-tower-pre (4)
  $R0(cal(P))$ is a manifold of dimension $52$, and $dim_(vb(x)_0) R0(cal(P)) = 52$. This contradicts @thm-c24 (2). The lower bound is
  $dim_(vb(x)_0) R0(cal(P)) = 48$.
]

The bounds $48 <= dim R0(cal(P)) <= 52$ are [RSZ20, Thm 5.7], and its proof shows that $c(vb(x)) <= 4$ at every centered realization; what is added here is the bound $51$. Here $dim$ is the largest
local dimension. @tab-c24 collects the data.

#figure(
  text(size: 8.5pt, table(
    columns: (3.6cm, 2.4cm, 0.8cm, 1.5cm, 1.7cm, 1fr), align: left, stroke: 0.4pt, inset: 4pt,
    [*realization*], [*$f$-vector*], [*$NG$*], [*corank of $J$*], [*local dimension*], [*how obtained*],
    [regular, $vb(x)_0$], [$(24, 96, 96, 24)$], [$48$], [$4$], [$48$],
    [[RSZ20, Prop. 5.8 (1)], @lem-c24-stress; [BS26, Thm 1.2] and @thm-c24 (2)],
    [points near $vb(x)_0$ on the arcs of @prop-second-pre (4)], [], [], [$0$], [$48$],
    [proved (proof of @thm-c24 (2))],
    [curves I, II of @lem-c24-sym, $s != 0$ close to $0$], [], [], [$>= 2$; $= 2$ for all but finitely many $s$], [$<= 48$],
    [computed (rank at most $142$ at $287$ values of $s$, hence on the curves; rank $142$ at $s = plus.minus 1\/10$, $1\/1000$), `code/cell24_symmetric.py`],
    [every realization], [], [], [$<= 4$], [$<= 51$], [@prop-c24-global (peeling order computed)],
  )),
  caption: [The $24$-cell. On the curves the entries of $J$ are polynomials of degree at most
    $2$ in $s$, so a $143$-minor has degree at most $286$. The third row shows that near
    $vb(x)_0$ there are obstructed realizations that are not projectively equivalent to $vb(x)_0$:
    the corank is $2$ there and $4$ at $vb(x)_0$ (@lem-inv-pre (1)). The bound $48$ in this row
    holds because $dim_(vb(x)_0) R0(cal(P)) = 48$.],
) <tab-c24>

*Open.* We do not know whether $dim R0(cal(P)) = 48$, that is, whether the set of
realizations with $c(vb(x)) >= 1$ has dimension at most $48$; a count of points of the tower
over the fields with $11$ and $13$ elements (`code/cell24_pointcount.py`) found no sign of
a larger component. This is only weak evidence, because all points of the incidence variety that
were found ($81$ and $62$ among $318511$ and $447215$ points of the tower) are degenerate: two
vertices or two facets coincide. We do not know whether every local
dimension is at least $48$: over $bb(R)$ four equations on a $52$-dimensional manifold can
cut out less, as in @sec-ng. In particular purity is open, also near $vb(x)_0$, where all
local dimensions are at most $48$. And we do not know whether $R0(cal(P))$ is near $vb(x)_0$
homeomorphic to the tangent cone $bb(R)^24 times C$, nor the homology of the link of $C$,
nor whether the bounds $14$ and $38$ are attained.

#remark(name: "unlabelled realizations")[
  @thm-c24 (1) is a statement about labelled realizations. For the quotient of $Rpr(cal(P))$ by
  the $1152$ combinatorial automorphisms of the $24$-cell, which act by relabelling, a
  different argument, of orbifold type, is needed; we do not carry it out here.
]
