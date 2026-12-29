#import "../preamble.typ": *

= Introduction <sec-intro>

The _realization space_ of a $d$-polytope is the space of all polytopes with the same
labelled face lattice. A realization with the origin in its interior can be described by its
vertices $vb(w)_1, ..., vb(w)_N in bb(R)^d$ together with vectors
$vb(b)_1, ..., vb(b)_M in bb(R)^d$ such that the $j$-th facet lies in the hyperplane
${vb(y) : vb(b)_j dot vb(y) = 1}$. These are $d(N + M)$ unknowns, and they satisfy one
equation $vb(w)_i dot vb(b)_j = 1$ for each of the $mu$ incident pairs of a vertex and a facet;
up to open conditions, these equations describe the realization space. The number
$NG = d(N + M) - mu$ of unknowns minus equations is the _natural guess_ for its dimension
[Zie11], [RSZ20]. Subtracting the dimension $d(d+2)$ of the group of projective
transformations, one obtains the natural guess for the dimension of the realization space
modulo projective transformations. If the equations are independent at a realization, then
near it the realization space is a smooth manifold of dimension $NG$; a linear dependency
between their differentials is an _incidence stress_ (@sec-jac).

The hypersimplices $Delta(n,k)$, the convex hulls of the $0\/1$-vectors with $k$ ones in
$bb(R)^n$, are a classical family of $(n-1)$-polytopes for which this count fails badly. We have
$ NG(Delta(n,k)) - d(d+2) = (n-1)^2 - binom(n,k) $
(see @eq-hyp-ng), which is negative for $3 <= k <= n - 3$ and $n >= 8$, although the realization
space is never empty. Grande, Padrol and Sanyal
[GPS18] showed that for $k = 2$ the realization space modulo projective transformations is
an open ball of dimension $binom(n-1,2)$, and that for all $k$ its dimension is at most
$binom(n-1,2)$ (@thm-gps). They remark that they cannot exclude that it is disconnected, with
components of different dimensions [GPS18, §1.4]. For $3 <= k <= n - 3$ we know of no results
on the dimension other than this upper bound.

We determine the dimension at the standard hypersimplex. By [GPS18], a realization of
$Delta(n,k)$ near the standard one is encoded, up to scalings of rows and columns, by an
$n times n$ matrix $G$ all of whose principal $k$-minors vanish, near the matrix
$G_0 = vb(1) vb(1)^top - k dot "Id"$ of the standard hypersimplex (@sec-hyp-model). We construct
such matrices from the Weierstrass $sigma$-function: for $vb(x) in bb(C)^n$, $epsilon in bb(C)$
and invariants $g = (g_2, g_3) in bb(C)^2$,

$ Gamma(vb(x), epsilon, g)_(i j) = sigma(x_i - x_j + (k-1) epsilon) / sigma(x_i - x_j - epsilon), wide 1 <= i, j <= n . $

By a determinant formula of Frobenius all principal $k$-minors of $Gamma(vb(x), epsilon, g)$
vanish, and $Gamma(vb(x), epsilon, g) -> G_0$ as $epsilon -> 0$ (@prop-hyp-family).

To state the result we need three terms. For a real $n times n$ matrix $G$ let
$C(G) = {vb(z) in bb(R)^n : vb(z) >= vb(0), thick vb(z)^top G >= vb(0)}$. We say that $G$ is a
_matrix of_ a realization $P$ of $Delta(n,k)$ if a linear isomorphism takes the
cone over $P$ to $C(G)$, with the facets
${z_i = 0}$ and ${(vb(z)^top G)_j = 0}$ in the places of the facets ${z_i = 0}$ and ${z_j = 1}$
of the standard hypersimplex. A matrix of $P$ is unique up to scalings of rows
and columns by positive numbers, and projectively equivalent realizations have the same
matrices (@lem-hyp-model). By _the family_ we mean the matrices $Gamma(vb(x), epsilon, g)$ and
their scalings.

#theorem[
  Let $3 <= k <= n - 3$.

  (a) Let $vb(x)$ and $g$ be real with $sigma(x_i - x_j) != 0$ for $i != j$. For every
  sufficiently small real $epsilon != 0$ the matrix $Gamma(vb(x), epsilon, g)$ is a matrix of the
  realization $C(Gamma(vb(x), epsilon, g)) inter {sum_i z_i = k}$ of $Delta(n,k)$, and these
  realizations converge to the standard hypersimplex
  as $epsilon -> 0$. The realizations that have a matrix of the family with real parameters form a subset of the
  realization space of Hausdorff dimension $(n^2 - 1) + (n + 1)$, that is, of dimension $n + 1$
  modulo projective transformations.

  (b) At the standard hypersimplex the dimension of the realization space modulo projective
  transformations is exactly $n + 1$. The number of infinitesimal moduli there (@sec-jac) is
  $binom(n-1,2) > n + 1$, and the number of independent incidence stresses is
  $binom(n,k) - binom(n,2)$.

  (c) Let $U$ be the set of real parameters $(vb(x), epsilon, g)$ for which
  $Gamma(vb(x), epsilon, g)$ is a matrix of a realization; it is open. There is a closed nowhere
  dense subset $B$ of $U$ such that for every $(vb(x), epsilon, g) in U without B$ and every
  realization $P$ with the matrix $Gamma(vb(x), epsilon, g)$ the following holds: near $P$ the
  realization space is a smooth manifold of dimension $(n^2 - 1) + (n + 1)$, every realization
  near $P$ has a matrix of the family with real parameters, and the number of independent
  incidence stresses at $P$ is $binom(n,k) - n(n-3)$.

  (d) For $n <= 8$ every realization sufficiently close to the standard hypersimplex has a
  matrix in the Zariski closure of the set of all matrices
  $T thin Gamma(vb(x), epsilon, g) thin T'$ with complex $vb(x), epsilon, g$ and invertible complex
  diagonal matrices $T, T'$.
] <thm-hyp>

So at the standard hypersimplex the realization space modulo projective transformations
has dimension $n + 1$, between the natural guess $(n-1)^2 - binom(n,k)$ and the upper bound
$binom(n-1,2)$ of [GPS18] (@tab-hyp). Parts (a) and (b) are proved by hand (@prop-hyp-family,
@cor-hyp-dim). Part (c) is proved by a reduction of all pairs $(n,k)$ to one exact rank
computation for $(n,k) = (6,3)$ (@thm-hyp-smooth). Part (d) rests on computations of Hilbert
series and of ranks for $n = 6, 7, 8$ (@prop-hyp-prime); we ask in @q-ell whether it holds for all $n$. We prove nothing about
realizations that are far from the standard one and from the family. In particular the
question of [GPS18, §1.4] about further components stays open.

#figure(
  placement: auto,
  table(
    columns: 8, align: center,
    table.header([$(n,k)$], [vertices, facets], [$NG$], [$NG - d(d+2)$], [$n + 1$], [$binom(n-1,2)$], [$corank J$ at $G_0$], [$corank J$, generic]),
    [$(6,3)$], [$20, 12$], [$40$], [$5$], [$7$], [$10$], [$5$], [$2$],
    [$(7,3)$], [$35, 14$], [$49$], [$1$], [$8$], [$15$], [$14$], [$7$],
    [$(8,4)$], [$70, 16$], [$42$], [$-21$], [$9$], [$21$], [$42$], [$30$],
    [$(10,5)$], [$252, 20$], [$-72$], [$-171$], [$11$], [$36$], [$207$], [$182$],
  ),
  caption: [Hypersimplices, $d = n - 1$. $NG = 2n(n-1) - binom(n,k)$ is the natural guess; the
    next three columns are the natural guess, the dimension at the standard hypersimplex and
    the upper bound of [GPS18], all modulo projective transformations. $corank J$ is the number
    of independent incidence stresses, at the standard hypersimplex ($G_0$) and at generic
    points of the family (@thm-hyp (b), (c)). At generic points the local dimension $n^2 + n$
    of $R0$ equals $NG + corank J$; at $G_0$ it is smaller.],
) <tab-hyp>

*The method.* The upper bound in (b) is a second-order argument. At $G_0$ the
$binom(n,k)$ minors have only $binom(n,2)$ independent differentials, and their common kernel,
modulo the scalings, is the space $Z^2_n$ of closed $2$-cochains on $n$ points, of dimension
$binom(n-1,2)$ (@lem-hyp1). Every linear relation between the differentials gives a quadratic
condition on tangent vectors, and these conditions define a cone $cal(Q)_n subset Z^2_n$: a
closed cochain $c$ lies in $cal(Q)_n$ iff $c_(i j l)^2 = s_(i j) + s_(j l) + s_(i l)$ for
some function $s$ on pairs (@lem-hyp2). We show by an elementary argument
with Möbius transformations that every component of $cal(Q)_n$ has dimension at most $n + 1$
(@thm-hyp-cone). The directions of the family at $G_0$ are the cochains
$c_(i j l) = zeta(x_i - x_j) + zeta(x_j - x_l) + zeta(x_l - x_i)$ of the Weierstrass
$zeta$-function, and by an identity of Frobenius and Stickelberger they lie in $cal(Q)_n$; they
form the unique component of dimension $n + 1$. Part (c) uses that inverting the matrix
exchanges $k$ and $n - k$ (Wheeler [Whe15]), and that principal submatrices are the matrices of
the facets ${z_i = 0}$.

The family is related to the elliptic Ruijsenaars–Schneider system, whose Lax matrix in the
form of Krichever and Zabrodin [KZ95] has the same shape (@rem-hyp-is).

*Computations.* Parts (a) and (b) of @thm-hyp are proved without a computer. Part (c) rests on
the rank of one rational $20 times 36$ matrix (proof of @thm-hyp-smooth), and part (d) on
Hilbert series and one rank of a Jacobian matrix for each of $n = 6, 7, 8$ (@prop-hyp-prime). The remarks marked as computed use further
finite checks. The last two columns of @tab-hyp follow from @thm-hyp; they were also computed directly
from the incidence equations, at the standard hypersimplex and at the point $x_i = 7i$,
$epsilon = 1$, $g = 0$ of the family (`code/stresses_table.py`). All computations on which a proof rests were done in
SageMath, with Singular, in exact arithmetic over $bb(Q)$ unless a prime field is named. Some additional tests use floating-point numbers. The
programs are in the folder `code/`; they are named where they are used.

*Organisation.* @sec-prelim collects the facts on realization spaces that we use.
@sec-hyp introduces the hypersimplices and the matrix model of [GPS18]. @sec-hyp-family
constructs the family, @sec-hyp-first computes the first and second order at $G_0$, and
@sec-hyp-cone determines the dimension of $cal(Q)_n$ and proves (b). @sec-hyp-small
treats $n <= 8$ and proves (d), and @sec-hyp-smooth treats the generic points of the family and
proves (c).
