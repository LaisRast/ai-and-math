#import "../preamble.typ": *
#import "../figures/slack-ideals.typ": fig-double-point

#set enum(numbering: "(1)")

= Slack ideals <sec-slack>

Gouveia, Macchia, Thomas and Wiebe describe the realizations of a polytope $P$ modulo
projective transformations by an ideal $I_P$ in a polynomial ring, the _slack ideal_
[GPRT17, Def. 5.1], [GMTW19], [GMTW20]; the definitions are recalled in @sec-sl-def. Their first open
problem is [GMTW20, Problem 6.1]: "Is $I_P$ a radical ideal? If not, what are the simplest
counterexamples?" Macchia and Wiebe "have no examples of non-radical slack ideals"
[MW20, Remark 2]. We give one.

#theorem[
  Let $G = (vb(g)_0, ..., vb(g)_15)$ be the $16$ vectors in $bb(R)^3$ of @tab-sl. Then $G$ is a Gale
  diagram of a $12$-polytope $P$ with $16$ vertices, $182$ facets and rational vertex
  coordinates (the vectors $7 vb(g)_0$, $2 vb(g)_1$, $2 vb(g)_12$ and the other $vb(g)_i$ form a Gale
  transform). The slack ideal $I_P$ is not
  radical. More precisely, let $s$ be the slack matrix of $P$. Near $s$ the slack variety
  $V(I_P)$ is a complex manifold of dimension $200 = (16 + 182 - 1) + 3$ (the dimension $n + m - 1$ of the orbits of the row and column scalings, plus $3$), and the Zariski
  tangent space at $s$ of the scheme defined by $I_P$ has dimension $201$.
] <thm-sl>

The proof is in @sec-sl-proof. It uses the list of the positive circuits of $G$, which is a
finite enumeration and was computed. In @sec-sl-d6 we give two projectively unique
$6$-polytopes whose slack ideals are prime and binomial but not toric in the sense of
[GMTW20] (@thm-sl-d6), and in @sec-sl-cons two consequences of @sec-ng and @sec-nonmfd.

*Idea.* For a polytope with $d + 4$ vertices, the slack matrices near $s$ correspond to the
Gale diagrams near $G$, and so to configurations of points in the plane in which certain
triples are collinear, namely the cofacets of size $3$ (@sec-gale). This holds for the
equations and not only for their solutions (@lem-sl-transfer). So we need a planar
incidence problem whose solution is a single point that the equations see twice. We use a
chain of three perspectivities: a point $vb(x)$ on a line $L$ is projected from a centre onto a
second line, from there onto a third line, and from there back to $L$. The chain closes iff
$vb(x)$ is a fixed point of a projective map of $L$ to itself, a quadratic equation for the
position $sigma$ of $vb(x)$ on $L$. If the map is parabolic, the equation is
$(sigma - sigma_0)^2 = 0$: there is one solution, but the space of solutions is the double
point $Spec bb(C)[sigma] \/ ((sigma - sigma_0)^2)$. In @tab-sl the points $10$, $11$, $12$
form such a chain over the rigid configuration of the points $0, ..., 9$; the map is
$sigma |-> 9 \/ (6 - sigma)$ and the equation is $2 (sigma - 3)^2 = 0$ (@fig-sl). The
function $sigma - 3$ is nilpotent and not zero. It is the determinant of the points
$6, 9, 10$, which are collinear in the configuration although no facet of $P$ forces this.

== Slack matrices and the slack ideal <sec-sl-def>

Let $cal(P)$ be the combinatorial type of a $d$-polytope with $n$ vertices, $m$ facets and
$mu = f_(0,d-1)$ incidences, and let $vb(x) = (vb(w), vb(b)) in R0(cal(P))$ (@sec-rs). The _slack matrix_
of $vb(x)$ is the $n times m$ matrix $s = (1 - vb(w)_i dot vb(b)_j) = (H_j (vb(V)_i))$. Its entries are
non-negative, and $s_(i j) = 0$ iff $i in F_j$. Let $V$ be the $n times (d+1)$ matrix with
rows $vb(V)_i = (vb(w)_i, 1)$ and $W$ the $(d+1) times m$ matrix whose #box[$j$-th] column is the
coefficient vector $(-vb(b)_j, 1)$ of $H_j$. Then $s = V W$, and $V$, $W$ and $s$ have rank
$d + 1$. In [GMTW19, §2] a slack matrix is defined from any facet description of any
realization; these matrices are the matrices $s$ above with the columns multiplied by
positive numbers.

The _symbolic slack matrix_ $S_P (y)$ is obtained from $s$ by replacing each non-zero entry
by a variable $y_(i j)$; there are $N = n m - mu$ variables. The _slack ideal_ is
$ I_P = M_P : (product y_(i j))^infinity subset bb(C)[y], quad M_P = "the ideal of the" (d+2)"-minors of" S_P (y) $
[GPRT17, Def. 5.1], [GMTW19, eq. (4)]. It depends only on $cal(P)$. The _slack variety_ is
$V(I_P) subset bb(C)^N$, and $V_+(I_P) = V(I_P) inter bb(R)_(>0)^N$ is its positive part. By
the _slack scheme_ we mean $Spec bb(C)[y] \/ I_P$. We use the following facts.

- *(S1)* $V_+(I_P)$ is the set of the matrices $D_1 s D_2$, where $s$ is the slack matrix of
  a realization and $D_1$, $D_2$ are diagonal matrices with positive diagonal; it is also
  the set of non-negative matrices of rank $d + 1$ with the support of $s$
  [GMTW19, Thm 2.5, Thm 3.2]. Every matrix with the support of $s$ has rank at least $d + 1$
  [GMTW19, Lemma 3.1].
- *(S2)* The orbits of the group $bb(R)_(>0)^n times bb(R)_(>0)^m$ of row and column scalings
  on $V_+(I_P)$ correspond to the classes of projectively equivalent realizations
  [GMTW19, Cor. 3.4].
- *(S3)* Let $s$ be a point of $V(I_P)$ with non-zero coordinates. Then $product y_(i j)$ is
  a unit in the local ring of $bb(C)^N$ at $s$, so $I_P$ and $M_P$ generate the same ideal
  there: near $s$ the slack scheme is the scheme of matrices of rank at most $d + 1$ in the
  linear space of matrices that vanish at the incidences.

A point $(lambda, kappa)$ of the complex torus $(bb(C)^*)^n times (bb(C)^*)^m$ fixes $s$ iff
$lambda_i kappa_j = 1$ for all $i in.not F_j$. So if the _non-incidence graph_ (vertices and
facets of $P$, with an edge for each pair $i in.not F_j$) is connected, the orbits of the torus
have dimension $n + m - 1$. The next proposition compares the slack variety near $s$ with
the realization space near $vb(x)$: both are quotients of the same variety of pairs of matrices.

#proposition(name: "dimensions")[
  Let $vb(x) in R0(cal(P))$, let $s$ be its slack matrix, $J = J_x$ and $c(P) = corank J$.
  + The Zariski tangent space of the slack scheme at $s$ has dimension
    $ (n + m - 1) + dim ker J - d(d+2) = (n + m - 1) + NG(cal(P)) - d(d+2) + c(P). $
  + The complex dimension of $V(I_P)$ at $s$ is at least $(n + m - 1) + NG(cal(P)) - d(d+2)$.
    If $c(P) = 0$, then equality holds, the slack scheme is smooth at $s$, and $s$ lies on
    only one irreducible component of $V(I_P)$.
  + The real dimension of $V_+(I_P)$ at $s$ is $(n + m - 1) + dim_(vb(x)) R0(cal(P)) - d(d+2)$.
] <prop-sl-dim>

#proof[
  Let $cal(X)$ be the scheme of pairs $(A, B)$ of an $n times (d+1)$ matrix and a
  $(d+1) times m$ matrix with $(A B)_(i j) = 0$ for all $i in F_j$. It contains $(V, W)$.

  _Step 1._ Choose sets $R$ of $d + 1$ rows and $K$ of $d + 1$ columns such that $s_(R,K)$ is
  invertible. For an $n times m$ matrix $S$ near $s$, row and column operations transform
  $S$ into the block diagonal matrix of $S_(R,K)$ and
  $S_(R^c,K^c) - S_(R^c,K) S_(R,K)^(-1) S_(R,K^c)$. So near $s$ the ideal of the
  $(d+2)$-minors is generated by the entries of the second block, and the map
  $S |-> (S_(dot,K) S_(R,K)^(-1) V_R, thick V_R^(-1) S_(R,dot))$ is an isomorphism of the scheme
  of matrices of rank at most $d + 1$ near $s$ onto a neighbourhood of $(V, W)$ in the affine
  space of pairs $(A, B)$ with $A_R = V_R$; its inverse is $(A, B) |-> A B$. By (S3), the
  slack scheme near $s$ is therefore isomorphic to
  $cal(X)_R = {(A, B) in cal(X) : A_R = V_R}$ near $(V, W)$. Moreover
  $(A, B) |-> ((A A_R^(-1) V_R, thick V_R^(-1) A_R B), thick A_R)$ is an isomorphism of
  $cal(X)$ near $(V, W)$ onto $cal(X)_R times "GL"_(d+1)$ near $((V, W), V_R)$.

  _Step 2._ Near $(V, W)$ write the rows of $A$ as $a_i (vb(w)'_i, 1)$ and the columns of $B$ as
  $beta_j (-vb(b)'_j, 1)$, with $a_i$, $beta_j$ near $1$. Then
  $(A B)_(i j) = a_i beta_j (1 - vb(w)'_i dot vb(b)'_j)$. So $cal(X)$ is near $(V, W)$ isomorphic to
  $cal(Z) times bb(C)^(n+m)$ near $(vb(x), vb(1))$, where $cal(Z)$ is the scheme defined by the
  incidence equations $Phi = 0$ in $bb(C)^(d(n+m))$.

  Together: near the respective points,
  $ ("slack scheme") times bb(C)^((d+1)^2) tilde.equiv cal(Z) times bb(C)^(n+m), $ <eq-sl-germ>
  and $(d+1)^2 = d(d+2) + 1$. The tangent space of $cal(Z)$ at $vb(x)$ is $ker J$, of dimension
  $d(n+m) - mu + c(P)$; this gives (1). Every irreducible component of $cal(Z)$ through $vb(x)$
  has dimension at least $d(n+m) - mu = NG(cal(P))$ (@prop-smooth-pre (3)), which gives the
  inequality in (2). If $c(P) = 0$, then by (1) the tangent space at $s$ has the dimension of
  this lower bound, so the local ring of the slack scheme at $s$ is regular. All isomorphisms
  are defined over $bb(R)$. The real points of $cal(Z)$ near $vb(x)$ are the points of
  $R0(cal(P))$ (@prop-rzero-pre), and the real points of the slack scheme near $s$ are the
  points of $V_+(I_P)$, because a real matrix near $s$ is positive on the support of $s$.
  This gives (3).
]

For example, for the polytope of @thm-ng the tangent space at the slack matrix was computed
from the minors: its dimension is $363 = (18 + 344 - 1) + 2$ (`code/slack_tangent.py B`).
By (1), $dim ker J = d(d+2) + 2$ and $c(P) = 1$ there, as stated in @sec-ng-remarks.

== The configuration <sec-sl-config>

#figure(
  text(size: 8.5pt)[
    #table(
      columns: 7, align: left, inset: 3.5pt, stroke: 0.4pt,
      [$vb(p)_0 = (1,0,0)$], [$vb(p)_1 = (0,1,0)$], [$vb(p)_2 = (0,0,1)$], [$vb(p)_3 = (1,1,1)$], [$vb(p)_4 = (0,1,1)$], [$vb(p)_5 = (1,1,0)$], [$vb(p)_6 = (1,0,-1)$],
      [$vb(p)_7 = (0,1,2)$], [$vb(p)_8 = (1,-1,-2)$], [$vb(p)_9 = (3,1,0)$], [$vb(p)_10 = (0,1,3)$], [$vb(p)_11 = (3,5,6)$], [$vb(p)_12 = (3,4,6)$], [],
    )
    #v(0.2em)
    #align(left)[
      *Lines* $cal(L)$ (index sets): $0 thin 1 thin 5 thin 9$ | $0 thin 2 thin 6$ | $0 thin 3 thin 4$ | $0 thin 7 thin 8$ |
      $1 thin 2 thin 4 thin 7 thin 10$ | $1 thin 11 thin 12$ | $2 thin 3 thin 5$ | $3 thin 6 thin 7$ | $3 thin 8 thin 9 thin 11$ |
      $3 thin 10 thin 12$ | $4 thin 5 thin 6 thin 8$ | $5 thin 10 thin 11$ | $7 thin 9 thin 12$. The points $6, 9, 10$ are
      collinear as well; this is the only other collinear triple.

      *Gale vectors:* $vb(g)_i = epsilon_i vb(p)_i$ for $i <= 12$ with
      $epsilon = (+ + - + - + - - - - + - +)$, and the _helpers_ $vb(g)_13 = (-4,-1,-1)$,
      $vb(g)_14 = (-2,-2,-1)$, $vb(g)_15 = (-1,-3,-7)$ in the planes of the lines $0 thin 3 thin 4$,
      $2 thin 3 thin 5$ and $3 thin 10 thin 12$.

      *Positive circuits of size 3*, grouped by line:
      ${0,1,9}$, ${0,5,9}$ | ${0,2,6}$ | ${0,3,13}$, ${3,4,13}$ | ${0,7,8}$ | ${1,4,10}$, ${1,7,10}$, ${2,4,10}$,
      ${2,7,10}$ | ${1,11,12}$ | ${2,3,14}$, ${3,5,14}$ | ${3,6,7}$ | ${3,8,11}$, ${3,9,11}$ | ${3,10,15}$,
      ${10,12,15}$ | ${4,5,6}$, ${4,5,8}$ | ${5,10,11}$ | ${7,9,12}$.
    ]
  ],
  caption: [The $13$ points of the configuration in homogeneous coordinates, its $13$ lines, the
    $16$ vectors $vb(g)_0, ..., vb(g)_15$ (indexed from $0$, as in the data file
    `code/data/nonradical-d12.json`), and their $22$ positive circuits of size $3$.],
) <tab-sl>

The points are constructed as follows (@fig-sl); $i thin j$ denotes the line through the
points $i$ and $j$. The points $0, 1, 2, 3$ are a projective frame, and
$ 4 = 0 thin 3 inter 1 thin 2, quad 5 = 0 thin 1 inter 2 thin 3, quad 6 = 0 thin 2 inter 4 thin 5, quad
  7 = 1 thin 2 inter 3 thin 6, quad 8 = 4 thin 5 inter 0 thin 7, quad 9 = 0 thin 1 inter 3 thin 8. $
The point $10$ lies on the line $1 thin 2$; we write it as $vb(p)_10 (sigma) = (0, 1, sigma)$. Then
$ 11 = 5 thin 10 inter 3 thin 8, quad vb(p)_11 (sigma) = (3 - 2 sigma, 1 - 2 sigma, -2 sigma), \
  12 = 1 thin 11 inter 7 thin 9, quad vb(p)_12 (sigma) = (12 sigma - 18, 10 sigma - 6, 12 sigma). $
(The lines $3 thin 8$ and $7 thin 9$ are $-x + 3y - 2z = 0$ and $-2x + 6y - 3z = 0$.) This uses
every line of $cal(L)$ except $3 thin 10 thin 12$, and
$ det(vb(p)_3, vb(p)_10 (sigma), vb(p)_12 (sigma)) = 2 (sigma - 3)^2, wide det(vb(p)_6, vb(p)_9, vb(p)_10 (sigma)) = sigma - 3. $ <eq-sl-close>
For $sigma = 3$ we get $vb(p)_11 (3) = -vb(p)_11$ and $vb(p)_12 (3) = 6 vb(p)_12$. The line through $vb(p)_3$ and
$vb(p)_12 (sigma)$ meets the line $1 thin 2$ in $(0, 1, 9 \/ (6 - sigma))$; so the chain
$10 -> 11 -> 12 -> 10$ of perspectivities with centres $5$, $1$, $3$ is the map
$sigma |-> 9 \/ (6 - sigma)$, with the only fixed point $sigma = 3$.

#figure(
  fig-double-point,
  caption: [Left: the configuration of @tab-sl in an affine chart (the line $x + 3y - 2z = 0$
    is at infinity). The $13$ lines of $cal(L)$, gray and black, are forced by facets of $P$.
    Black: the chain; $10$ is projected from $5$ to $11$, then from $1$ to $12$, and the line
    through $3$ and $12$ must return to $10$. Hollow: the points $10, 11, 12$, the only ones
    not determined by the frame $0, 1, 2, 3$. Red: the line through $6$, $9$, $10$, which is
    forced by no facet. Right: the chain as a map $sigma |-> sigma'$ of the line $1 thin 2$.
    Its graph touches the diagonal at $sigma = 3$, so the fixed point is a double solution.],
) <fig-sl>

The next lemma is used to pass from the facets of $P$ to the lines.

#lemma(name: "tied triples")[
  Let $lambda$ be a finite index set, let $vb(g)_i$, $i in lambda$, be vectors in $bb(C)^3$, no two
  of them linearly dependent, and let $vb(gamma)_i$, $i in lambda$, be the coordinate functions on
  $(bb(C)^3)^lambda$. Let $cal(T)$ be a set of triples in $lambda$ that covers
  $lambda$ and is connected in the following sense: any two triples of $cal(T)$ are joined by
  a sequence of triples of $cal(T)$ in which consecutive ones share two indices. Then, in
  the local ring of $(bb(C)^3)^lambda$ at $(vb(g)_i)$, the determinants
  $det(vb(gamma)_a, vb(gamma)_b, vb(gamma)_c)$ with ${a, b, c} in cal(T)$ generate the same ideal as the
  determinants of all triples in $lambda$.
] <lem-sl-tie>

#proof[
  Let $Q$ be the quotient of the local ring by the determinants of the triples in $cal(T)$.
  Let ${a, b, c} in cal(T)$. Since $vb(g)_a, vb(g)_b$ are independent, a $2 times 2$ minor of
  $(vb(gamma)_a, vb(gamma)_b)$ is a unit, and by Cramer's rule $det(vb(gamma)_a, vb(gamma)_b, vb(gamma)_c) = 0$
  gives $vb(gamma)_c = alpha vb(gamma)_a + beta vb(gamma)_b$ with $alpha, beta in Q$. Here $alpha$ is a
  unit, because $vb(g)_b, vb(g)_c$ are independent. So any two of $vb(gamma)_a, vb(gamma)_b, vb(gamma)_c$ span
  the same submodule of $Q^3$. Two triples with two common indices therefore have the same
  span, and by connectedness and covering all $vb(gamma)_i$, $i in lambda$, lie in the span of
  two of them. Then all their $3 times 3$ determinants vanish in $Q$.
]

#lemma(name: "the double point")[
  Let $cal(K) subset (bb(C)^3)^13$ be the scheme of the $13$-tuples
  $(vb(gamma)_0, ..., vb(gamma)_12)$ with $det(vb(gamma)_a, vb(gamma)_b, vb(gamma)_c) = 0$ for all triples
  ${a, b, c}$ contained in a line of $cal(L)$. A neighbourhood of $vb(p) = (vb(p)_0, ..., vb(p)_12)$ in
  $cal(K)$ is isomorphic, over $bb(Q)$, to an open subset of
  $ Spec bb(C)[sigma] \/ ((sigma - 3)^2) times bb(C)^21, $
  and on it $det(vb(gamma)_6, vb(gamma)_9, vb(gamma)_10)$ is $sigma - 3$ times a unit.
] <lem-sl-double>

#proof[
  The points on a line are distinct. By @lem-sl-tie, applied to each line with the triples
  that contain its two smallest indices, $cal(K)$ is defined near $vb(p)$ by the $18$ equations
  $det(vb(gamma)_a, vb(gamma)_b, vb(gamma)_c) = 0$, where $a < b$ are the two smallest indices of a line
  and $c$ is another index of it. We solve them in the order of $c$. For
  $c in {4, ..., 9, 11}$ there are two equations, from the two lines used in the
  construction of the point $c$. They are linear in $vb(gamma)_c$ with independent coefficient
  vectors $vb(gamma)_a times vb(gamma)_b$ and $vb(gamma)_(a') times vb(gamma)_(b')$, so they say that
  $vb(gamma)_c = lambda_c (vb(gamma)_a times vb(gamma)_b) times (vb(gamma)_(a') times vb(gamma)_(b'))$ with a
  new coordinate $lambda_c$. For $c = 10$ the only equation gives
  $vb(gamma)_10 = alpha vb(gamma)_1 + beta vb(gamma)_2$ with new coordinates $alpha, beta$. For $c = 12$
  the equations of the lines $1 thin 11 thin 12$ and $7 thin 9 thin 12$ give $vb(gamma)_12$ up to a
  factor $lambda_12$ in the same way, and the equation $E = 0$ of the line
  $3 thin 10 thin 12$ remains. So $cal(K)$ is near $vb(p)$ a hypersurface $E = 0$ in a space
  with the $22$ coordinates $vb(gamma)_0, ..., vb(gamma)_3$, $lambda_c$ ($8$ of them), $alpha$,
  $beta$.

  Near $(vb(p)_0, ..., vb(p)_3)$ we can write $vb(gamma)_i = t_i T vb(p)_i$ for $i <= 3$ with unique
  $T in "GL"_3$ and $t_1, t_2, t_3$, where $t_0 = 1$; this replaces the coordinates
  $vb(gamma)_0, ..., vb(gamma)_3$ by $(T, t_1, t_2, t_3)$. Then
  $vb(gamma)_10 = alpha t_1 T vb(p)_10 (sigma)$ with $sigma = beta t_2 \/ (alpha t_1)$, and $sigma$
  can replace $beta$ as a coordinate. Since
  $(T vb(u) times T vb(v)) times (T vb(u)' times T vb(v)') = det(T) thin T ((vb(u) times vb(v)) times (vb(u)' times vb(v)'))$,
  every $vb(gamma)_c$ is a unit times $T vb(p)_c (sigma)$, where $vb(p)_c (sigma)$ is the point
  constructed above from the standard frame and $vb(p)_10 (sigma)$. By @eq-sl-close, $E$ is a unit
  times $(sigma - 3)^2$, and $det(vb(gamma)_6, vb(gamma)_9, vb(gamma)_10)$ is a unit times $sigma - 3$.
]

== The polytope and the proof of @thm-sl <sec-sl-proof>

#lemma(name: "the data")[
  + No two of the $16$ vectors of $G$ are parallel, and every open half-space of $bb(R)^3$
    contains at least four of them.
  + $G$ has no positive circuit of size $2$, exactly the $22$ positive circuits of size $3$
    of @tab-sl, and $160$ of size $4$.
  + Each circuit of size $3$ lies in a line of $cal(L)$ or in such a line together with its
    helper. On each of these $13$ index sets the circuits of size $3$ are tied in the sense
    of @lem-sl-tie: they cover the set, and they are connected by sharing two indices.
] <lem-sl-data>

#proof[
  (3) is read off from @tab-sl. That the $22$ triples are positive circuits is verified
  directly (for example $vb(g)_3 + 2 vb(g)_10 + vb(g)_15 = vb(0)$). The remaining
  statements are finite enumerations over pairs, triples and quadruples of indices. They
  were computed in exact integer arithmetic with `code/gale_circuits.py A` and with a
  second program, `code/nonradical_verify.py`; the facets were also obtained from a convex
  hull computation of the $16$ vertices (`code/slack_tangent.py A`).
]

The next lemma is the bridge between slack matrices and Gale diagrams.

#lemma(name: "from slack matrices to Gale diagrams")[
  Let $P$ be a $d$-polytope with $n = d + 4$ vertices and $m$ facets that is not a pyramid
  and has no cofacet of size $2$. Let $s$ be the slack matrix of a realization and
  $G = (vb(g)_i)$ a Gale transform of it (@sec-gale). Let $cal(G) subset (bb(C)^3)^n$ be the scheme of the
  $n$-tuples $(vb(gamma)_i)$ with $det(vb(gamma)_a, vb(gamma)_b, vb(gamma)_c) = 0$ for all cofacets
  ${a, b, c}$ of size $3$. Then there are a scheme $cal(Y)$ and a point $y_0$ of it such that
  the slack scheme near $s$ is isomorphic to $cal(Y) times bb(C)^m$ near a point $(y_0, vb(u))$,
  and $cal(G)$ near $G$ is isomorphic to $cal(Y) times bb(C)^9$ near a point $(y_0, vb(u)')$. The
  isomorphisms are defined over $bb(R)$.
] <lem-sl-transfer>

#proof[
  We use the notation and Step 1 of the proof of @prop-sl-dim. Replacing $(V, W)$ by
  $(V V_R^(-1), V_R W)$ we may assume $V_R = 1$. The slack scheme near $s$ is isomorphic to
  the scheme $cal(X)_R$ of pairs $(A, B)$ near $(V, W)$ with $A_R = 1$ and $A_(F_j) B_j = 0$
  for all $j$, where $A_F$ consists of the rows of $A$ in $F$ and $B_j$ is the #box[$j$-th]
  column of $B$.

  _Eliminating $B$._ Fix $j$. The set $F_j$ has $d$ or $d + 1$ elements, and $V_(F_j)$ has
  rank $d$, because the vertices of a facet span a hyperplane; its kernel is spanned by the
  column $W_j$. Choose $k$ with $W_(k j) != 0$. The columns of $V_(F_j)$ other than the
  #box[$k$-th] are independent, so there is a set $F' subset F_j$ of $d$ rows such that the
  $d times d$ matrix $V'$ of these rows and columns is invertible. Near $(V, W)$ the
  equations $A_(F') B_j = 0$ express the entries of $B_j$ other than $B_(k j)$ as $B_(k j)$
  times regular functions of $A$. If $abs(F_j) = d$, these are all equations for $B_j$. If
  $abs(F_j) = d + 1$, there is one more row, and after the substitution its equation is
  $plus.minus B_(k j) det(A_(F_j)) \/ det(A') = 0$, where $A'$ is the submatrix of $A$ in the
  position of $V'$. Since $B_(k j)$ is a unit, this is the equation $det A_(F_j) = 0$. Hence
  $cal(X)_R$ is isomorphic to $cal(A)_R times bb(C)^m$, where $cal(A)_R$ is the scheme of
  the matrices $A$ near $V$ with $A_R = 1$ and $det A_F = 0$ for all facets $F$ with $d + 1$
  vertices, and the factor $bb(C)^m$ has the coordinates $B_(k j)$.

  _Duality._ Let $Y$ be the $3 times (d+1)$ matrix of the rows of $A$ in $R^c$, and let
  $Gamma(Y)$ be the $n times 3$ matrix with the rows $-Y^top$ in $R$ and the unit matrix in
  $R^c$. Then $Gamma(Y)^top A = 0$. For a set $C$ of three indices with complement $F$, both
  $det A_F$ and $det Gamma(Y)_C$ are, up to sign, the minor of $Y$ with the rows $R^c without C$
  and the columns $R inter C$. So $cal(A)_R$ is isomorphic to the scheme $cal(Y)$ of the
  matrices $Y$ with $det Gamma(Y)_C = 0$ for all cofacets $C$ of size $3$; let $y_0$ be the
  point of $V$. The rows of $G$ form a matrix of rank $3$ with $G^top V = 0$, and so do the rows of
  $Gamma(y_0)$; hence $G = Gamma(y_0) h_0$ with $h_0 = G_(R^c) in "GL"_3$. Every $n times 3$ matrix $Gamma$ near
  $G$ is $Gamma(Y) h$ for a unique pair $(Y, h)$ near $(y_0, h_0)$, namely $h = Gamma_(R^c)$,
  and $det Gamma_C = det Gamma(Y)_C det h$. So $cal(G)$ near $G$ is isomorphic to
  $cal(Y) times "GL"_3$ near $(y_0, h_0)$.
]

#proof(title: [Proof of @thm-sl])[
  _The polytope._ Let $c_0 = 7$, $c_1 = c_12 = 2$ and $c_i = 1$ otherwise. Then
  $sum_i c_i vb(g)_i = (-9, -5, -6) + 6 vb(g)_0 + vb(g)_1 + vb(g)_12 = vb(0)$. By @lem-sl-data (1) and (G3) of
  @sec-gale, the vectors $c_i vb(g)_i$ form a Gale transform of a polytope $P$ with $16$
  vertices, of dimension $d = 12$; its vertex coordinates can be chosen rational. By (G1)
  and @lem-sl-data (2) it is not a pyramid and has $22 + 160 = 182$ facets, none with a
  cofacet of size $2$. The map $(vb(gamma)_i) |-> (c_i vb(gamma)_i)$ is an automorphism of the scheme
  $cal(G)$ of @lem-sl-transfer, so we may work at the point $G$ instead of $(c_i vb(g)_i)$.

  _The Gale scheme._ By @lem-sl-data (3) and @lem-sl-tie, $cal(G)$ is defined near $G$ by
  the determinants of all triples in the $13$ lines, enlarged by their helpers. For a line
  $lambda$ with helper $h$ we apply @lem-sl-tie once more, to all triples in $lambda$ and
  one triple ${a, b, h}$ with $a, b in lambda$: the equations of the enlarged line are
  those of $lambda$ and $det(vb(gamma)_a, vb(gamma)_b, vb(gamma)_h) = 0$. The latter is linear in
  $vb(gamma)_h$ with non-zero coefficients and determines one coordinate of $vb(gamma)_h$. Hence,
  since the sign changes $vb(gamma)_i |-> epsilon_i vb(gamma)_i$ that relate $vb(g)_i = epsilon_i vb(p)_i$ to
  $vb(p)_i$ preserve the determinantal equations,
  $cal(G)$ is near $G$ isomorphic to $cal(K) times bb(C)^6$, and by @lem-sl-double to
  an open subset of $Spec bb(C)[sigma] \/ ((sigma - 3)^2) times bb(C)^27$.
  So the Zariski tangent space of $cal(G)$ at $G$ has dimension $28$, and the reduced scheme
  $cal(G)_"red"$ is smooth of dimension $27$ at $G$.

  _Transfer._ Let $cal(Y)$, $y_0$ be as in @lem-sl-transfer. From
  $cal(G) tilde.equiv cal(Y) times bb(C)^9$ we get that the tangent space of $cal(Y)$ at $y_0$
  has dimension $19$, and that $cal(Y)_"red" times bb(C)^9 = (cal(Y) times bb(C)^9)_"red"$ is
  smooth of dimension $27$; so $cal(Y)_"red"$ has dimension $18$ and a tangent space of
  dimension $18$ at $y_0$, that is, it is smooth there. From the other isomorphism, the
  tangent space of the slack scheme at $s$ has dimension $19 + 182 = 201$, and its reduced
  scheme, which is $V(I_P)$, is near $s$ isomorphic to $cal(Y)_"red" times bb(C)^182$: a
  smooth variety of dimension $200$, in particular a complex manifold.

  _Conclusion._ If $I_P$ were radical, the slack scheme would be the reduced scheme
  $V(I_P)$, whose tangent space at $s$ has dimension $200$.
]

#remark[
(a) By @prop-sl-dim (1), $201 = 197 + 2 + c(P)$, so the realization of @thm-sl has
two incidence stresses. $V(I_P)$ is defined over $bb(R)$ and smooth at the real point $s$,
so its real points near $s$ form a manifold of dimension $200$, and by @prop-sl-dim (3)
the local dimension of $R0(cal(P))$ at this realization is $200 - 197 + d(d+2) = 171$. The
three parameters modulo projective transformations are the positions of the helpers on
their lines; $P$ is not projectively unique.

(b) Only @lem-sl-data is computed. As a check, the tangent space of the scheme of the
$14$-minors (rank at most $13 = d + 1$) at $s$ was computed directly, from a linear system in the $706$ non-zero
entries: dimension $201$ (`code/slack_tangent.py A`). A Gröbner basis of $I_P$ was not
computed. We do not know whether $16$ vertices or dimension $12$ is minimal; this is the second
part of [GMTW20, Problem 6.1].
] <rem-sl>

== Projectively unique polytopes whose slack ideal is not toric in the sense of [GMTW20] <sec-sl-d6>

In [GMTW20, §3] a _toric ideal_ is the kernel $I_A$ of a homomorphism of polynomial rings
that maps the variables to monomials. Such an ideal is generated by _pure difference
binomials_ $y^a - y^b$. An ideal is _binomial_ if it is generated by binomials
$y^a - gamma y^b$ with $gamma != 0$. The toric ideal $T_P$ of the non-incidence graph is the
kernel of $bb(C)[y] -> bb(C)[r_1, ..., r_n, c_1, ..., c_m]$, $y_(i j) |-> r_i c_j$, and $I_P$ is _graphic_ if $I_P = T_P$
[GMTW20, Def. 3.2, Def. 4.3]; this holds iff $P$ is projectively unique and $I_P$ is toric
[GMTW20, Thm 4.4]. A projectively unique polytope whose slack ideal is not toric is the $8$-polytope of
Perles [Grü03, §5.5], which is not rational and whose slack ideal is not prime
[GMTW20, Cor. 5.1, Thm 5.3]. For every $d >= 69$ there are infinitely many projectively unique $d$-polytopes whose slack ideal is
not even pure difference binomial [GMTW20, Prop. 4.5]. So this property alone is not new in @thm-sl-d6; new is that the slack ideals there are
binomial and prime, and that the examples are small. [GMTW20, Problem 6.3] asks whether any of the inclusions
"toric $subset.eq$ pure difference binomial $subset.eq$ binomial" of classes of slack ideals
is strict.

Let $vb(a) = (0,0,1)$, $vb(b) = (0,1,-1)$, $vb(c) = (0,1,0)$, $vb(d) = (1,0,0)$, $vb(e) = (1,0,1)$,
$vb(f) = (1,1,0)$, $vb(g) = (1,1,1)$. As points of the projective plane, $vb(a), vb(c), vb(e), vb(f)$ form a
quadrangle and $vb(b), vb(d), vb(g)$ are its diagonal points; the collinear triples are
$vb(a) vb(b) vb(c)$, $vb(a) vb(d) vb(e)$, $vb(c) vb(d) vb(f)$, $vb(a) vb(f) vb(g)$, $vb(c) vb(e) vb(g)$, $vb(b) vb(e) vb(f)$. We write $vb(u)^+ = vb(u)$ and $vb(u)^- = -vb(u)$ and put
$ G_a &= (vb(a)^+, vb(a)^-, vb(b)^+, vb(c)^+, vb(c)^-, vb(d)^+, vb(e)^+, vb(e)^-, vb(f)^-, vb(g)^+), \
  G_b &= (vb(a)^+, vb(b)^+, vb(b)^-, vb(c)^-, vb(d)^+, vb(d)^-, vb(e)^-, vb(f)^+, vb(g)^+, vb(g)^-). $
Their positive circuits are the three opposite pairs and, for $G_a$:
${a^+, b^+, c^-}$, ${a^+, d^+, e^-}$, ${c^+, d^+, f^-}$, ${a^-, f^-, g^+}$, ${c^-, e^-, g^+}$, ${b^+, e^+, f^-}$;
${a^+, b^+, d^+, f^-}$, ${a^-, c^+, e^+, f^-}$, ${b^+, c^-, f^-, g^+}$, ${b^+, d^+, f^-, g^+}$, ${d^+, e^-, f^-, g^+}$;
for $G_b$:
${a^+, b^+, c^-}$, ${a^+, d^+, e^-}$, ${a^+, f^+, g^-}$, ${b^-, e^-, f^+}$, ${c^-, d^-, f^+}$, ${c^-, e^-, g^+}$;
${a^+, b^+, d^+, g^-}$, ${a^+, c^-, e^-, f^+}$, ${b^+, c^-, d^-, g^+}$, ${b^-, d^+, e^-, g^+}$, ${b^-, d^-, f^+, g^-}$.
This is a short enumeration (each line carries one circuit of size $3$); it was also
computed (`code/six_polytopes.py`, `code/six_polytopes_check.py`). The sum of the vectors of
$G_b$ is $vb(0)$, and that of $G_a$ becomes $vb(0)$ after doubling $vb(f)^-$. Every open half-space
contains at least two vectors of $G_a$, and of $G_b$: this is clear if the linear form is
non-zero on two of the three opposite pairs, and the three remaining forms and their
negatives are checked directly. By (G3), (G1) of @sec-gale these are Gale diagrams of two
$6$-polytopes $P_a$ and $P_b$ with $10$ vertices and $14$ facets, with rational coordinates;
their $f$-vectors (computed) are in @tab-sl-dim.

#theorem[
  Let $P$ be $P_a$ or $P_b$.
  + $P$ is projectively unique.
  + $I_P$ is not generated by pure difference binomials. In particular $I_P$ is not a toric
    ideal $I_A$, and not graphic.
  + $I_P$ is prime and binomial: it is the image of $T_P$ under the substitution
    $y_(i j) |-> y_(i j) \/ s_(i j)$, where $s$ is a slack matrix of $P$.
  So the second inclusion in [GMTW20, Problem 6.3] is strict.
] <thm-sl-d6>

The proofs of (1) and (2) use no computer; (3) rests on a computation. The introduction of [GMTW20] describes toric ideals as the prime binomial ideals; in that
sense $I_P$ is toric. The results of [GMTW20], in particular Thm 4.4, use the definition
$I_A$, and so does (2).

#proof[
  (1) Let $P'$ be combinatorially equivalent to $P$, with the induced labelling, and
  $G' = (vb(gamma)'_i)$ a Gale diagram of $P'$; its positive circuits are those of the diagram $G = (vb(gamma)_i)$ of $P$ (G1). The
  two vectors of a positive circuit of size $2$ are negative multiples of each other. The three vectors of one of
  size $3$ are coplanar and pairwise independent (@lem-positive). So $G'$ defines seven points $vb(a)', ..., vb(g)'$ of the
  projective plane, the six triples above are collinear, and two points on a common line
  are distinct. Suppose that three of $vb(a)', vb(c)', vb(e)', vb(f)'$ lie on a line $ell$. Any two of
  $vb(a), vb(c), vb(e), vb(f)$ lie on one of the six lines, together with one of $vb(b), vb(d), vb(g)$, and the three
  pairs give all of $vb(b), vb(d), vb(g)$. So $vb(b)', vb(d)', vb(g)' in ell$. The fourth point of the quadrangle lies on
  a line of the configuration with another point of the quadrangle and a diagonal point, so
  it lies on $ell$ as well. Then all vectors of $G'$ lie in a plane, which is impossible.
  Hence $vb(a)', vb(c)', vb(e)', vb(f)'$ are in general position, and there is $T in "GL"_3$ that maps the
  points $vb(a), vb(c), vb(e), vb(f)$ to $vb(a)', vb(c)', vb(e)', vb(f)'$. It maps $vb(b) = vb(a) vb(c) inter vb(e) vb(f)$ to $vb(b)'$, and likewise $vb(d)$
  to $vb(d)'$ and $vb(g)$ to $vb(g)'$. So $vb(gamma)'_i = t_i T vb(gamma)_i$ with $t_i != 0$ for all ten vectors. A
  positive circuit has only one dependency up to a factor (@lem-positive), and it is
  positive in $G$ and in $G'$; so the $t_i$ of its vectors have the same sign. These
  circuits connect all ten indices. After replacing $T$ by
  $-T$ all $t_i$ are positive, and (G4) of @sec-gale applies.

  (2) A pure difference binomial vanishes at the point with all coordinates $1$. So if
  $I_P$ were generated by such binomials, the matrix $S_P (vb(1))$ with entries $0$ and $1$ and
  the support of $s$ would lie in $V(I_P)$ and have rank at most $7$. By (S1) it would
  be $D_1 s' D_2$ for the slack matrix $s'$ of a realization $P'$ and positive diagonal
  matrices $D_1, D_2$. The #box[$j$-th] column of $s'$ lies in the column space of the matrix of
  the $vb(V)_i$, so it is a dependency of the Gale vectors of $P'$, supported on the cofacet
  $C_j$. Dividing the Gale vectors by the diagonal entries of $D_1$ we get a Gale diagram
  $(vb(gamma)'_i)$ of $P'$ in which the vectors of every cofacet have sum $vb(0)$. For $P_a$ the cofacets
  ${a^+, b^+, d^+, f^-}$ and ${b^+, d^+, f^-, g^+}$ give $vb(gamma)'_(a^+) = vb(gamma)'_(g^+)$, and
  ${a^+, a^-}$ gives $vb(gamma)'_(a^-) = -vb(gamma)'_(g^+)$; but $a^-$ and $g^+$ lie in a positive circuit of
  size $3$ and are independent. For $P_b$ the cofacets ${a^+, b^+, c^-}$ and
  ${a^+, b^+, d^+, g^-}$ give $vb(gamma)'_(c^-) = vb(gamma)'_(d^+) + vb(gamma)'_(g^-)$, and ${c^-, d^-, f^+}$,
  ${d^+, d^-}$ give $vb(gamma)'_(c^-) = vb(gamma)'_(d^+) - vb(gamma)'_(f^+)$; so $vb(gamma)'_(g^-) = -vb(gamma)'_(f^+)$; but $f^+$ and
  $g^-$ lie in a positive circuit of size $3$ and are independent.

  (3) The slack matrix has $44$ non-zero entries and a triangular $7 times 7$ submatrix with
  non-zero diagonal. After inverting the variables, the $8$-minors generate the same ideal
  as the $21$ minors that border this submatrix. This ideal is homogeneous for the row and
  column scalings; setting the $23$ variables of a spanning tree of the non-incidence graph
  equal to $1$ leaves an ideal in $21$ variables. Computed, exactly over $bb(Q)$: its
  saturation with respect to all variables is the maximal ideal of one rational point
  (`code/six_polytopes.py a ideal`, `b ideal`; and with a second program, `code/six_polytopes_check.py a`,
  `b`). So the part of the slack scheme in the torus is a single torus orbit with its
  reduced structure, and $I_P$ is the ideal of the closure of the orbit of $s$, the image
  under the scaling of the ideal $T_P$ of the closure of the orbit of $S_P (vb(1))$.
]

By (3) the slack scheme is smooth of dimension $n + m - 1$ at $s$, so by @prop-sl-dim (1)
both polytopes are unobstructed. Over $bb(C)$ the statement that there is only one orbit
comes from the computation in (3), and not from the proof of (1), which uses signs.

#figure(
  text(size: 8.5pt)[
    #table(
      columns: (3.6fr, 1.5fr, 1.3fr, 2.2fr, 3.4fr), align: left, inset: 3.5pt,
      [*polytope, $f$-vector*], [*$NG$*], [*corank of $J$*], [*local dimension*], [*how obtained*],
      [$P$ of @thm-sl: $f_0 = 16$, $f_11 = 182$, $f_(0,11) = 2206$ (other $f_i$ not computed)],
      [$170 = d(d+2) + 2$], [$2$ at the realization of @thm-sl], [$171$ at the realization of @thm-sl],
      [proved (@thm-sl); circuits computed (`code/gale_circuits.py A`)],
      [$P_a$: $(10, 42, 90, 101, 57, 14)$], [$48 = d(d+2)$], [$0$], [$48$, everywhere],
      [@thm-sl-d6; ideal computed (`code/six_polytopes_check.py a`); $f$-vector `code/six_polytopes.py a`],
      [$P_b$: $(10, 45, 102, 116, 63, 14)$], [$48 = d(d+2)$], [$0$], [$48$, everywhere],
      [@thm-sl-d6; ideal computed (`code/six_polytopes_check.py b`); $f$-vector `code/six_polytopes.py b`],
    )
  ],
  caption: [The polytopes of this section; for the bipyramid over the gyrobifastigium see @tab-nm.],
) <tab-sl-dim>

== Two consequences for slack varieties <sec-sl-cons>

In [GMTW20, §6] it is noted that $V_+(I_P)$ need not be Zariski dense in $V(I_P)$; the
example is the polytope of Perles, where $V(I_P)$ has a second, Galois-conjugate component and
$I_P$ is not prime [GMTW20, Thm 5.3]. The polytopes of @thm-ng and @thm-nonmfd give
rational examples of both phenomena.

#corollary[
  Let $P$ be the projectively unique $14$-polytope of @thm-ng, with $n = 18$ and $m = 344$.
  Then $V_+(I_P)$ is one orbit of the group of positive row and column scalings, of
  dimension $n + m - 1 = 361$, and $V(I_P)$ has dimension at least $362$ at every point of
  $V_+(I_P)$. So $V_+(I_P)$ is not Zariski dense in $V(I_P)$.
] <cor-sl-dense>

#proof[
  $V_+(I_P)$ is one orbit by (S2). The cofacets of $P$ connect all indices (proof of
  @thm-ng), so the non-incidence graph is connected and the orbit has dimension $361$. Its
  Zariski closure is the closure of an orbit of the complex torus, of dimension $361$. The
  lower bound is @prop-sl-dim (2) with $NG(cal(P)) - d(d+2) = 1$.
]

#corollary[
  Let $cal(P)$ be the bipyramid over the gyrobifastigium of @thm-nonmfd, with $vb(x)_0$, $F$, $B$ as there, and let $vb(x)_1 in F without B$
  and $vb(x)_2 in B without F$ be close to $vb(x)_0$. Then the slack matrices of $vb(x)_1$ and $vb(x)_2$ lie
  on different irreducible components of $V(I_P)$, both of dimension
  $(n + m - 1) + NG(cal(P)) - 24 = 33$. So $I_P$ is not prime.
] <cor-sl-prime>

#proof[
  By @thm-nonmfd (c) both realizations are unobstructed. So by @prop-sl-dim (2) the slack
  matrix $s_k$ of $vb(x)_k$ lies on only one component $Z_k$ of $V(I_P)$, and $Z_k$ is smooth at
  $s_k$ of dimension $33$. By @thm-nonmfd (b), $B$ is closed, so all realizations near $vb(x)_1$
  lie in $F$: the eight vertices of the base lie in a hyperplane. By the proof of @prop-sl-dim,
  every point of $V_+(I_P)$ near $s_1$ is a product $A A'$ of an $n times 5$ and a $5 times m$ matrix, where the rows of $A$ are positive
  multiples of the vectors $vb(V)'_i$ of a realization near $vb(x)_1$. So at these points the eight
  rows of the vertices of the base have rank $4$. These points are the real points of $Z_1$ near
  a smooth real point, hence Zariski dense in $Z_1$, and the $5$-minors of the eight rows
  vanish on $Z_1$. At $s_2$ these rows have rank $5$, because $vb(x)_2 in.not F$. So
  $s_2 in.not Z_1$.
]
