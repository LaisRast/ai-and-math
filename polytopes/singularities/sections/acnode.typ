#import "../preamble.typ": *
#import "../figures/acnode.typ": fig-configuration, fig-triangle

#set enum(numbering: "(1)")

= The natural guess is not a lower bound <sec-ng>

The dimension of the realization space can be larger than the natural guess @eq-ng: this
happens for three $4$-polytopes with at most $8$ vertices [RSZ20, Thm 5.5]. For the
opposite inequality, G. M. Ziegler's report says that the guess "could be way too high, or too
low", and, referring to Richter-Gebert, that "this already happens for $d = 4$" [Zie11, §3]; but we know
of no proof of this in the literature and of no explicit polytope, in any dimension, with
$dim R0(cal(P)) < NG(cal(P))$. This section gives one.

#theorem[
  Let $G = (vb(g)_0, ..., vb(g)_17)$ be the $18$ vectors in $bb(R)^3$ of @tab-ng. After multiplying
  $vb(g)_1$ and $vb(g)_3$ by $4\/3$ and $vb(g)_4$ by $2$, $G$ is a Gale transform of a $14$-polytope $P$
  with $18$ vertices, $344$ facets and rational vertex coordinates. The polytope $P$ is
  projectively unique, and $NG(cal(P)) = d(d+2) + 1$. Hence
  $ dim R0(cal(P)) = d(d+2) = 224 < 225 = NG(cal(P)). $
] <thm-ng>

The proof is in @sec-ng-proof. It uses @lem-ng-data (1)–(3), which are finite enumerations
and were computed.

#corollary[
  For every $D >= 14$ there is a $D$-polytope $Q$ with $dim R0(cal(Q)) = NG(cal(Q)) - 1$,
  namely the $(D - 14)$-fold pyramid over $P$.
] <cor-ng-pyr>

*Idea.* A polytope with $d + 4$ vertices is encoded by a configuration of $d + 4$ signed
points in the projective plane (its Gale diagram), and facets with $d + 1$ vertices
correspond to certain collinear triples. By @lem-naive, $NG(cal(P)) - d(d+2)$ is
the number of parameters of the points modulo projective transformations minus the number
of these triples. So we need a planar incidence problem with one parameter more than
conditions whose real solution is unique. In our configuration, the $11$ points of the base are
constructed one after the other from four of them in general position, one point $vb(U)$ is left
with two parameters and one condition, a cubic equation $f(vb(U)) = 0$, and the remaining six
points are constructed from these. Over $bb(C)$ the solutions
form a curve, as the count predicts. But the position of $vb(U)$ in the configuration is an
_acnode_ of the cubic: a real point at which $f$ and its differential vanish and the
Hessian is definite, like the origin on the curve $x^2 + y^2 = x^3$. Such a point has no real
neighbours on the curve. The equation $f(vb(U)) = 0$ counts as one condition, but at this point
it removes two real parameters. The cubic also has a one-dimensional real branch; there the
incidences hold as well, but the signs required by the facets with $d$ vertices fail
(@lem-ng-cubic (3), @fig-ng-omega).

We use Gale diagrams as in @sec-gale, with its facts (G1)–(G4). From now on $n = d + 4$, so
the Gale vectors lie in $bb(R)^3$; by the _point_ of a non-zero vector we mean its class in
the projective plane. By @lem-positive a positive circuit of size $3$ consists of three pairwise
independent vectors in a plane, that is, of three distinct collinear points, with a condition on the
signs; one of size $4$ consists of four vectors, any three of them independent, with a
positive dependency.

== The configuration <sec-ng-config>

#figure(
  text(size: 8.5pt)[
    #table(
      columns: 6, align: left, inset: 3.5pt, stroke: 0.4pt,
      [$vb(g)_0 = (0,0,1)$], [$vb(g)_1 = (0,1,-2)$], [$vb(g)_2 = (0,1,0)$], [$vb(g)_3 = (0,-1,-1)$], [$vb(g)_4 = (1,-1,-1)$], [$vb(g)_5 = (1,-1,1)$],
      [$vb(g)_6 = (-1,0,1)$], [$vb(g)_7 = (-1,0,0)$], [$vb(g)_8 = (1,1,0)$], [$vb(g)_9 = (-1,-1,-1)$], [$vb(g)_10 = (-2,-3,2)$], [$vb(g)_11 = (-8,-7,3)$],
      [$vb(g)_12 = (-1,-2,0)$], [$vb(g)_13 = (7,8,3)$], [$vb(g)_14 = (-2,2,-3)$], [$vb(g)_15 = (1,0,-3)$], [$vb(g)_16 = (4,1,1)$], [$vb(g)_17 = (0,3,1)$],
    )
    #v(0.2em)
    #align(left)[
      *Lines* (index sets): $0 thin 1 thin 2 thin 3 thin 17$ | $0 thin 4 thin 5 thin 14$ | $0 thin 6 thin 7 thin 15$ |
      $0 thin 8 thin 9$ | $1 thin 5 thin 6$ | $1 thin 8 thin 10$ | $2 thin 4 thin 6 thin 10$ | $2 thin 5 thin 9$ |
      $2 thin 7 thin 8 thin 12$ | $3 thin 4 thin 7 thin 9 thin 16$ | $3 thin 6 thin 8$ | $4 thin 11 thin 12 thin 17$ |
      $8 thin 11 thin 13 thin 15$ | $9 thin 10 thin 13$ | $10 thin 11 thin 14 thin 16$ | $12 thin 13 thin 14$.

      *Positive circuits of size 3*, grouped by line:
      ${0,1,3}$, ${0,2,3}$, ${0,3,17}$ | ${0,4,14}$, ${0,5,14}$ | ${0,6,15}$, ${0,7,15}$ | ${0,8,9}$ | ${1,5,6}$ |
      ${1,8,10}$ | ${2,4,6}$, ${2,4,10}$ | ${2,5,9}$ | ${2,8,12}$, ${7,8,12}$ | ${3,7,16}$, ${4,7,16}$, ${7,9,16}$ |
      ${3,6,8}$ | ${4,11,17}$, ${4,12,17}$ | ${8,11,15}$, ${11,13,15}$ | ${9,10,13}$ | ${10,14,16}$, ${11,14,16}$ |
      ${12,13,14}$.
    ]
  ],
  caption: [The vectors $vb(g)_0, ..., vb(g)_17$ (indexed from $0$, as in the data file
    `code/data/acnode-d14.json`), the $16$ lines of the configuration, and
    the $27$ positive circuits of size $3$.],
) <tab-ng>

The points of $vb(g)_0, ..., vb(g)_10$ form the _base_; among them $vb(g)_0, vb(g)_2, vb(g)_4, vb(g)_7$ are the
_frame_. We write $vb(U) = vb(g)_11$, and call $vb(g)_12, vb(g)_13, vb(g)_14$ the _gadget points_ and
$vb(g)_15, vb(g)_16, vb(g)_17$ the _helpers_. The following properties of the $18$ points can be read off
from @tab-ng (@fig-ng-config).

- *Base.* Each base point outside the frame is the intersection of two lines through
  earlier points, in the order
  $ 3 = 0 thin 2 inter 4 thin 7, quad 6 = 0 thin 7 inter 2 thin 4, quad 8 = 2 thin 7 inter 3 thin 6, \
    9 = 0 thin 8 inter 4 thin 7, quad 5 = 0 thin 4 inter 2 thin 9, quad 1 = 0 thin 2 inter 5 thin 6, quad
    10 = 1 thin 8 inter 2 thin 4, $
  where $i thin j$ denotes the line through the points $i$ and $j$.
- *Gadget.* Let $vb(z)_1 = vb(g)_4$, $vb(z)_2 = vb(g)_8$, $vb(z)_3 = vb(g)_10$, and let $a_1, a_2, a_3$ be the lines
  $2 thin 7 thin 8 thin 12$, $9 thin 10 thin 13$, $0 thin 4 thin 5 thin 14$, with equations $vb(n)_i dot vb(p) = 0$,
  $vb(n)_1 = (0,0,1)$, $vb(n)_2 = (5,-4,-1)$, $vb(n)_3 = (1,1,0)$. The gadget point $vb(g)_(11+i)$ is the
  intersection of $a_i$ with the line through $vb(z)_i$ and $vb(U)$, and the three gadget points
  are collinear.
- *Helpers.* The points $15$, $16$, $17$ are the intersections
  $0 thin 6 inter 8 thin 11$, $3 thin 4 inter 10 thin 11$ and $0 thin 2 inter 4 thin 11$.

The count of the planar problem is as follows. The frame uses up the projective group. The
seven other base points, the gadget points and the helpers have two parameters and two
conditions each. The point $vb(U)$ has two parameters, and the collinearity of the gadget
points is one condition: $1$ in total, in agreement with $2 dot 18 - 8 - 27 = 1$.

The helpers are needed for the signs: by @tab-ng every positive circuit on the lines
$0 thin 6 thin 7 thin 15$, $3 thin 4 thin 7 thin 9 thin 16$, $4 thin 11 thin 12 thin 17$, $8 thin 11 thin 13 thin 15$ and
$10 thin 11 thin 14 thin 16$ contains the helper, so without it these collinearities would not be
forced by any facet.

#figure(
  fig-configuration,
  caption: [The configuration of @tab-ng in an affine chart (the line $5x - y - 2z = 0$ is at
    infinity); the number $i$ marks the point of $vb(g)_i$, helpers are drawn hollow. The three
    lines through $vb(U)$ are black, the line of the gadget points $12, 13, 14$ is dashed. In
    colour: the real zeros of the cubic $f$, which are the positions of $vb(U)$ for which the
    gadget points are collinear. They form a curve through $4$, $8$ and $10$ (three arcs in
    this chart) and the isolated point $vb(U)$. The gray triangle is $Delta$ of
    @lem-ng-cubic; it contains $vb(U)$ and no point of the curve.],
) <fig-ng-config>

#pagebreak(weak: true)
#lemma(name: "the data")[
  The $18$ vectors have the following properties.
  + No two of the $18$ vectors are parallel. Each of the $16$ index sets called lines in
    @tab-ng is the set of all $vb(g)_i$ in a plane through $vb(0)$; two lines share at most one index;
    every index lies on at least two lines.
  + $G$ has no positive circuit of size $2$, exactly the $27$ positive circuits of size $3$
    of @tab-ng, and $317$ of size $4$. Each circuit of size $3$ lies in a line; a line with $m$
    indices contains $m - 2$ of them, they cover the line, and any two of them share two
    indices.
  + Every open half-space of $bb(R)^3$ contains at least six of the vectors.
  + The sets ${0,2,4,7}$, ${4,8,9,11}$, ${2,4,8,11}$, ${2,3,8,11}$ are positive circuits:
    $ vb(g)_0 + vb(g)_2 + vb(g)_4 + vb(g)_7 = vb(0), quad vb(g)_4 + 20 vb(g)_8 + 5 vb(g)_9 + 2 vb(g)_11 = vb(0), \
      5 vb(g)_2 + 3 vb(g)_4 + 5 vb(g)_8 + vb(g)_11 = vb(0), quad 2 vb(g)_2 + 3 vb(g)_3 + 8 vb(g)_8 + vb(g)_11 = vb(0). $
] <lem-ng-data>

#proof[
  (4) is verified directly; in each case the four vectors span $bb(R)^3$ and the dependency has
  no zero coefficient, so any three of them are independent. That the $27$ triples are
  positive circuits is also verified directly (for example $vb(g)_0 + vb(g)_8 + vb(g)_9 = vb(0)$ and
  $5 vb(g)_12 + vb(g)_13 + vb(g)_14 = vb(0)$), and so is the last sentence of (2). The remaining statements are
  finite enumerations over all pairs, triples and quadruples of indices and over the planes
  spanned by two vectors. They were computed in exact integer arithmetic with
  `code/acnode_verify.py` and with a second program, `code/gale_circuits.py B`
  ($0$, $27$ and $317$ positive circuits of sizes $2$, $3$, $4$; one coplanar triple outside
  the lines, ${1, 4, 15}$, which is not a positive circuit).
]

== The cubic <sec-ng-cubic>

For $vb(u) in bb(R)^3$ let $vb(X)_i (vb(u)) = (vb(u) times vb(z)_i) times vb(n)_i$. If $vb(u)$ is not parallel to $vb(z)_i$,
this vector spans the intersection of the plane of $a_i$ with the plane spanned by $vb(u)$ and
$vb(z)_i$. So $det(vb(X)_1 (vb(u)), vb(X)_2 (vb(u)), vb(X)_3 (vb(u))) = 0$ is the condition on the position $vb(u)$ of $vb(U)$
that the gadget points are collinear. Expanding, with $vb(u) = (x, y, z)$,
$ vb(X)_1 = (x + z, thin y - z, thin 0), quad vb(X)_2 = (4x - 4y - z, thin 5x - 5y - z, thin -z), \
  vb(X)_3 = (3x - 2y, thin -3x + 2y, thin 2x + 2y + 5z), $
and $det(vb(X)_1, vb(X)_2, vb(X)_3) = 2 f$ with
$ f = 5x^3 - 4x^2 y - 5x y^2 + 4y^3 + 19x^2 z - 23x y z + 3y^2 z + 18x z^2 - 22y z^2 - 5z^3. $ <eq-ng-f>

#lemma(name: "the acnode and the triangle")[
  + For all $t, a, b in bb(R)$ and $vb(delta) = (a, b, 0)$,
    $ f(t vb(U) + vb(delta)) = t thin q(vb(delta)) + f(vb(delta)), quad q(vb(delta)) = -(35 a^2 - 65 a b + 35 b^2). $
    The form $q$ is negative definite. In particular $f(vb(U)) = 0$, and $vb(U)$ is a singular point of
    the cubic.
  + The real zeros of $f$ in the projective plane are the point $vb(U)$ and the points of
    $vb(w)(vb(delta)) = f(vb(delta)) vb(U) - q(vb(delta)) vb(delta)$, $vb(delta) = (a, b, 0) != vb(0)$. The map $vb(w)$ is a continuous
    injective map of the projective line into the plane; let $B$ be its image. Then
    $vb(U) in.not B$, and the points of $vb(z)_1, vb(z)_2, vb(z)_3$ lie on $B$.
  + Let $Delta = {x - y > 0, thick x + z > 0, thick -x + y - z > 0}$, an open cone in $bb(R)^3$. Then
    $-vb(U) in Delta$, and the zeros of $f$ in $Delta$ are exactly the positive multiples of $-vb(U)$.
] <lem-ng-cubic>

The lemma says that the cubic has an isolated real point at $vb(U)$ and one real branch $B$,
and that $B$ avoids the open triangle $Delta$ around $vb(U)$ (@fig-ng-omega).

#proof[
  (1) Since $f$ is homogeneous of degree $3$, Taylor's formula gives
  $f(t vb(U) + vb(delta)) = t^3 f(vb(U)) + t^2 nabla f(vb(U)) dot vb(delta) + t thin q(vb(delta)) + f(vb(delta))$ with
  $q(vb(delta)) = 1/2 vb(delta)^top H vb(delta)$, $H$ the Hessian of $f$ at $vb(U)$. From @eq-ng-f one
  computes $f(vb(U)) = 0$, $nabla f(vb(U)) = vb(0)$ and
  $ H = mat(-70, 65, -35; 65, -70, 10; -35, 10, -70), $
  which gives $q$. It is negative definite because $65^2 < 4 dot 35^2$.

  (2) Every point other than $vb(U)$ is the point of $t vb(U) + vb(delta)$ for some $t$ and some
  $vb(delta) = (a, b, 0) != vb(0)$, because the third coordinate of $vb(U)$ is not $0$; here $vb(delta)$ is
  unique up to a factor, and it spans the intersection of the line through the point and
  $vb(U)$ with the line $z = 0$. By (1) and $q(vb(delta)) != 0$, $f(t vb(U) + vb(delta)) = 0$ iff
  $t = -f(vb(delta)) \/ q(vb(delta))$. So each line through $vb(U)$ contains exactly one real zero other
  than $vb(U)$, namely $vb(w)(vb(delta))$. This shows that the zeros are as stated, that $vb(w)$ is injective
  on the projective line and that $vb(U) in.not B$; $vb(w)(vb(delta)) != vb(0)$ since $q(vb(delta)) != 0$.
  Finally $vb(X)_i (vb(z)_i) = vb(0)$, so $f(vb(z)_i) = 0$.

  (3) We have $-vb(U) = (8, 7, -3)$, and $x - y = 1$, $x + z = 5$, $-x + y - z = 2$ there. On the
  closure of $Delta$ the three inequalities give $x >= -z >= 0$, and $x = 0$ only at $vb(0)$. So
  the closure is the cone over the triangle with corners
  $vb(c)_1 = (1, 0, -1)$, $vb(c)_2 = (1, 1, -1)$, $vb(c)_3 = (1, 1, 0) = vb(z)_2$ in the plane $x = 1$. On its
  three edges
  $ f(1, s, -1) &= (s + 1)(2s - 3)^2 quad && (vb(c)_1 vb(c)_2, thick 0 <= s <= 1), \
    f(1, s, s - 1) &= -(s - 1)(20 s^2 - 26 s + 9) quad && (vb(c)_1 vb(c)_3, thick 0 <= s <= 1), \
    f(1, 1, z) &= -z (5 z^2 + 4 z + 1) quad && (vb(c)_2 vb(c)_3, thick -1 <= z <= 0). $
  The two quadratic factors have negative discriminants $26^2 - 720$ and $16 - 20$. So the
  only zero of $f$ on the boundary of the triangle is the corner $vb(c)_3 = vb(z)_2$. By (2),
  $B$ without the point $vb(z)_2$ is the continuous image of a projective line without a point,
  hence connected, and it does not meet the boundary of the triangle. So it lies inside the
  open triangle or outside the closed one. It contains the point of
  $vb(z)_3 = vb(g)_10 = -2 dot (1, 3\/2, -1)$, which violates $x - y >= 0$. Hence $B$ does not meet
  the open triangle, and by (2) the only zero of $f$ there is the point of $vb(U)$. A vector in
  $Delta$ with this point is a positive multiple of $-vb(U)$, because $Delta inter (-Delta)$ is
  empty.
]

#figure(
  fig-triangle,
  caption: [The plane $x = 1$ with coordinates $(y, z)$. The triangle $Delta$ is cut out by
    three lines of the configuration ($0 thin 8 thin 9$, $2 thin 4 thin 6 thin 10$ and $3 thin 6 thin 8$); three
    facets of $P$ force $vb(U)$ to lie in it. The real branch $B$ of the cubic (in colour) passes
    through the corner $vb(c)_3 = vb(z)_2$, touches the line $x + z = 0$ at $vb(z)_3$ outside the triangle,
    and does not enter the triangle. So $vb(U)$ is the only possible position.],
) <fig-ng-omega>

== Proof of @thm-ng <sec-ng-proof>

_The polytope._ Let $sigma_1 = sigma_3 = 4\/3$, $sigma_4 = 2$ and $sigma_i = 1$ otherwise. Then
$sum_i sigma_i vb(g)_i = (-1, 1, 2) + 1/3 (vb(g)_1 + vb(g)_3) + vb(g)_4 = vb(0)$. Positive factors change neither
the positive circuits nor the half-space condition, so by @lem-ng-data (3) and (G3) the
vectors $sigma_i vb(g)_i$ form a Gale transform of a polytope $P$ with $18$ vertices, of dimension
$d = 14$, which is not a pyramid by (G1); $G$ is a Gale diagram of $P$. Its vertex
coordinates can be chosen rational, since the $sigma_i vb(g)_i$ are rational. By (G1) and
@lem-ng-data (2) it has $27 + 317 = 344$ facets, and by @lem-naive
$NG(cal(P)) - d(d+2) = 2 dot 18 - 8 - 27 = 1$.

_Projective uniqueness._ Let $P'$ be a polytope combinatorially equivalent to $P$, with the
induced labelling, and $G' = (vb(g)'_i)$ a Gale transform of $P'$. By (G1) the positive circuits
of $G'$ are those of $G$. We show $vb(g)'_i = rho_i T vb(g)_i$ with $T in "GL"_3$ and $rho_i > 0$;
then (G4) finishes the proof (@sec-gale). No assumption that $P'$ is close to $P$ is made.

+ _Each line of the configuration spans a plane in $G'$._ The vectors of a positive circuit
  of size $3$ are coplanar and pairwise independent (@lem-positive). Two circuits on the same line share two
  indices (@lem-ng-data (2)), hence span the same plane, and the circuits cover the line.

+ _No two vectors of $G'$ are parallel._ Let $a != b$. The vectors $vb(g)'_a$ and $vb(g)'_b$ are not
  negative multiples of each other, since there is no positive circuit of size $2$. Suppose $vb(g)'_b$ is a positive multiple of $vb(g)'_a$. Choose a
  line $lambda$ through $a$ that does not contain $b$ and a positive circuit ${a, c, e}$ in
  $lambda$ (@lem-ng-data (1), (2)). Replacing $vb(g)'_a$ by $vb(g)'_b$ in its dependency shows that
  ${b, c, e}$ is a positive circuit of $G'$, hence of $G$. It lies in a line, which contains
  $c$ and $e$ and is therefore $lambda$. This contradicts $b in.not lambda$.

+ _Different lines span different planes in $G'$._ Suppose the lines $lambda != lambda'$, with
  $m$ and $m'$ indices, span the same plane. It contains at least $m + m' - 1$ vectors of
  $G'$, none of them a negative multiple of another, so by @lem-circuits at least $m + m' - 3$ positive circuits of size
  $3$ with indices in $lambda union lambda'$. Each of them lies in a line of the
  configuration; a third line meets $lambda union lambda'$ in at most two indices, so this
  line is $lambda$ or $lambda'$. But these contain only $(m - 2) + (m' - 2)$ circuits.

+ _The base._ By @lem-ng-data (4), and @lem-positive, any three of $vb(g)'_0, vb(g)'_2, vb(g)'_4, vb(g)'_7$ are independent, and
  the same holds in $G$. So there is $T in "GL"_3$ with $vb(g)'_i = rho_i T vb(g)_i$, $rho_i != 0$, for
  the frame. Each further base point is, in the order of @sec-ng-config, on two lines through
  two earlier points each. In $G'$ these are two different planes (step 3), each spanned by
  two non-parallel vectors (step 2) that are already of the form $rho_i T vb(g)_i$. So
  $vb(g)'_i = rho_i T vb(g)_i$ with $rho_i != 0$ for all $i <= 10$.

+ _Signs on the base._ A positive circuit $C$ has, up to a factor, only one dependency (@lem-positive). If
  $C$ lies in the base, comparing $sum c'_i vb(g)'_i = vb(0)$ with $sum c_i vb(g)_i = vb(0)$
  ($c_i, c'_i > 0$) gives $c'_i rho_i = kappa c_i$, so the $rho_i$, $i in C$, have the same sign.
  The circuits ${0,1,3}$, ${0,2,3}$, ${0,8,9}$, ${1,8,10}$, ${2,4,6}$, ${2,5,9}$ and ${0,2,4,7}$
  connect all indices $0, ..., 10$. So all $rho_i$ have one sign, and after replacing $T$ by
  $-T$ we have $rho_i > 0$ for $i <= 10$. This fixes the sign of $T$.

+ _The point $vb(U)$._ Let $vb(u) = T^(-1) vb(g)'_11$. For $i = 1, 2, 3$ the plane of the line $a_i$ in
  $G'$ is the image under $T$ of the plane $vb(n)_i dot vb(p) = 0$ (it is spanned by two base
  vectors). The vector $vb(g)'_(11+i)$ lies in it and in the plane spanned by $vb(g)'_11$ and
  $T vb(z)_i$; these planes are different (step 3) and $vb(u)$ is not parallel to $vb(z)_i$ (step 2).
  So $T^(-1) vb(g)'_(11+i)$ is a multiple of $vb(X)_i (vb(u)) != vb(0)$. Since ${12, 13, 14}$ is a positive
  circuit, $det(vb(X)_1 (vb(u)), vb(X)_2 (vb(u)), vb(X)_3 (vb(u))) = 0$, that is, $f(vb(u)) = 0$.

  The positive circuit ${4, 8, 9, 11}$ gives $c_4 vb(g)'_4 + c_8 vb(g)'_8 + c_9 vb(g)'_9 + c_11 vb(g)'_11 = vb(0)$
  with positive coefficients. Since $rho_4, rho_8, rho_9 > 0$, the vector $-vb(u)$ is a positive
  combination of $vb(g)_4, vb(g)_8, vb(g)_9$. The linear form $x - y$ vanishes on $vb(g)_8$ and $vb(g)_9$ and is
  positive on $vb(g)_4$, so $x - y > 0$ at $-vb(u)$. In the same way ${2, 4, 8, 11}$ gives
  $x + z > 0$ (this form vanishes on $vb(g)_2, vb(g)_4$ and is positive on $vb(g)_8$), and
  ${2, 3, 8, 11}$ gives $-x + y - z > 0$ (it vanishes on $vb(g)_3, vb(g)_8$ and is positive on
  $vb(g)_2$). So $-vb(u) in Delta$ and $f(-vb(u)) = 0$, and by @lem-ng-cubic (3) $vb(u)$ is a positive
  multiple of $vb(U) = vb(g)_11$.

+ _The other points._ Now $vb(g)'_(11+i)$ is a multiple of $T vb(X)_i (vb(U))$, and $vb(X)_i (vb(U))$ is a
  multiple of $vb(g)_(11+i)$. Each helper lies on two lines through two points each that are
  already determined (@sec-ng-config). So $vb(g)'_i = rho_i T vb(g)_i$ with $rho_i != 0$ for all $i$,
  and $rho_i > 0$ for $i <= 11$. As in step 5, the positive circuits ${2,8,12}$, ${9,10,13}$,
  ${0,4,14}$, ${8,11,15}$, ${3,7,16}$, ${4,11,17}$ give $rho_i > 0$ for $i >= 12$.

_The dimension._ $P$ is not a join. Otherwise the cone over $P$ is the product of the cones
over two faces with vertex sets $I_1$, $I_2$ (@sec-faces); each facet of a product of cones
is the product of a facet of one factor with the other factor, so each cofacet lies in $I_1$
or in $I_2$. But the $13$ cofacets listed in steps 5 and 7 connect all $18$ indices. Since
$P$ is projectively unique and not a join, $dim R0(cal(P)) = d(d+2) = 224$
by @eq-pu-dim. #h(1fr) $square$

#proof(title: [Proof of @cor-ng-pyr])[
  Let $Q$ be a $D$-polytope and $pyr(Q)$ a pyramid over it. Its facets are the base and
  the pyramids over the facets of $Q$, so by @eq-ng
  $NG(pyr(cal(Q))) = (D+1)(f_0 + f_(D-1) + 2) - (f_0 + f_(0,D-1) + f_(D-1)) = NG(cal(Q)) + 2D + 2$.
  A realization of $pyr(Q)$ consists of a hyperplane ($D + 1$ parameters), a realization of
  $Q$ in it, and an apex outside the hyperplane ($D + 1$ parameters), so the dimension of
  the realization space also grows by $2D + 2$. Indeed, every realization of the pyramid type
  is a pyramid, and the hyperplane of the base is spanned by base vertices, so it depends
  smoothly on the realization; near every realization the realization space of $pyr(cal(Q))$
  is locally the product of the space of hyperplanes, the realization space of $cal(Q)$, and an
  open set of apex positions.
]

== What the example shows <sec-ng-remarks>

The polytope $P$ of @thm-ng has $f_0 = 18$, $f_13 = 344$ and $f_(0,13) = 4843$ (the other
$f_i$ were not computed), so $NG(cal(P)) = 225 = d(d+2) + 1$, while the local dimension of
$R0(cal(P))$ is $224 = d(d+2)$ at every realization (@sec-rs). The enumeration of the positive
circuits is computed (`code/gale_circuits.py B`).

*The count.* The incidence count is wrong by one because one equation, $f(vb(U)) = 0$, has a
vanishing differential at the solution and a definite second-order part. In the planar
problem, with $2 dot 18 - 8 = 28$ parameters modulo projective transformations, the $27$
linearized collinearity conditions have rank $26$
(computed with `code/slack_tangent.py B`; heuristically, all conditions but the
collinearity of the gadget points fix the points one at a time, and the last one is
$f(vb(u)) = 0$): the configuration has two infinitesimal flexes, the two directions in which
$vb(U)$ can move, although it is rigid. For the polytope, the tangent space of the slack scheme
was computed with the same program; by @prop-sl-dim (1) this gives
$dim ker J = d(d+2) + 2$ at the realization of @thm-ng, hence at every realization, so
$corank J = 1$: one incidence stress, and two infinitesimal moduli (@sec-jac).
That $corank J >= 1$ at every realization follows without computation from
@prop-smooth-pre, which also shows that _every realization of $P$ is a singular point of the
complex incidence variety_, although $R0(cal(P))$ itself is a smooth manifold, a single
orbit of the projective group (@sec-rs). Modulo projective transformations, the realization of $P$
is an isolated real point of a complex curve, namely the acnode of the cubic.

*Pyramids.* For the $k$-fold pyramid $Q$ over $P$, of dimension $D = 14 + k$, the proof of
@cor-ng-pyr gives $NG(cal(Q)) = D(D+2) + 1 - k$ and $dim R0(cal(Q)) = D(D+2) - k$. So
$NG > D(D+2)$ holds for $P$ itself only. Apart from $P$ and the candidate in the remark below, we
know no projectively unique polytope with $NG(cal(P)) > d(d+2)$. We did not determine the natural
guess for the projectively unique $4$-polytopes of [ZieA26].

#remark(name: "how the example was found, and a second mechanism")[
  The base and the gadget were found by a computer search among rigid planar configurations
  for one in which the cubic of the gadget has an acnode at a point that completes the
  configuration; the signs and the helpers were found by a second search
  (`code/acnode_search_scan.py`, `code/acnode_search_build.py`). The searches are not part of
  the proof, and they were not exhaustive: we do not know whether $14$ is the smallest
  dimension that this method reaches. The configuration without helpers has $15$ points, so
  with this base the dimension is at least $11$.

  A second mechanism uses tangents to a conic instead of the acnode of a cubic. It gives a
  $22$-polytope with $26$ vertices and $NG = d(d+2) + 1$ that is a candidate for a second example. Its
  Gale diagram is in `code/data/tangency-d22.json`, and `code/tangency_verify.py` checks the
  hypotheses of an argument like the one in @sec-ng-proof. We do not give this argument here, so
  we do not claim that this polytope is projectively unique.
]


#remark(name: "small dimensions")[
  The method of this section does not reach dimension $4$: a $4$-polytope with $d + 4 = 8$
  vertices has $dim R0 >= NG$ by [RSZ20, Thm 5.5]. As said at the beginning of the section,
  universality is reported to give $dim R0 < NG$ already for
  $d = 4$ [Zie11, §3], but no explicit $4$-polytope with this property is known to us.
]

#question[
  What is the smallest dimension $d$ of a polytope with $dim R0(cal(P)) < NG(cal(P))$? Find an
  explicit example with $d = 4$ (cf. [Zie11, §3]).
] <q-ng-small>
