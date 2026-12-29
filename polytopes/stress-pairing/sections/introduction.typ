#import "../preamble.typ": *

= Introduction <sec-intro>

Let $P$ be a convex $4$-polytope. Triangulate every $2$-face of $P$ without new vertices, and
call the edges of $P$ and the diagonals of these triangulations the _bars_. The bars form a bar
framework on the vertices of $P$, _Kalai's framework_ [Kal87]. A _self-stress_ of it assigns to
every bar a tension such that the forces at every vertex are in equilibrium. By a theorem of Whiteley [Whi84], which we quote from [Kal87, p. 132] and prove for $d = 4$ in
@cor-whiteley, this framework is infinitesimally rigid,
and so its self-stresses form a space of dimension
$ g_2 (P) = f_1 + f_(0 2) - 3 f_2 - 4 f_0 + 10 , $ <eq-intro-g2>
where $f_i$ is the number of $i$-faces and $f_(0 2)$ the number of pairs of a vertex and a
$2$-face that contains it. This is the second coefficient of the toric $g$-polynomial of $P$;
Kalai writes $gamma(P)$ for it [Kal87, (12.1)], and he used the framework to prove
$g_2 (P) >= 0$ for all polytopes [Kal87], see [Zie02, §4]. The space of self-stresses does not depend
on the triangulation, up to a canonical isomorphism (@lem-tri); we write $S(P)$ for it and call
its elements the _affine $2$-stresses_ of $P$.

Let $P^*$ be the polar polytope. Then $g_2 (P) = g_2 (P^*)$. This is an identity between flag
numbers: Euler's relation in the vertex figures gives $f_(0 2) = f_(0 3) + 2 f_1 - 2 f_0$, and
with Euler's relation for $P$ the number @eq-intro-g2 becomes
$ g_2 (P) = f_(0 3) - 3 (f_0 + f_3) + 10 , $ <eq-intro-sym>
which is symmetric in $f_0$ and $f_3$. It holds for all $4$-polytopes, rational or not. Kalai
calls it a "fairly simple identity" [Kal87, p. 145]; its generalization
$g_(d\/2) (P) = g_(d\/2) (P^*)$ is proved for all polytopes of even dimension $d$ in
[BK91, Thm 7, Cor. 10] and for Eulerian posets of odd rank in [Sta92, Cor. 8.8], see also
[BB17, Thm 17.5.10], and the form @eq-intro-sym is in [Zie02, §4]. So the two spaces $S(P)$ and
$S(P^*)$ have the same dimension, for an elementary reason that does not relate the stresses of
$P$ to those of $P^*$. At the end of Section 12 of [Kal87] Kalai writes:

#block(inset: (x: 1.4em))[
  "It would be interesting to find a natural isomorphism between the spaces of stresses of the
  polytopal frameworks based on a $4$-polytope $P$ and its dual $P^*$." #h(1fr) [Kal87, p. 145]
]

In this text we construct such an identification. It is a perfect pairing and not an isomorphism:
for a reason of homogeneity there is no natural linear map $S(P) -> S(P^*)$ other than zero
(@rem-natural). The setting is projective. Let $W$ be a real vector space of dimension $5$ and
$C subset W$ a cone over $P$, with vectors $vb(V)_i$ on its extreme rays; the dual cone
$C^or subset W^*$ is a cone over $P^*$, with the facet forms $H_j$ of $C$ on its extreme rays. An
affine $2$-stress of $P$ is represented by a symmetric matrix $L$ with
$sum_k L_(i k) vb(V)_k = 0$ for all $i$, and one of $P^*$ by a symmetric matrix $M$ with
$sum_(j') M_(j j') H_(j') = 0$ for all $j$ (@def-stress). The pairing is defined as follows
(@def-lk).

- The stress $L$ defines a $1$-cycle $z_L$ on the boundary complex of $P$ with coefficients in
  $Lambda^2 W$: a bar $i k$ carries the coefficient $L_(i k) vb(V)_i and vb(V)_k$.
- In the same way $M$ defines a $1$-cycle on the boundary complex of $P^*$ with coefficients in
  $Lambda^2 W^*$: a bar $j j'$ of $P^*$ carries $M_(j j') H_j and H_(j')$. An edge of $P^*$ is
  dual to a $2$-face of $P$, so this cycle is also a $2$-cocycle $c_M$ of the boundary complex
  of $P$.
- The boundary of $P$ is a $3$-sphere, so $z_L = partial Y$ for a $2$-chain $Y$, and
  $lk(L, M) = ip(Y, c_M)$, where the coefficients are contracted by the pairing
  $Lambda^2 W times Lambda^2 W^* -> bb(R)$. This is the linking number of the two cycles.

The incidence numbers $[F : G]$ of the facets, which enter $c_M$, depend on an orientation $o$
of $W$, and the result changes sign with $o$. So the pairing has values in the _orientation line_ $orl(W)$, the
one-dimensional space of the functions $phi$ on the two orientations of $W$ with
$phi(-o) = -phi(o)$.

#theorem[
  Let $P$ be a convex $4$-polytope, $C subset W$ a cone over $P$, and $C^or subset W^*$ the dual
  cone, which is a cone over the polar polytope $P^*$. The linking number of @def-lk is a
  bilinear map
  $ lk_P : S(P) times S(P^*) -> orl(W) $
  with the following properties.
  + It is well defined: it does not depend on the bounding chain, on the paths that represent
    the bars, on the orientations chosen for the edges and the $2$-faces, or on the
    representatives of the two classes.
  + It is symmetric: $lk_P (L, M) = lk_(P^*) (M, L)$, where $lk_(P^*)$ is the same construction
    for the cone $C^or$, and $orl(W^*) = orl(W)$.
  + It is perfect: if $lk_P (L, M) = 0$ for all $M$ then $L = 0$, and if $lk_P (L, M) = 0$ for
    all $L$ then $M = 0$.
] <thm-main>

The three statements are @thm-well, @thm-sym and @thm-perfect. No rationality of $P$ is assumed
anywhere.

#corollary[
  For every convex $4$-polytope $P$ the map $M |-> lk_P (dot, M)$ is an isomorphism
  $ S(P^*) -> S(P)^* times.o orl(W) . $
  It is defined by the cone alone, and it is compatible with linear isomorphisms of cones and
  with positive rescalings of the $vb(V)_i$ and the $H_j$ (@prop-inv). In particular
  $dim S(P) = dim S(P^*)$.
] <cor-main>

The equality of the dimensions is not a new result: with Whiteley's theorem it is the identity
$g_2 (P) = g_2 (P^*)$, which is elementary by @eq-intro-sym. What @thm-main adds is the
identification of the two spaces. Its proof uses neither the identity $g_2 (P) = g_2 (P^*)$ nor
Whiteley's theorem in dimension $4$. In the other direction, for $d = 4$ Whiteley's theorem
follows from two propositions of the proof of perfectness (@cor-whiteley), and nothing before
that corollary depends on it.
The proof of @thm-main uses two classical theorems on convex $3$-polytopes: the
edge graph of a convex $3$-polytope has no non-zero self-stress (Cauchy, Dehn; @thm-cauchy), and
the framework with a bar for every two vertices in a common $2$-face is infinitesimally rigid
(Alexandrov; @thm-alex). They are applied to the vertex figures and the facets of $P$ and of
$P^*$ and to their polars. Both follow from Cauchy's sign counting lemma; the lemma is proved, and the two theorems are derived
from it, in @sec-inputs. So the proof of @thm-main is complete up to a short list of standard facts,
which are named where they are used and collected in @sec-inputs.

*Why dimension $4$.* For a $d$-polytope the stresses of $P$ and of $P^*$ define, in the same way,
two $1$-cycles in a sphere of dimension $d - 1$. Two disjoint $1$-cycles have a linking number
only if $1 + 1 = (d - 1) - 1$, that is, for $d = 4$. For $d = 2$ the corresponding objects are
the linear dependencies between the vertices of a polygon and between the linear forms of its
edges, which are
$0$-cycles in a circle, and the linking number of two $0$-cycles in a circle gives a perfect
pairing by a short argument (@sec-polygon). The proof of perfectness in dimension $4$ has the
same three steps as this argument.

*Operations.* The pairing is compatible with two operations on $4$-polytopes: for a connected sum
along a tetrahedron (in the sense of @prop-ops (1)) it is the direct sum of the pairings of the
summands, and it does not change when a simple vertex or, dually, a tetrahedral facet is removed
(@prop-ops).

*Related work.* The existence of a canonical perfect pairing of this form has been stated in the
literature. For a fan,
Braden [Bra06, Thm 4.1] constructs a resolution of the sheaf that is $bb(R)$ on the zero cone and
zero elsewhere by pure sheaves, unique up to unique isomorphism, and for a cone $tau$ and
$k >= 0$ a multiplicity space $M_k (tau)$, with which the shifted intersection cohomology sheaf
based at $tau$ occurs in it. If $tau$ is the cone over a polytope $P$, then
$dim M_k (tau) = g_k (P^*)$ [Bra06, Prop. 4.2], by Stanley's convolution identity
[Sta92, Prop. 8.1]. Write $cal(L)(tau)$ for the module of sections on $tau$ of the intersection
cohomology sheaf of the zero cone on the fan of the faces of $tau$, a graded module over the ring
of polynomial functions on the ambient space, and $overline(cal(L)(tau))$ for its reduction
modulo the maximal homogeneous ideal of this ring. Theorem 4.3 of [Bra06] states a canonical
isomorphism of $M_k (tau)$ with $orl(tau) times.o (overline(cal(L)(tau^or))_k)^*$, where
$orl(tau)$ is the space of orientations of $tau$; if $dim tau = 2 k + 1$, the exact sequence (22) there identifies $M_k (tau)$ with
$overline(cal(L)(tau))_k$, and one obtains a canonical perfect pairing
$overline(cal(L)(tau))_k times.o overline(cal(L)(tau^or))_k -> orl(tau)$. For the cone over a
$4$-polytope $P$ and $k = 2$, the space $overline(cal(L)(tau))_2$ is the cokernel of the
rigidity matrix of Kalai's framework of $P$ [Bra06, §2.8, §2.9], that is, the dual of $S(P)$. So
Theorem 4.3 of [Bra06] contains the existence of a canonical perfect pairing between $S(P)$ and
$S(P^*)$ with values in the orientation line. The theorem is stated for all cones. Its proof is given as a sketch [Bra06, §4.1], which obtains the isomorphism from the Koszul duality functor
of Braden and Lunts [BL06] and at that point assumes that the cone is rational. We did not find a proof for non-rational cones in the
literature, but our search was not systematic. The isomorphism
is not given by a formula, and Braden writes that an explicit pairing can be constructed for
$k = 1$ by "a pleasant exercise in linear algebra", while "giving an explicit description of
such a pairing for $k = 2$ in terms of the discussion in Section 2.8 seems to be much more
difficult". In a comment of 7 June 2018 on Kalai's blog post on this duality [Kal18], in which
Kalai writes that he is "not aware of a pairing or an isomorphism that demonstrates this equality
between dimensions", Braden adds: "For polygons it's not hard to write down the pairing
explicitly, but I don't think I was ever able to write a formula for the pairing for
$4$-polytopes." The pairing $lk$ of this text is an explicit perfect pairing of this kind: it is
defined by a formula for every convex $4$-polytope, rational or not, takes values in the same
orientation line, and its perfectness is proved from the rigidity of convex $3$-polytopes,
without intersection cohomology. We have not found an explicit pairing, or a natural
isomorphism, between the stresses of $P$ and of $P^*$ in the literature. We do not know whether
$lk$ agrees, up to a constant factor, with the pairing of [Bra06, Thm 4.3]. Naturality with
respect to linear isomorphisms of cones does not decide this, since a natural perfect pairing
may be multiplied by any projectively invariant function without zeros. For polygons,
@prop-braden-polygon describes the pairing of @sec-polygon in terms of conewise linear functions;
its relation to the exact sequence (22) of [Bra06] is not established here.

#question[
  Is the pairing $lk_P$ of @thm-main, read as a pairing between the duals $S(P)^*$ and
  $S(P^*)^*$ by taking the inverse form, equal to the canonical pairing of [Bra06, Thm 4.3] for
  $k = 2$, up to a constant factor that does not depend on $P$?
] <q-braden>

A possible route is the description of $lk$ as a map into the cokernel of the rigidity map
(@rem-coker).

For rational polytopes the number $g_2$ is the dimension of a primitive part of the intersection
cohomology of a toric variety, and for all polytopes it is a dimension in the combinatorial
intersection cohomology of [BBFK02, BL03, Kar04]. These theories give $g_2 >= 0$; the equality
$g_2 (P) = g_2 (P^*)$ is in all sources that we know a consequence of identities between flag
numbers. Kalai
announced in [Kal87, p. 145] that the class of polytopes with $g_2 = 0$ is closed under
polarity; the published proof is [Bra06, Thm 4.5]. For $d = 4$ this follows from
@eq-intro-sym, and also from @cor-main together with Whiteley's theorem; a perfect pairing gives
nothing here in higher dimension.

In rigidity theory, polarity relates a bar framework in $bb(R)^3$ to a structure of hinged
sheets on the same graph, with isomorphic spaces of stresses [NSW21, §8.2, Thm 12]. It is attributed there to
Whiteley; we know his papers [Whi87, Whi89] on the subject only through [NSW21]. However, this
kind of polarity does not relate the framework of a polytope to the framework of its polar, and
the survey [NSW21, §8] states: "We are not aware of any strong rigidity results using polarity
in dimensions $>= 4$". For simplicial polytopes, Lee [Lee96] defined linear and affine
$k$-stresses as polynomials; the affine $2$-stresses of a simplicial $4$-polytope $P$ are the
self-stresses of its edge graph, that is, the space $S(P)$. Lee's Theorem 22 identifies the
linear $k$-stresses of the boundary complex of a simplicial $d$-polytope $P$ with McMullen's
$(d-k)$-weights [McM93, McM96] on the simple polytope $P^*$, which are functions on the $(d-k)$-faces of $P^*$
subject to the Minkowski relations. This describes one space, the stresses of the simplicial
polytope, in terms of the faces of the polar. It is not a relation between the stresses of $P$
and the stresses of $P^*$: for a simplicial $4$-polytope $P$ the space $S(P^*)$ consists of
stresses of the framework formed by the edges of the simple polytope $P^*$ and diagonals of its
$2$-faces, which is not a simplicial complex and is outside this theory. The pairing $lk$
relates these two different spaces. The
two ingredients of our construction occur separately: stresses and loads with coefficients in
exterior powers are classical in projective statics [CW82, Izm09], and a linking number of a
cycle defined by a stress with an ordinary sphere is used in [KMMS23, Def. 5.3, 5.5] to
construct liftings; there is no second stress and no polar polytope there. In the skeletal rigidity of Tay, White and Whiteley [TWW95, TW00] stresses of simplicial complexes are
treated as homology classes with coefficients in exterior powers. We could not consult these
papers; a cycle like $z_L$ may already occur there, and we make no claim of priority for it.
A Poincaré duality between a cosheaf of forces and a sheaf of positions on dual cell structures of a surface is in
[CGH23].

*Outline.* @sec-setting fixes the notation: cones and their duals, the two cell complexes on the
boundary with their incidence numbers, and the stress spaces in a form that does not depend on
a triangulation. @sec-pairing contains the definition, an example with all numbers (the product
of two triangles), the proof that the pairing is well defined, and its behaviour under linear maps, and a formula in a Schlegel diagram. @sec-symmetry proves the symmetry, @sec-perfect the perfectness and, as corollaries of two
propositions of that proof, the rigidity of Kalai's framework and $dim S(P) = g_2 (P)$ for
$d = 4$ (@sec-rig). @sec-operations treats
connected sums and the removal of a simple vertex, @sec-polygon the analogue for polygons.
@sec-computations lists the computations that were made to test the statements. There are two
appendices: @sec-ops-removal contains the proof for the removal of a simple vertex, and
@sec-inputs proves the sign counting lemma and derives the two theorems on $3$-polytopes from it.
