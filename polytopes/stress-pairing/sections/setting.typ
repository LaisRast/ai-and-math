#import "../preamble.typ": *

= Setting <sec-setting>

== Cones and the polar cone <sec-cones>

Let $W$ be a real vector space of dimension $5$ and $C subset W$ a closed pointed convex
polyhedral cone with non-empty interior whose section with an affine hyperplane not through
$vb(0)$ is a $4$-polytope $P$. We call $C$ a _cone over $P$_. The faces of $C$
other than ${vb(0)}$ are the cones over the non-empty faces of $P$, and we name them by the
faces of $P$. Let $vb(V)_1, ..., vb(V)_n in W$ span the extreme rays of $C$ (the vertices of
$P$), and let $F_1, ..., F_m$ be the facets. For every facet $F_j$ there is a linear form
$H_j in W^*$, unique up to a positive factor, with $H_j >= 0$ on $C$ and $H_j (vb(V)_i) = 0$
exactly for $i in F_j$. We also write $H_F$ for the form of a facet $F$. A face $sigma$ is
identified with its set of vertices, and
$ W_sigma = spn{ vb(V)_i : i in sigma } , quad dim W_sigma = dim sigma + 1 . $
So $W_v = bb(R) vb(V)_v$ for a vertex $v$, $W_e$ is a plane for an edge $e$, $dim W_G = 3$ for a
$2$-face $G$, and $W_F = ker H_F$ for a facet $F$. For a subspace $A subset W$ we write
$ann A subset W^*$ for the space of the forms that vanish on $A$, and $W \/ vb(V)_v$ for
$W \/ bb(R) vb(V)_v$.

We use the following standard facts about the face lattice of a $4$-polytope.

- *(F1)* The forms $H_j$ of the facets $F_j supset.eq sigma$ span $ann W_sigma$.
- *(F2)* A $2$-face $G$ lies in exactly two facets $F, F'$, and $G = F inter F'$; we call $F, F'$
  _adjacent_. The restriction of $H_(F')$ to $W_F$ is a non-zero form that vanishes on $W_G$
  and is positive on the other vertices of $F$.
- *(F3)* An edge $e$ lies in $R >= 3$ facets and in $R$ $2$-faces, and they can be numbered
  cyclically $F_1, ..., F_R$ and $G_1, ..., G_R$ (indices modulo $R$) with
  $G_s = F_(s-1) inter F_s$. Two facets through $e$ that are not adjacent meet exactly in $e$.
  Two facets that contain two different edges are adjacent.
- *(F4)* For a vertex $v$ the image of $C$ in $W \/ vb(V)_v$ is a pointed cone over the vertex
  figure $Q_v$, a convex $3$-polytope. Its extreme rays are the images of the $vb(V)_a$ for the
  edges $v a$, the linear spans of its $2$-faces are the images of the $W_G$ for the $2$-faces $G in.rev v$, and
  those of its facets are the images of the $W_F$ for the facets $F in.rev v$.

*The polar.* The dual cone $C^or = { h in W^* : h >= 0 "on" C }$ is a cone over the polar
polytope $P^*$. Its extreme rays are spanned by $H_1, ..., H_m$, and its facet forms are
$vb(V)_1, ..., vb(V)_n$, read as elements of $W = W^(**)$. No centre of polarity is needed. The
faces correspond by an inclusion-reversing bijection $sigma |-> sigma^*$: a facet $F_j$ of $P$
is a vertex of $P^*$; a $2$-face $G = F inter F'$ is the edge $G^*$ of $P^*$ that joins $F$ and
$F'$; an edge $e$ is the $2$-face $e^*$ of $P^*$ whose vertices are the facets through $e$, in
the cyclic order of (F3); a vertex $v$ is the facet $v^*$ of $P^*$. The span of the rays of
$sigma^*$ is $ann W_sigma$. Everything that is defined below for $(W, C, vb(V), H)$ is defined in
the same way for $(W^*, C^or, H, vb(V))$; we refer to this as _the same construction for $P^*$_.

#lemma[
  Let $e$ be an edge of $P$ and $G$ a $2$-face that contains $e$. Every
  $beta in Lambda^2 (ann W_e)$ vanishes on $Lambda^2 W_G$. In particular $H_j and H_(j')$
  vanishes on $Lambda^2 W_G$ whenever $F_j$ and $F_(j')$ contain a common edge of $G$.
] <lem-ann>

#proof[
  $W_G \/ W_e$ has dimension $1$, so the restrictions to $W_G$ of the forms in $ann W_e$ form a
  space of dimension at most $1$, and the second exterior power of this space is $0$.
]

== Exterior algebra <sec-ext>

For $vb(x), vb(y) in W$ and $h, h' in W^*$ the pairing $Lambda^2 W times Lambda^2 W^* -> bb(R)$
is
$ ip(vb(x) and vb(y), h and h') = h(vb(x)) h'(vb(y)) - h(vb(y)) h'(vb(x)) . $
For $h in W^*$ the contraction $iota_h : Lambda^2 W -> W$ is
$iota_h (vb(x) and vb(y)) = h(vb(x)) vb(y) - h(vb(y)) vb(x)$. Then, for $xi in Lambda^2 W$,
$ ip(xi, h and h') = h'(iota_h xi) , quad h(iota_h xi) = 0 , quad
  ker iota_h = Lambda^2 (ker h) "for" h != 0 . $ <eq-contraction>
For subspaces $A, B$ of a vector space, $Lambda^2 A inter Lambda^2 B = Lambda^2 (A inter B)$. For
a subspace $A subset W$ we write $A and W$ for the span of the $vb(a) and vb(w)$ with
$vb(a) in A$, $vb(w) in W$; it is the kernel of $Lambda^2 W -> Lambda^2 (W \/ A)$. If $h, h'$
are linearly independent and $K = ker h inter ker h'$, then the annihilator of $h and h'$ in
$Lambda^2 W$ is $K and W$: both have codimension $1$, and $h and h'$ vanishes on $K and W$. The
same notation is used with the roles of $W$ and $W^*$ exchanged.

== The boundary complexes and the orientation rule <sec-complexes>

Let $X_0$ be the face complex of $partial P$: its cells are the vertices, edges, $2$-faces and
facets of $P$. A _triangulation_ $T$ of the $2$-faces is a triangulation of every $2$-face
without new vertices; its _bars_ are the edges of $P$ and the diagonals of $T$. Let $X_T$ be the
complex with the cells: vertices, bars, the triangles of $T$, and the facets. Both are regular
cell decompositions of the $3$-sphere $partial P$.

*Orientation rule.* Fix an orientation $o$ of $W$. Orient $W_v$ by $vb(V)_v$. For every edge,
every $2$-face and every triangle $sigma$ choose an orientation $o_sigma$ of its span (for a
triangle $tau$ of the $2$-face $G$ this is an orientation of $W_tau = W_G$; an ordered pair
$(vb(V)_a, vb(V)_b)$ orients the edge or diagonal $a b$ "from $a$ to $b$"; an ordered triple of
independent rays orients a $2$-face or a triangle). For a facet $F$ let $o_F$ be the
orientation of $W_F$ for which $(o_F, vb(V)_q) = o$ for $q in.not F$. For cells
$rho subset sigma$ with $dim sigma = dim rho + 1$ and a vertex $p$ of $sigma$ with
$vb(V)_p in.not W_rho$ put
$ [sigma : rho] = +1 "if" (o_rho, vb(V)_p) = o_sigma , quad "and" -1 "otherwise," $
except that the sign is reversed for $dim rho = 0$; so $[e : b] = +1$ and $[e : a] = -1$ for a
bar $e$ oriented from $a$ to $b$. Explicitly, for a $2$-face or triangle $G$ oriented by
$(a, b, c)$, a bar $a b$ of it oriented from $a$ to $b$, and a facet $F supset G$:
$ [G : a b] = +1 , quad
  [F : G] = sign o(vb(V)_a, vb(V)_b, vb(V)_c, vb(V)_p, vb(V)_q) , quad p in F without G , quad q in.not F . $ <eq-incidence>
The numbers do not depend on $p$ and $q$, because all vertices $p$ of $sigma$ with
$vb(V)_p in.not W_rho$ lie on the same side of $W_rho$ in $W_sigma$. (For a triangle $tau$ of a
$2$-face $G subset F$ the vertex $p$ in $[F : tau]$ is a vertex of $F$ outside $G$.) The
boundary maps are $partial sigma = sum_rho [sigma : rho] rho$, and the coboundary $delta$ is the
transpose; $rho^or$ denotes the cochain that is $1$ on $rho$ and $0$ on the other cells. Chains
and cochains of a complex $X$ with coefficients in a vector space are written $C_k (X; dot)$ and
$C^k (X; dot)$, cycles $Z_k$, boundaries $B_k$, cocycles $Z^k$, coboundaries $B^k$; and $ip(dot, dot)$ also denotes the pairing of
a $2$-chain with coefficients in $Lambda^2 W$ and a $2$-cochain with coefficients in
$Lambda^2 W^*$, summed over the $2$-cells, and likewise for $3$-chains and $3$-cochains.

The next lemma says that such numbers compute the homology as soon as they satisfy
$partial partial = 0$. We state it in general because it is used for one more complex in
@sec-ops-removal.

#lemma[
  Let $X$ be a finite regular cell complex, and for every cell $sigma$ and every cell $rho$ of
  codimension $1$ in the boundary of $sigma$ let a number $[sigma : rho] in {1, -1}$ be given. Suppose
  that the two end points of every $1$-cell have opposite signs, and that
  $partial partial = 0$ for $partial sigma = sum_rho [sigma : rho] rho$. Then this complex is
  isomorphic to the cellular chain complex of $X$. In particular it computes the homology of
  $X$, with coefficients in any real vector space.
] <lem-regular>

#proof[
  Let $chevron.l sigma : rho chevron.r$ be the incidence numbers of the cellular chain complex, for fixed
  orientations of the cells. They are $plus.minus 1$ for the cells $rho$ of codimension $1$ in the
  boundary of $sigma$, because $X$ is regular: the attaching map of $sigma$ is a homeomorphism onto a
  sphere, which is a subcomplex. We construct signs $epsilon(sigma) in {1, -1}$ with
  $[sigma : rho] = epsilon(sigma) chevron.l sigma : rho chevron.r epsilon(rho)$ by induction on the dimension; then
  $sigma |-> epsilon(sigma) sigma$ is an isomorphism of complexes. Put $epsilon = 1$ on the
  $0$-cells. For a $1$-cell both systems have opposite signs at the two end points, so they
  agree up to a sign $epsilon(sigma)$. Let $dim sigma = k >= 2$, and let
  $c = sum_rho [sigma : rho] epsilon(rho) rho$, a cellular chain on the boundary sphere of $sigma$. For a
  cell $pi$ of dimension $k - 2$ the coefficient of its boundary at $pi$ is
  $ sum_rho [sigma : rho] epsilon(rho) chevron.l rho : pi chevron.r
    = epsilon(pi) sum_rho [sigma : rho] [rho : pi] = 0 . $
  So $c$ is a cycle, and so is $sum_rho chevron.l sigma : rho chevron.r rho$. The $(k-1)$-cycles of a cell
  decomposition of a $(k-1)$-sphere form a space of dimension $1$. Both cycles have coefficients
  $plus.minus 1$, so they agree up to a sign, and this sign is $epsilon(sigma)$.
]

#lemma[
  For $X = X_0$ and for $X = X_T$:
  + $partial partial = 0$, and the complex computes the homology of the $3$-sphere; in
    particular its homology and its cohomology vanish in the degrees $1$ and $2$, that is,
    $Z_k (X) = B_k (X)$ and $Z^k (X) = B^k (X)$ for $k = 1, 2$, with coefficients in any real
    vector space.
  + Every $2$-cell lies in exactly two facets $F, F'$, and $[F : G] = -[F' : G]$.
  + Let $e$ be an edge and $F_1, ..., F_R$, $G_1, ..., G_R$ as in (F3). In $X_0$ the product
    $[F_s : G_s] dot [G_s : e]$ does not depend on $s$. In $X_T$ the same holds for
    $[F_s : tau_s] dot [tau_s : e]$, where $tau_s$ is the triangle of $G_s$ that has $e$ as a
    side. For a diagonal $d$ of a $2$-face $G subset F$ and the two triangles $tau, tau'$ of $G$
    at $d$: $[F : tau] [tau : d] + [F : tau'] [tau' : d] = 0$.
] <lem-inc>

#proof[
  The rule is the usual one: "orientation of $rho$, then a vector pointing into $sigma$". Both
  complexes are regular cell decompositions of a $3$-sphere, and the two end points of a bar have
  opposite signs by the rule. So, by @lem-regular, it suffices for (1) to prove
  $partial partial = 0$; the statement on the cohomology follows, because the cochain complex is the
  dual of the chain complex. The reversal of the sign for $dim rho = 0$ multiplies $partial_1$ by $-1$
  and does not affect $partial partial = 0$.

  Let $rho subset sigma$ be faces of $P$ with $dim sigma = dim rho + 2$, where $sigma = P$, with
  $W_P = W$ and $o_P = o$, is allowed. There are exactly two faces $sigma', sigma''$ between them; let
  $u, u'$ be vertices of $sigma', sigma''$ outside $rho$. The image of the cone over $sigma$ in
  $W_sigma \/ W_rho$ is the $2$-cone spanned by the images of $vb(V)_u$ and $vb(V)_(u')$, so
  $(o_rho, vb(V)_u, vb(V)_(u'))$ is an orientation of $W_sigma$, equal to
  $[sigma' : rho] [sigma : sigma'] dot o_sigma$, and
  $(o_rho, vb(V)_(u'), vb(V)_u) = [sigma'' : rho] [sigma : sigma''] dot o_sigma$. The two are opposite.
  This gives $partial partial = 0$ on $X_0$, and for $sigma = P$ it gives statement (2), since
  $[P : F] = +1$ by the choice of $o_F$. In $X_T$ the same argument applies to all pairs except
  $(F, d)$ for a diagonal $d$. In particular, for a pair $(F, e)$ with $e$ an edge of $P$, the
  two triangles $tau, tau'$ of $F$ at $e$ lie in the two different $2$-faces $G, G'$ of $F$
  through $e$, and the argument applies with $u$ the vertex of $tau$ not on $e$ and $u'$ the
  vertex of $tau'$ not on $e$ ($u$ lies in $F without G'$ and $u'$ in $F without G$). For a
  diagonal $d$ of a $2$-face $G subset F$ the two triangles at $d$ lie on opposite sides of
  $W_d$ in $W_G$: if both are oriented like $G$, then $[F : tau] = [F : tau']$ and
  $[tau : d] = -[tau' : d]$.

  Statement (3): for the facet $F_s$ the two $2$-faces (or triangles) through $e$ are $G_s$ and
  $G_(s+1)$, so
  $ [F_s : G_s] [G_s : e] = -[F_s : G_(s+1)] [G_(s+1) : e] = [F_(s+1) : G_(s+1)] [G_(s+1) : e] $
  by $partial partial = 0$ and statement (2).
]

For $P^*$ the same rule is applied to $(W^*, C^or)$ with the dual orientation $o^*$, defined by
$ o(vb(v)_1, ..., vb(v)_5) dot o^*(h_1, ..., h_5) = sign det (h_beta (vb(v)_alpha))_(alpha, beta) . $ <eq-dual-or>
We write $X_0^*$ for the face complex of $partial P^*$.

*The orientation line.* $orl(W)$ is the $1$-dimensional space of the functions $phi$ on the two
orientations of $W$ with $phi(-o) = -phi(o)$. The map $o |-> o^*$ identifies $orl(W^*)$ with
$orl(W)$.

== The stress spaces <sec-stress>

A pair ${i, k}$ of different vertices of $P$ is _admissible_ if $i$ and $k$ lie in a common
$2$-face. It is then an edge, or a _chord_ of exactly one $2$-face $G$, the smallest face that
contains both.

#definition(name: [Kalai [Kal87] for $S_T (P)$])[
  + $Sfull (P)$ is the space of the symmetric $n times n$ matrices $L$ with $L_(i k) = 0$ unless
    $i = k$ or ${i, k}$ is admissible, and
    $ sum_k L_(i k) vb(V)_k = 0 quad "for every" i . $ <eq-stress>
  + For a $2$-face $G$, $Planar(G) subset Sfull (P)$ is the subspace of the matrices supported
    on the entries $(i, k)$ with $i, k in G$.
  + $S(P) = Sfull (P) \/ plus.o.big_G Planar(G)$ is _the space of affine $2$-stresses of $P$_.
  + For a triangulation $T$ of the $2$-faces, $S_T (P) subset Sfull (P)$ is the subspace of the
    matrices supported on the bars of $T$ and the diagonal. This is the space of self-stresses
    of Kalai's framework of $P$ for $T$.
] <def-stress>

The diagonal entries are determined by the others:
$L_(i i) vb(V)_i = - sum_(k != i) L_(i k) vb(V)_k$. If $vb(V)_i = (vb(w)_i, 1)$ for points
$vb(w)_i in bb(R)^4$, the equations @eq-stress say $L_(i i) = - sum_(k != i) L_(i k)$ and
$sum_(k != i) L_(i k) (vb(w)_k - vb(w)_i) = 0$, the equilibrium of the tensions $L_(i k)$ at the vertex $i$. Under a rescaling
$vb(V)_i -> lambda_i vb(V)_i$ with $lambda_i > 0$ the stresses are transported by
$L_(i k) -> L_(i k) \/ (lambda_i lambda_k)$; the invariant objects are the tensors
$L_(i k) vb(V)_i times.o vb(V)_k$.

#lemma[
  + The sum of the spaces $Planar(G)$ is direct, and $dim Planar(G) = (t - 2)(t - 3) \/ 2$ for a
    $2$-face $G$ with $t$ vertices.
  + For every triangulation $T$ the map $S_T (P) -> S(P)$ is an isomorphism.
] <lem-tri>

#proof[
  We use two facts about a convex polygon with $t$ vertices, in the cone form of this section.
  (P1) A triangulated polygon has no non-zero self-stress: a triangle of the triangulation
  that has two sides on the boundary has a vertex that lies in two bars only; these are not
  collinear and carry no tension; remove the vertex and repeat. (P2) A triangulated polygon
  is infinitesimally rigid in its plane, with $2 t - 3$ independent bars; so for every chord $c$
  that is not in the triangulation there is a planar stress supported on the triangulation and
  $c$, and by (P1) it is not $0$ on $c$.

  (1) Let $sum_G L^G = 0$ with $L^G in Planar(G)$. A chord belongs to one $2$-face only, so every
  $L^G$ vanishes on all chords: it is supported on the boundary cycle of $G$ and is $0$ by
  (P1), since the boundary cycle is contained in a triangulation. The dimension is the
  number $t(t-1) \/ 2$ of pairs minus the rank $2 t - 3$ of the rigidity matrix of the complete
  graph on $t$ points in the plane.

  (2) Injective: let $L = sum_G L^G in S_T (P)$ with $L^G in Planar(G)$. On a chord of $G$ the
  entry of $L$ is that of $L^G$; so $L^G$ is supported on the bars of $T$ in $G$ and is $0$ by
  (P1). Surjective: by (P2) every chord that is not in $T$ can be removed from a matrix
  of $Sfull (P)$ by subtracting a planar stress supported on that chord and on bars of $T$.
]

For two triangulations $T, T'$ we write
$ chi_(T, T') : S_T (P) -> S_(T') (P) $
for the composition of the isomorphism $S_T (P) -> S(P)$ of @lem-tri (2) with the inverse of that
for $T'$, and call it the _change of the triangulation_. It occurs only in the description of
the computations in @sec-computations.

*Whiteley's theorem.* Kalai's framework of a $d$-polytope, $d >= 3$, is infinitesimally rigid for every
triangulation $T$. This is Theorem W of [Kal87, p. 132], where it is attributed to Whiteley
[Whi84]. We did not have access to [Whi84]; in [SWZ09, Thm 2.3] the result is quoted as
Theorem 8.6 together with Theorem 2.9 of that paper. For $d = 4$ it gives $dim S(P) = g_2 (P)$, the
number @eq-intro-g2. We derive this case in @cor-whiteley from the two theorems on
$3$-polytopes of @sec-inputs-statement. No proof in this text uses the theorem for $d = 4$, the
equality $dim S(P) = g_2 (P)$ or the identity $g_2 (P) = g_2 (P^*)$ as an assumption; they are
quoted only for comparison. The case $d = 3$ is @thm-alex, which is derived in @sec-inputs.

*The same for $P^*$.* A pair ${j, j'}$ of facets is admissible for $P^*$ if $F_j$ and $F_(j')$
contain a common edge $e$ of $P$. It is an edge of $P^*$ if the facets are adjacent, and
otherwise a chord of exactly one $2$-face $e^*$, by (F3). $Sfull (P^*)$ is the space of the
symmetric $m times m$ matrices $M$ with $M_(j j') = 0$ unless $j = j'$ or ${j, j'}$ is
admissible, and $sum_(j') M_(j j') H_(j') = 0$ for every $j$; the spaces $Planar(e^*)$, $S(P^*)$
and $S_(T^*) (P^*)$ are defined in the same way, for the edges $e$ of $P$ and for triangulations
$T^*$ of the $2$-faces of $P^*$.
