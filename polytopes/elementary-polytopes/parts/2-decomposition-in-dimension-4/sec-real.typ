#import "notation.typ": *

= Realization spaces of gluings <p2-sec-real>

Let $Sigma$ be a section of the type $cal(P)$ with pieces $cal(Q)_1$, $cal(Q)_2$ and with the
set $M$ of the triangles that are not $2$-faces; for $tau in M$ let $G_k^tau$ be the facet of
$cal(Q)_k$ that meets $conv Sigma$ in $tau$. A realization of $cal(Q)_k$ carries the labels of
the vertices of $cal(P)$ in the piece. Let
$pi_k : RR(cal(Q)_k) -> (bb(R)^4)^Sigma$ be the coordinates of the four vertices of $Sigma$,
and let

- $Z = RR(cal(Q)_1) times_((bb(R)^4)^Sigma) RR(cal(Q)_2) = {(Q_1, Q_2) : pi_1(Q_1) = pi_2(Q_2)}$,
  a subset of $(bb(R)^4)^(f_0(cal(P)))$, where the vertices of $Sigma$ are written once;
- $Z^"opp" subset Z$ be the set of the pairs with $Q_1$, $Q_2$ on opposite sides of
  $aff Sigma$, which is open and closed in $Z$;
- $Z_M subset Z^"opp"$ be the set of the pairs for which, for every $tau in M$, the facets
  $G_1^tau$ and $G_2^tau$ lie in a common hyperplane. Both hyperplanes contain the plane
  $aff tau$, so this is one equation for each $tau in M$:
  $ Phi_tau = det(tau, vb(a)_1, vb(a)_2) = 0 , $ <p2-eq-coplanar>
  the determinant, in homogeneous coordinates, of the three vertices of $tau$, a vertex $a_1$
  of $G_1^tau$ outside $tau$ and a vertex $a_2$ of $G_2^tau$ outside $tau$.

#theorem[
  + $RR(cal(P)) subset Z_M$, and $RR(cal(P))$ is the set of those $(Q_1, Q_2) in Z_M$ for
    which $Q_1 union Q_2$ is convex, the points of $Sigma$ are vertices of it, and $G_1^tau$,
    $G_2^tau$ lie in different hyperplanes for the triangles $tau in.not M$.
  + $RR(cal(P))$ is open in $Z_M$.
  + If $cal(P)$ is elementary, then $Z$ is a smooth manifold of dimension
    $dim RR(cal(Q)_1) + dim RR(cal(Q)_2) - 16$, and at every point of $RR(cal(P))$ the
    differentials of the $abs(M)$ functions $Phi_tau$ that define $Z_M$ in $Z^"opp"$ are
    linearly independent. So near $RR(cal(P))$ the set $Z_M$ is a submanifold of $Z$ of
    codimension $abs(M)$, and $RR(cal(P))$ is an open subset of it.
  + The map $RR(cal(P)) -> Rpr(cal(Q)_1) times Rpr(cal(Q)_2)$ that sends a realization to the
    projective classes of its two pieces is well defined on projective classes, and it is
    surjective.
  + Let neither piece be a simplex, let $Q_1$, $Q_2$ be realizations of the pieces, and let
    $vb(o)_k$ be the frame point of $(Q_k, conv Sigma)$, the common point of the four
    hyperplanes of the facets of $Q_k$ adjacent to $conv Sigma$, a point of the projective
    space outside $aff Sigma$ and outside $Q_k$. Let $Theta$ be the set of the projective
    transformations $theta$ that are admissible for $Q_2$ and map the four vertices of
    $Sigma$ in $Q_2$ to those in $Q_1$; it is an open subset of a coset of the
    $8$-dimensional group of the projective transformations that fix four points spanning a
    hyperplane. Let $Lambda_M$ be the projective subspace spanned by $vb(o)_1$ and the
    intersection of the planes $aff tau$, $tau in M$, where for $M = emptyset$ this
    intersection is $aff Sigma$; it has dimension $4 - abs(M)$, and
    $Lambda_M = {vb(o)_1}$ for $abs(M) = 4$. Then
    $ Theta_M = {theta in Theta : theta(vb(o)_2) in Lambda_M} $
    is a smooth submanifold of $Theta$ of dimension $8 - abs(M)$, and
    $ {theta in Theta : Q_1 union theta(Q_2) "is a realization of" cal(P)
      "in which" Sigma "is the given section"} $
    is an open subset of $Theta_M$. It is not empty if $vb(o)_1$ is a point at infinity, and
    so for every $Q_1$ after a projective transformation of $Q_1$.
] <p2-thm-real>

For $M = emptyset$, the case of connected sums, a first-order version is
@p1-prop-elem-sum. Realization spaces of connected sums are a main tool of Richter-Gebert [RG96]; we did not compare his lemmas with (1)–(4) for $M = emptyset$, and do not claim that this case is new.

#proof[
  (1) By @p2-prop-cut (2), (3) a realization $P$ of $cal(P)$ is cut by $aff Sigma$ into
  realizations $Q_1$, $Q_2$ of the pieces with the vertices of $P$; the facets $G_1^tau$,
  $G_2^tau$ are the two parts of a cut facet for $tau in M$, and for $tau in.not M$ they are
  two different facets of $P$ through the $2$-face $tau$. So $RR(cal(P)) subset Z_M$, with the
  three properties. Conversely let $(Q_1, Q_2) in Z_M$ have the three properties, and
  $P = Q_1 union Q_2$. It is a $4$-polytope. Near a point outside $aff Sigma$ it coincides
  with $Q_1$ or with $Q_2$, and the relative interior of $conv Sigma$ is interior to $P$,
  because the two pieces lie on opposite sides of their common facet. So the vertices of $P$
  are those of $Q_1$ and $Q_2$. For a triangle $tau$ of $Sigma$ the facet $G_1^tau$ of $Q_1$
  contains a $3$-dimensional piece of $partial P$; a convex body whose boundary contains a
  $3$-dimensional piece of a hyperplane is supported by that hyperplane, so $G_1^tau$ lies in
  a facet of $P$, which contains $tau$. No facet contains $Sigma$. So $Sigma$ is a section of
  $P$ with the pieces $Q_1$, $Q_2$. For $tau in M$ the two facets $G_1^tau$, $G_2^tau$ lie in
  one hyperplane, on the two sides of the plane $aff tau$ in it, and the relative interior of
  $tau$ lies in the relative interior of the facet of $P$ in this hyperplane; so $tau$ is not
  a $2$-face. For $tau in.not M$ the facet of $P$ that contains $G_1^tau$ has no point on side
  $2$: otherwise its part on side $2$ would be a facet of $Q_2$ through $tau$ other than
  $conv Sigma$, that is, $G_2^tau$, in the same hyperplane. Likewise the facet of $P$ that
  contains $G_2^tau$ has no point on side $1$. So the intersection of these two facets lies
  in $conv Sigma$ and contains $tau$, and it is $tau$: a $2$-face. Hence the set of the
  triangles that are not $2$-faces is $M$, and by @p2-thm-gluing (1) $P$ has the incidence
  structure $Gamma(cal(Q)_1, conv Sigma, cal(Q)_2, conv Sigma, "id", M)$, which is that of
  $cal(P)$.

  (2) Let $vb(x)^0 in RR(cal(P))$ and $vb(x) in Z_M$ near $vb(x)^0$. For a facet $G$ of
  $cal(P)$ that is not cut, the vertices of $G$ are the vertices of a facet of $cal(Q)_1$ or
  $cal(Q)_2$ (@p2-prop-cut (2)), so in $vb(x)$ they span a hyperplane; for a cut facet
  $G = G_1^tau union G_2^tau$ they span a hyperplane by the equation of $tau$. This
  hyperplane depends continuously on $vb(x)$, since it is spanned by four fixed affinely
  independent vertices of $G$, and at $vb(x)^0$ all other vertices are strictly on one side
  of it. So for $vb(x)$ near $vb(x)^0$ every facet of $cal(P)$ has a hyperplane that contains
  exactly its vertices and has the others strictly on one side. By @p2-thm-rs (3), $vb(x)$ is a
  realization of $cal(P)$.

  (3) The pieces are elementary (@p2-prop-cut), so $RR(cal(Q)_k)$ is a manifold of dimension
  $lev(cal(Q)_k) + 20$ (@p2-thm-rs (1)). The affine group acts on $RR(cal(Q)_k)$, it acts
  transitively on the affinely independent quadruples of points, and $pi_k$ is equivariant;
  so $pi_k$ is a submersion, and the fibre product $Z$ is a manifold of dimension
  $dim RR(cal(Q)_1) + dim RR(cal(Q)_2) - 16$, whose tangent space at a point is the fibre
  product of the tangent spaces. Since $c = 0$ for the pieces, the tangent space of
  $RR(cal(Q)_k)$ at $Q_k$ is $Mot(Q_k)$: both have dimension $NG(cal(Q)_k)$, and tangent
  vectors keep the vertices of every facet on a hyperplane to first order. So the tangent
  space of $Z$ at $vb(x)$ is the space $Y_Sigma$ of @p2-sec-cuts-known.

  _The differential of $Phi_tau$._ Let $vb(x) in RR(cal(P))$, $tau in M$, and let $G$ be the
  cut facet of $tau$, with the affine function $ell_G$. We have $Phi_tau = ell(vb(a)_2)$,
  where $ell$ is the affine function $vb(y) |-> det(tau, vb(a)_1, vb(y))$; it vanishes on the
  hyperplane of $G_1^tau$ and depends on the positions of the vertices of $tau$ and of $a_1$,
  and at $vb(x)$ it equals $gamma ell_G$ with a constant $gamma != 0$. Let
  $dot(vb(w)) in Y_Sigma$ be a tangent vector at $vb(x)$, let $ell'$ be the derivative of
  $ell$ along $dot(vb(w))$, and let $dot(ell)_1$, $dot(ell)_2$ be the affine functions of
  @p2-eq-motion for the facets $G inter Q_1$, $G inter Q_2$ and $dot(vb(w))$. The derivative of
  $Phi_tau$ is $ell'(vb(a)_2) + overline(ell)(dot(vb(a))_2)$. Since $ell$ vanishes at the
  moving vertices $vb(w)_i$ of $tau$ and at $vb(a)_1$, we have
  $ell'(vb(w)_i) + overline(ell)(dot(vb(w))_i) = 0$ at these four points; so $ell' \/ gamma$
  and $dot(ell)_1$ agree at four affinely independent points of $aff G$, and
  $ell' \/ gamma - dot(ell)_1$ is a multiple of $ell_G$. With $ell_G (vb(a)_2) = 0$ and
  $dot(ell)_2(vb(a)_2) + overline(ell)_G (dot(vb(a))_2) = 0$ this gives
  $ dif Phi_tau (dot(vb(w))) = gamma (dot(ell)_1(vb(a)_2) + overline(ell)_G (dot(vb(a))_2))
    = gamma (dot(ell)_1 - dot(ell)_2)(vb(a)_2) = gamma chi(vb(a)_2) kappa_G (dot(vb(w))) $
  by @p2-eq-hinge, and $chi(vb(a)_2) != 0$, because $a_2$ is a vertex of $P$ outside $Sigma$ and
  $P inter aff Sigma = conv Sigma$. So $dif Phi_tau$ is a non-zero multiple of $kappa_G$ on
  the tangent space $Y_Sigma$ of $Z$, and the $abs(M)$ forms $kappa_G$ are linearly
  independent on $Y_Sigma$ (@p2-prop-cut-c (3)). This is the independence; the rest is the
  implicit function theorem and (2).

  (4) A projective transformation that is admissible for $P$ is admissible for the pieces
  and maps them to the pieces of the image. Surjectivity is @p2-thm-gluing (2): for given
  realizations $Q_1$, $Q_2$ there are projective images of each whose union is a realization
  of $Gamma$, that is, of $cal(P)$, with these pieces.

  (5) The hyperplane of $theta(G_2^tau)$ is spanned by $tau$ and $theta(vb(o)_2)$, that of
  $G_1^tau$ by $tau$ and $vb(o)_1$, and $vb(o)_1$, $theta(vb(o)_2)$ do not lie in
  $aff Sigma$. So the two hyperplanes coincide if and only if $theta(vb(o)_2)$ lies in the
  hyperplane spanned by $aff tau$ and $vb(o)_1$. The four hyperplanes spanned by a plane
  $aff tau$ and $vb(o)_1$ meet in the single point $vb(o)_1$, so the intersection of
  $abs(M)$ of them has dimension $4 - abs(M)$; it is $Lambda_M$, and the conditions for
  $tau in M$ together say $theta(vb(o)_2) in Lambda_M$. The group of the projective
  transformations that fix the four points has dimension $24 - 16 = 8$ and acts transitively
  on the complement of the hyperplane $aff Sigma$: in a basis of $bb(R)^5$ that consists of
  the four points and one further vector, its elements are the matrices that are diagonal
  on the span of the four points and arbitrary on the fifth vector. So
  $theta |-> theta(vb(o)_2)$ is a submersion onto this complement, and the preimage
  $Theta_M$ of $Lambda_M without aff Sigma$ is a submanifold of codimension $abs(M)$. The set
  in question is contained in $Theta_M$ by (1), and it is open in $Theta_M$ by (2), because
  $theta |-> (Q_1, theta(Q_2))$ is continuous with values in $Z_M$ near a point of the set.
  If $vb(o)_1$ is at infinity, $Q_1$ is in tent form after an affine map, and Steps 2–5 of
  the proof of @p2-thm-gluing construct an element: $theta$ is the map that puts $Q_2$ in tent
  form below $aff Sigma$, followed by $psi$ if $abs(M) <= 3$.
]


The dimensions agree: $RR(cal(P))$ is a manifold of dimension $lev(cal(P)) + 20$, and
$lev(cal(P)) + 20 = (lev(cal(Q)_1) + 20) + (lev(cal(Q)_2) + 20) - 16 - abs(M)$ by @p2-eq-level.
This count alone shows that $RR(cal(P))$ is a submanifold of codimension $abs(M)$ of $Z$; it
does not show the independence of the equations. In (5) we do not claim that the set is
non-empty for a fixed $Q_1$ with a finite frame point.

#remark[
  For types that are not elementary, (1), (2), (4), (5) of @p2-thm-real hold unchanged; (4)
  rests on @p2-thm-gluing (2), which does not use $g_2 = 0$. Only (3) uses smoothness. The
  independence of the forms $kappa_G$ on $Y_Sigma$ holds for every $4$-polytope; it is the
  statement on tangent spaces behind (3).
] <p2-rem-real-general>

#remark[
  _Dimensions modulo projective transformations._ For elementary types that are not pyramids,
  $dim Rpr = lev - 4$ (@p2-thm-rs (2)), and
  $(lev(cal(Q)_1) - 4) + (lev(cal(Q)_2) - 4) + 8 - abs(M) = lev(cal(P)) - 4$. If the pieces
  are not pyramids, $cal(P)$ is not a pyramid, since the pieces of a pyramid are pyramids
  (@p2-thm-pyr-sections (2)); so $Rpr(cal(P))$ is a manifold. So for pieces that are neither
  pyramids nor simplices the map of @p2-thm-real (4) induces a surjection
  $Rpr(cal(P)) -> Rpr(cal(Q)_1) times Rpr(cal(Q)_2)$ between manifolds whose dimensions
  differ by $8 - abs(M)$, the dimension of $Theta_M$. In particular an elementary polytope
  that is glued from two pieces that are neither pyramids nor simplices is never
  projectively unique: $dim Rpr >= 8 - abs(M) >= 4$. This is contained in the classification
  of the projectively unique elementary $4$-polytopes @p1-thm-seven.

  We do not claim that the fibres of this map are, locally, open subsets of the manifolds
  $Theta_M$. For a fixed representative $Q_1$ the set of @p2-thm-real (5) is a chart of the
  fibre over the classes of $Q_1$ and $Q_2$, not the fibre: a realization $P$ in the fibre
  has a piece $theta_1(Q_1)$, and $theta_1^(-1)$ need not be admissible for $P$. So @p2-thm-real does not describe the fibres.

  They are determined in Part V (@p5-thm-product), in every dimension and for all polytopes, with a different normal form of a gluing: $Rpr(cal(P))$ is homeomorphic to the product of $Rpr(cal(Q)_1)$, $Rpr(cal(Q)_2)$ and a euclidean space, such that the map above is the projection. For elementary polytopes the product is a diffeomorphism, and it follows that $Rpr(cal(P))$ is a cell. We do not use this here.
] <p2-rem-real-fibres>

#remark[
  _A simplex piece._ If $cal(Q)_1$ is a simplex with the vertex $s$ outside $Sigma$, the
  same proof gives: the realizations of $cal(P)$ with a given piece $Q_2$ correspond to the
  positions of $vb(s)$ in an open subset of the flat of dimension $4 - abs(M)$ in which the
  hyperplanes $aff G_2^tau$, $tau in M$, meet. Accordingly
  $dim RR(cal(P)) = dim RR(cal(Q)_2) + 4 - abs(M)$, in agreement with
  $lev(cal(P)) = lev(cal(Q)_2) + 4 - abs(M)$. This is the region of the new point in the
  pseudo-stacking of [PW06] (see @p2-rem-known-ops).
] <p2-rem-real-simplex>
