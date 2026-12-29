#import "notation.typ": *

= Flips and the projective realization space <p7-sec-flips>

#proof(title: [Proof of @p7-thm-intro-flip])[
  By @p7-eq-polar we may assume that the flip is of type I, at a simple vertex $v$ of $cal(P)$
  with the facets $F_1, ..., F_4$, none of them a tetrahedron, the neighbours $n_1, ..., n_4$
  and the new facet $T$ of $cal(P)'$. We construct maps
  $a : XX(cal(P)) -> XX(cal(P)')$ and $b : XX(cal(P)') -> XX(cal(P))$.

  _The map_ $a$. Let $(vb(V), H)$ be a cone over $cal(P)$. Up to a linear map and positive factors
  it is the cone of a realization, so by @p1-thm-elem-move there is a linear form $H_T$ that vanishes on
  $vb(V)_(n_1), ..., vb(V)_(n_4)$ and is positive on all other $vb(V)_x$, $x != v$. These four vectors
  are linearly independent, so $H_T$ is unique up to a positive factor. Removing $vb(V)_v$ and
  adding $H_T$ gives a cone over $cal(P)'$, again by @p1-thm-elem-move.

  _The map_ $b$. Let $(vb(V)', H')$ be a cone over $cal(P)'$. Then $(H', vb(V)')$ is a cone over
  the polar of $cal(P)'$, in which $T$ is a simple vertex whose four facets $n_1, ..., n_4$ are
  not tetrahedra and whose neighbours are the facets $F_i without {v}$ of $cal(P)'$
  (@p2-lem-inverse and its proof). By the first part, applied to the polar, there is a vector
  $vb(V)_v$, unique up to a positive factor, on which the forms of the four facets
  $F_i without {v}$ vanish and all other forms except $H_T$ are positive; and removing $H_T$ and
  adding $vb(V)_v$ gives a cone over $cal(P)$, by @p2-lem-inverse.

  _They are inverse to each other up to positive factors._ Start with a cone over $cal(P)$.
  The forms of $F_1, ..., F_4$ are linearly independent, since $v$ is simple and the forms of
  the facets through a vertex span the space of the forms that vanish on it. So their common
  kernel is the line of $vb(V)_v$, and $b compose a$ returns the same cone up to a positive
  factor of $vb(V)_v$. In the same way $a compose b$ is the identity up to a positive factor of
  $H_T$.

  _Quotients._ The maps $a$ and $b$ are defined up to a positive factor of the new form,
  respectively of the new vector, and they are compatible with linear maps and with positive factors
  of the other vectors and forms. So they induce mutually inverse bijections between
  $XX(cal(P)) \/ Gamma = Rpr(cal(P))$ and $XX(cal(P)') \/ Gamma' = Rpr(cal(P)')$, where $Gamma'$ is the group $Gamma$ of the type $cal(P)'$. These are
  continuous, because $a$ and $b$ have continuous representatives: for a fixed vertex
  $y in.not T union {v}$,
  $ H_T (vb(x)) = det(vb(V)_(n_1), ..., vb(V)_(n_4), vb(x)) \/ det(vb(V)_(n_1), ..., vb(V)_(n_4), vb(V)_y) $
  depends continuously on the cone over $cal(P)$, and the same formula, with forms in place of
  vectors, gives $vb(V)_v$. The numbers of
  stresses agree by @p1-thm-elem-move.
]

The proof shows more: the spaces $XX(cal(P)) times bb(R)_(> 0)$ and
$XX(cal(P)') times bb(R)_(> 0)$ are isomorphic as
semialgebraic sets, by maps that are regular in both directions and commute with
$"GL"_5(bb(R))$ (@p7-prop-germs (1) with $q = 0$; the factors carry the scales of $H_T$ and of $vb(V)_v$). Removal moves with $q >= 1$ are treated in @p7-sec-local.

#corollary[
  The realization spaces of all members of a flip class have homeomorphic projective
  quotients. In particular, if one member of a flip class is projectively unique, then all are.
] <p7-cor-flip-class>
