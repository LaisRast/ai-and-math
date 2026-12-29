#import "preamble.typ": *

#show: formula-rules
#show: text-layout.with(
  title: [Elliptic realizations of hypersimplices \ and the dimension of their realization spaces],
  plain-title: "Elliptic realizations of hypersimplices and the dimension of their realization spaces",
  abstract: [The natural guess for the dimension of the realization space of a polytope is
    the number of unknowns minus the number of vertex–facet incidences. For the hypersimplex
    $Delta(n,k)$, an $(n-1)$-polytope, with $3 <= k <= n-3$ and $n >= 8$ it is smaller than the
    dimension of the projective group. Grande, Padrol and Sanyal bounded the dimension of the
    realization space modulo projective transformations by $binom(n-1,2)$. We show that at
    the standard hypersimplex this dimension is exactly $n + 1$, for all $3 <= k <= n-3$. The
    lower bound comes from an explicit family of realizations built from the Weierstrass
    $sigma$-function, whose matrices have vanishing principal $k$-minors by a determinant
    formula of Frobenius. The upper bound comes from a cone of second-order conditions on
    closed $2$-cochains, whose dimension we determine by an elementary argument with Möbius
    transformations; the directions of the family form its unique component of maximal
    dimension, by an identity of Frobenius and Stickelberger. At generic points of the family
    the realization space is a smooth manifold of dimension $n^2 + n$, with
    $binom(n,k) - n(n-3)$ independent incidence stresses; the proof reduces all $(n,k)$ to one
    exact rank computation for $Delta(6,3)$.],
)

#include "sections/introduction.typ"
#include "sections/preliminaries.typ"
#include "sections/matrix-model.typ"
#include "sections/family.typ"
#include "sections/second-order.typ"
#include "sections/cone.typ"
#include "sections/small-n.typ"
#include "sections/generic-points.typ"
#include "sections/references.typ"
