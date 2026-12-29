#import "preamble.typ": *

#show: text-layout.with(
  title: [A linking pairing for the stresses \ of a $4$-polytope and its polar],
  plain-title: "A linking pairing for the stresses of a 4-polytope and its polar",
  abstract: [The edges of a convex $4$-polytope $P$, together with the diagonals of a triangulation of its $2$-faces, form a bar framework whose self-stresses are the affine $2$-stresses of $P$; their space $S(P)$ has dimension $g_2 (P)$, and $g_2 (P) = g_2 (P^*)$ for the polar polytope $P^*$. Kalai asked for a natural isomorphism between the spaces of stresses of $P$ and of $P^*$. We define an explicit bilinear pairing between $S(P)$ and $S(P^*)$ with values in the orientation line of the ambient space: a stress of $P$ and a stress of $P^*$ define two $1$-cycles in the boundary $3$-sphere, with coefficients in the second exterior powers of the ambient space and of its dual, and the pairing is their linking number. We prove that it is well defined, symmetric in $P$ and $P^*$, and perfect for every convex $4$-polytope, with no assumption of rationality. So $S(P^*)$ is canonically the dual of $S(P)$, twisted by the orientation line. The proof of perfectness uses two classical theorems on the infinitesimal rigidity of convex $3$-polytopes, which we derive from Cauchy's sign counting lemma. We also describe the pairing under connected sums and under the removal of a simple vertex, give a formula in a Schlegel diagram, and treat the analogue for polygons. The existence of a canonical perfect pairing of this kind was stated by Braden; we do not know whether ours is the same.],
)
#set math.equation(numbering: sec-numbering("(1.1)"))

#v(0.4em)
#outline(depth: 1, indent: 1em)

#include "sections/introduction.typ"
#include "sections/setting.typ"
#include "sections/pairing.typ"
#include "sections/symmetry.typ"
#include "sections/perfectness.typ"
#include "sections/operations.typ"
#include "sections/polygon.typ"
#include "sections/computations.typ"

// appendices: numbered A, B; statements A.1, ..., equations (A.1), ...
#counter(heading).update(0)
#in-appendix.update(true)
#set heading(numbering: "A.1", supplement: [Appendix])
#include "sections/removal.typ"
#include "sections/inputs.typ"

#include "sections/references.typ"
