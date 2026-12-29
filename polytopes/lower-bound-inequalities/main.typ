#import "preamble.typ": *

#show: text-layout.with(
  title: [The lower bound inequalities \ for general convex polytopes],
  plain-title: "The lower bound inequalities for general convex polytopes",
  abstract: [The lower bound theorem says that a simplicial $d$-polytope with $n$ vertices has at least as many $k$-faces as a stacked $d$-polytope with $n$ vertices. This is false for general polytopes. In 1994 Kalai conjectured
    that it becomes true for all polytopes if one adds to the number of $k$-faces a correction term, the sum of the numbers $f_0(F) - dim F - 1$ over all proper faces $F$ of dimension $k$ and $k + 1$, and that equality characterizes the elementary polytopes,
    those with $g_2 = 0$. We prove both statements for all convex polytopes; for the equality case we need $d >= 4$ and $k >= 1$, and then equality for a single $k$ suffices. Kalai's conjecture also includes abstract polytopes, which we do not treat. For facets the inequality is a statement on the number of incidences between vertices and facets:
    $f_(0,d-1) >= (d - 1)(f_0 + f_(d-1)) - (d + 1)(d - 2)$. We also treat a version of the generalized lower bound inequalities for general polytopes, which Kalai conjectured in the same paper. The proof restricts the combinatorial intersection cohomology of the
    face fan to a generic linear subspace and counts dimensions; its main input is the hard Lefschetz theorem of Karu.],
)

#outline(depth: 1, indent: 1em)

#include "sections/introduction.typ"
#include "sections/preliminaries.typ"
#include "sections/sheaf.typ"
#include "sections/inequalities.typ"
#include "sections/equality.typ"
#include "sections/g2.typ"
#include "sections/limits.typ"
#include "sections/computations.typ"
#include "sections/references.typ"
