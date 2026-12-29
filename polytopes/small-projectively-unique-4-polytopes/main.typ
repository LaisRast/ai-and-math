#import "preamble.typ": *

#show: text-layout.with(
  title: [Small projectively unique $4$-polytopes],
  plain-title: "Small projectively unique 4-polytopes",
  abstract: [A polytope is projectively unique if all polytopes with the same face lattice are its images under projective transformations. We construct a projectively unique $4$-polytope with $21$ vertices and $24$ facets. It has a symmetry of order $6$, short coordinates and a short proof of uniqueness. By cutting off vertices we then obtain a projectively unique $4$-polytope with $29 + n$ vertices and $29 + n$ facets for every $n >= 0$. Each cutting hyperplane is determined by the polytope before, so uniqueness is inherited, and the cuts can be repeated forever. That there are infinitely many projectively unique $4$-polytopes, and that Shephard's list of eleven is not complete, was shown first in a recent preprint of Aran S. Ziegler. Our examples are much smaller. A computer is used only for the signs of $113$ explicit numbers.],
)

#include "sections/introduction.typ"
#include "sections/polytope.typ"
#include "sections/uniqueness.typ"
#include "sections/cut.typ"
#include "sections/start.typ"
#include "sections/appendix.typ"
#include "sections/references.typ"
