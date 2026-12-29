#import "preamble.typ": *

#show: text-layout.with(
  title: [Projectively unique order polytopes \ of posets with large antichains],
  plain-title: "Projectively unique order polytopes of posets with large antichains",
  abstract: [Bogart, Gouveia and Torres conjectured that the order polytope of a poset with an antichain of size three is never projectively unique. We show that the order polytope of every poset whose Hasse diagram is a cycle with at least two minimal elements (a _cycle poset_) is projectively unique. This family contains posets with arbitrarily large antichains, and the conjecture fails for posets with $d$ elements for every $d >= 6$. The proof determines a Gale diagram of the facets from the positive circuits prescribed by the vertices. It extends to posets obtained by attaching chains to the extremal elements. For the order polytopes of cycle posets the number of unknowns minus the number of incidence equations is at most the dimension of the projective group; it is strictly smaller except when the poset has two minimal elements and two opposite chains of the cycle have length one, and the difference is unbounded in the family. A computer census of all posets with at most seven elements shows that six elements is the smallest size of a counterexample, and that there are counterexamples with seven elements that are not covered by our theorems.],
)

#v(0.4em)
#outline(depth: 1, indent: 1em)

#include "sections/introduction.typ"
#include "sections/preliminaries.typ"
#include "sections/cycle-posets.typ"
#include "sections/gale-diagrams.typ"
#include "sections/proof.typ"
#include "sections/natural-guess.typ"
#include "sections/chains.typ"
#include "sections/census.typ"
#include "sections/references.typ"
