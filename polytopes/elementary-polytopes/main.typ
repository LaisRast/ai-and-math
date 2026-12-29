#import "preamble.typ": *

#show: text-layout.with(
  title: [Elementary polytopes],
  plain-title: "Elementary polytopes",
  abstract: [
    A $d$-polytope is called elementary if its toric number $g_2$ is zero. All $3$-polytopes are elementary, and a simplicial polytope of dimension at least four is elementary if and only if it is stacked. We show that elementary polytopes of every dimension behave in many ways like $3$-polytopes. They are exactly the polytopes that can be glued along simplices from three kinds of building blocks: simplices, iterated pyramids over $3$-polytopes, and iterated pyramids over hypersimplices $Delta(m, 2)$; and they are exactly the polytopes that can be reduced to the simplex by removing simple vertices and simplex facets, as in Steinitz' proof. Their realization spaces modulo affine maps are cells of the expected dimension. Two conjectures of Kalai from 1994 follow: elementary polytopes have rational realizations, and, by the four colour theorem, their graphs are $(d+1)$-colourable. A stronger statement of his on the triangulations of the $2$-faces is false; we give a counterexample with $14$ vertices. We determine the #box[$f$-vectors] of the elementary $4$-polytopes and the seven elementary $4$-polytopes that are projectively unique, and we study how far the building blocks are determined by the polytope and what is left when the reduction is applied to $4$-polytopes with $g_2 >= 1$.
  ],
)
#set math.equation(numbering: sec-numbering("(1.1)"))
#show figure.where(kind: "thm"): it => block(
  width: 100%, above: 1.1em, below: 1.1em, breakable: true,
  align(left, {
    let number = [*#it.supplement #context it.counter.display(it.numbering)*]
    if it.body.func() == metadata {
      block(sticky: true, below: 0.62em, number + it.body.value.head)
      it.body.value.text
    } else { number + it.body }
  }),
)

#v(0.4em)
#[
  #show outline.entry: it => if it.element.numbering == none { block(above: 1.1em, below: 0.65em, strong(it)) } else { it }
  #outline(depth: 1, indent: 1em)
]

#include "introduction.typ"

#include "parts/1-smooth-realization-spaces/part.typ"
#include "parts/2-decomposition-in-dimension-4/part.typ"
#include "parts/3-uniqueness-and-section-prime-polytopes/part.typ"
#include "parts/4-all-dimensions/part.typ"
#include "parts/5-realization-spaces-are-cells/part.typ"
#include "parts/6-face-numbers/part.typ"
#include "parts/7-prime-decomposition/part.typ"
#include "references.typ"
