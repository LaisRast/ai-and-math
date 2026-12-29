#import "parts/4-all-dimensions/notation.typ": *

// the main results have letters, so that they do not disturb the numbering of the parts
#let main-counter = counter("main-results")
#let main-theorem(source, body) = block(width: 100%, above: 1.1em, below: 1.1em)[
  #main-counter.step()*Theorem #context main-counter.display("A")* (#source)*.* #emph(body)
]

#heading(level: 1, numbering: none)[Introduction]

Three-dimensional polytopes are well understood. By Steinitz' theorem they correspond to the $3$-connected planar graphs. Each of them can be realized with rational coordinates, and its realization space is, up to affine maps, a cell whose dimension can be read off from the number of edges. In dimension four all of this fails: there are $4$-polytopes without rational realization, and by the universality theorem of Richter-Gebert [RG96] their realization spaces can be as complicated as arbitrary semialgebraic sets.

This text is about a class of polytopes of every dimension that still behaves like the class of $3$-polytopes. The toric number $g_2$ of a $d$-polytope, for $d = 4$
$ g_2 = f_(0 3) - 3 (f_0 + f_3) + 10 , $
where $f_(0 3)$ counts the pairs of a vertex and a facet that contains it, is never negative [Kal87]. Kalai calls a polytope _elementary_ if $g_2 = 0$. All $3$-polytopes are elementary. For simplicial polytopes of dimension $d >= 4$ the elementary polytopes are the stacked ones, by the equality case of the lower bound theorem. In general the class is much larger: it contains for example all pyramids over $3$-polytopes, and it is closed under polarity. Kalai expected that elementary polytopes share many properties of $3$-polytopes [Kal94]. To describe them was stated as an open problem by Paffenholz and Werner [PW06] and, more generally, by Adiprasito, Burens and Nevo [ABN18].

#heading(level: 2, numbering: none)[Main results]

A _section_ of a $d$-polytope is a set of $d$ vertices such that every $d - 1$ of them lie in a common facet and no facet contains all of them. One can cut a polytope along a section into two smaller ones, and, under a condition on simple vertices, this can be reversed by a _gluing_.

#main-theorem([@p4-thm-classification, @p4-thm-decomposition; for $d = 4$ in Part II])[
  Let $d >= 4$. A $d$-polytope is elementary if and only if it can be obtained by repeated gluing from simplices, iterated pyramids over $3$-polytopes with $4$-connected graph, and iterated pyramids over the hypersimplices $Delta(m, 2)$, $5 <= m <= d + 1$.
]

This generalizes the description of the stacked polytopes. There is also an analogue of the reduction in Steinitz' proof. A _removal move_ removes a simple vertex and takes the convex hull of the others, or it is the polar of this operation.

#main-theorem([@p5-thm-reduction; for $d = 4$ @p2-thm-reduction])[
  Let $d >= 3$. A $d$-polytope is elementary if and only if removal moves transform it into the simplex.
]

The realization spaces are as simple as for $3$-polytopes.

#main-theorem([@p1-thm-elem, @p5-thm-cells, @p5-thm-dense; @p5-thm-full-symmetry for $d >= 4$ and Mani [Man71] for $d = 3$])[
  Let $P$ be an elementary $d$-polytope, $d >= 3$. At every realization of $P$ the incidence equations are independent. Modulo affine maps the realization space of $P$ is diffeomorphic to $bb(R)^lambda$ with $lambda = f_0 + f_(d-1) - 2(d+1)$. The realizations with rational coordinates are dense in it, and there is a realization in which every combinatorial automorphism of $P$ is induced by an isometry.
]

For $d = 3$ all of this is known; it goes back to Steinitz and Mani. Kalai stated three conjectures on elementary polytopes in 1994 [Kal94, Conj. 11 and 12]. Two of them are true and one is false.

#main-theorem([@p4-thm-rational, @p4-thm-colour, @p4-thm-counterexample-all])[
  + Every elementary polytope has a realization with rational coordinates.
  + The graph of every elementary $d$-polytope, $d >= 3$, is $(d + 1)$-colourable.
  + For every $d >= 4$ there is an elementary $d$-polytope whose $2$-faces can be triangulated without new vertices such that the resulting graph is not $(d+1)$-colourable. For $d = 4$ there is an example with $14$ vertices.
]

The second statement uses the four colour theorem. The $f$-vectors of all $4$-polytopes are not known. For elementary $4$-polytopes they are.

#main-theorem([@p6-thm-main; one vector is excluded by a computer])[
  An integer vector $(f_0, f_1, f_2, f_3)$ with $f_0 - f_1 + f_2 - f_3 = 0$ is the $f$-vector of an elementary $4$-polytope if and only if the three numbers
  $ x = 4 f_0 - 10 - f_1 , quad y = 4 f_3 - 10 - f_2 , quad z = 4 f_1 - 7 f_0 - 3 f_3 + 10 $
  are non-negative and the vector is not one of the exceptions listed in @p6-thm-main: those with $z = 1$, certain vectors with $z in {0, 2, 4}$, and four single vectors.
]

The cuts in Theorem A can be made in different ways. How far the pieces are determined is answered for all $4$-polytopes, elementary or not; Part IV contains the version for all dimensions.

#main-theorem([@p3-thm-unique-three, @p3-prop-sharp])[
  Cut a $4$-polytope along sections of which at least one triangle is a $2$-face of the polytope that is cut, and do the same with the pieces, as long as possible. The types of the final pieces and their multiplicities do not depend on the choices. This is false if all sections are allowed.
]

The last two results are about projective uniqueness, that is, about polytopes with only one realization up to projective transformations.

#main-theorem([@p1-thm-seven; with a finite computation])[
  Exactly seven elementary $4$-polytopes are projectively unique.
]

#main-theorem([@p7-thm-intro-unique])[
  Let $P$ be a projectively unique $4$-polytope with $g_2(P) >= 1$. Then no removal move reduces $f_0 + f_3$, neither $P$ nor its polar is a connected sum along a tetrahedron, and the same holds for all polytopes that arise from $P$ by removal moves that keep $f_0 + f_3$. All of these are projectively unique, too.
]

#heading(level: 2, numbering: none)[How the text is organized]

Each part has its own overview, with its results, the ideas of the proofs, what was known before and what is open.

#[
  #set par(justify: false)
  #table(
    columns: (auto, 1fr, auto), align: (left, left, left),
    table.header([part], [content], [uses]),
    [I], [the incidence equations of elementary polytopes are independent; the seven projectively unique ones], [–],
    [II], [the decomposition theorem in dimension $4$], [I],
    [III], [uniqueness of the pieces; polytopes that can only be cut by splitting off a simplex], [I, II],
    [IV], [the decomposition theorem in all dimensions; the conjectures of Kalai], [I, II],
    [V], [realization spaces are cells; symmetric realizations], [I, II, IV],
    [VI], [face numbers], [II, IV],
    [VII], [$4$-polytopes with $g_2 >= 1$: which ones cannot be reduced], [I, II],
  )
]

A reader who wants to see only the decomposition theorem can read @p1-sec-prelim to @p1-sec-elem-main and then Part II. The counterexample in Theorem D (3) can be checked by hand and needs almost nothing from the rest of the text; see @p4-sec-counterexample.

_Computations._ Theorems A to D, F and H are proved without a computer, except that Theorem D (2) uses the four colour theorem. In Theorem E a computer excludes the vector $(12, 38, 38, 12)$, and the proof of Theorem G uses a finite list of Gale diagrams. In Parts VI and VII there are more statements that rest on computations; this is said at each of them. The programs are in the folder `code/`, with one subfolder for each part.

_What was known._ Every quoted result carries its source in its header, and the overviews of the parts describe the earlier work. We know of no earlier proof of Theorems A to H, apart from the cases mentioned, but the literature was searched only with general search engines.
