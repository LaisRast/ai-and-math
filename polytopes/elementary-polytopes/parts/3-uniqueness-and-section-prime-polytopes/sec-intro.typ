#import "notation.typ": *

= Overview <p3-sec-intro>

Part II shows that a $4$-polytope is elementary if and only if it is obtained by gluing from simplices, pyramids over $3$-polytopes without triangular section, and copies of the hypersimplex $hyp$ (@p2-cor-decomposition). In this part we ask how unique the decompositions are, which polytopes can only be cut by splitting off a simplex, how many moves without
progress a reduction to the simplex can need, and how one can see locally where a section is. The terms are those of Part II; @p3-sec-prelim recalls the most important ones. We repeat only that a section $Sigma$ is a set of four vertices of which every three lie in a common facet and the four in none, that $m$ is the number of its triangles that are not $2$-faces, and that the
level is $lev(P) = f_0 + f_3 - 10$.

*Uniqueness.* The pieces in the decomposition theorem are in general not determined by $P$. The following theorem holds for all $4$-polytopes, elementary or not.

#theorem(name: [@p3-thm-unique-three, @p3-thm-unique-two, @p3-prop-sharp])[
  Let $P$ be a $4$-polytope.
  + If $P$ is cut repeatedly along sections with $m <= 3$ until no piece has such a section, the multiset of the types of the final pieces does not depend on the choices. For $m <= 4$ this is false.
  + If $P$ and $P^*$ are cut repeatedly along sections with $m <= 2$ until this is impossible, the multiset of the types of the final pieces does not depend on the choices. This is false if $m = 3$ is allowed for $P$ or for $P^*$.
] <p3-thm-intro-unique>

The proof uses that two sections can cross only at the two diagonals of a quadrilateral in a common $2$-face (@p2-lem-crossing-sections). The set of the sections that no other section crosses is canonical, and with it a first part of every decomposition (@p3-thm-canonical). For the family of all sections with $m = 0$, or with $m <= 1$, this gives a description of the realization space that depends on no choice (@p3-prop-real-family).
Part IV proves the analogous theorem in all dimensions.

*Section-prime polytopes.* A type is _section-prime_ if every section of $P$ and of $P^*$ has a simplex as a piece. Among the pyramids there are infinitely many examples. In @p3-sec-section-prime we study the pyramids over a $3$-polytope $L$ in which a set $D$ of base vertices of degree $3$
is pushed towards the apex.

#theorem(name: [@p3-thm-pushed, @p3-thm-pushed-polar, @p3-thm-pushed-families, @p3-cor-section-prime-levels])[
  Under a condition on the faces of $L$ at $D$, the pushed pyramids $P(L, D)$ are elementary, and their polars are again pushed pyramids. If $L$ is a simple $3$-polytope whose polar has a $4$-connected graph, then $P(L, D)$ is section-prime and not a pyramid for every
  non-empty set $D$ of vertices of $L$. There are section-prime elementary $4$-polytopes that are not pyramids at every level $lev >= 7$.
] <p3-thm-intro-pushed>

*Cuts that lower the level.* Cutting off a simplex along a section with $m = 4$ is the inverse of a gluing that does not change the level; these sections are said to be of flip kind. The decomposition is still possible without them, if cuts of the polar are allowed.

#theorem(name: [@p3-thm-smaller-level])[
  Every elementary $4$-polytope is obtained from simplices, pyramids over section-irreducible $3$-polytopes, $hyp$ and $hyp^*$ by polarity and by gluings in which both pieces have smaller level than the result.
] <p3-thm-intro-level>

*The number of flips.* Every elementary $4$-polytope is reduced to the simplex by removal moves (@p2-thm-reduction). Some of them are flips, which trade a vertex for a facet and make no progress in the level.

#theorem(name: [@p3-thm-flips])[
  There is no number $N$ such that every elementary $4$-polytope other than the simplex has a removal move that is not a flip after at most $N$ flips.
] <p3-thm-intro-flips>

The examples are pyramids over $3$-polytopes whose medial graph is an arrangement of three families of curves on the cube.

*Local criteria.* @p3-sec-local contains criteria that say where a section of an elementary polytope is: at an edge whose ends have stars of a special form (@p3-thm-kalai-type),
and at two related vertices such that the facets around them have triangulations that are
stacked (@p3-thm-two-stars). They compare the stars of two vertices; the method is related to Kalai's direct proof that a simplicial polytope with $g_2 = 0$ is stacked [Kal87, §9]. They do not use the classification.

*Dependence.* @p3-sec-uniqueness uses from Part II the cut and gluing theorems and the lemmas on crossing sections, and no classification; only its last subsection is about elementary polytopes. @p3-sec-local uses the rigidity theorem @p1-thm-rigid and the results of @p2-sec-sections. @p3-sec-hypersimplex uses the classification. @p3-sec-section-prime and @p3-sec-flips use the facts on pyramids in @p2-sec-pyramids.
@p3-sec-other treats cuts by hyperplanes whose slices are not tetrahedra, the $g_2$ of standard
constructions, and open questions. The sections after @p3-sec-prelim are largely independent of each other.

*Proved, computed, conjectured.* Theorems, propositions, lemmas and corollaries are proved. The only one that uses a computation is @p3-cor-nineteen, and its header says so. Results of programs are in the environments called Computation, and no proof uses them otherwise. Many of them are statements on the complete lists of the elementary types of low level, up to level $9$ to $13$
(@p3-tab-levels). There is one conjecture, that pyramids, pushed pyramids and a finite list contain all section-prime types (@p3-conj-section-prime); it holds up to level $13$ by computer.

*What was known.* The decomposition along sections with $m = 0$ is known to be unique in all dimensions [NPUY20, §3]. For $m > 0$ we found no earlier result in a few web searches. For simplicial polytopes the missing
tetrahedra give the unique decomposition of the elementary polytopes into simplices [Bar73, Kal87]; the equality case of
the lower bound theorem in the form of Nevo and Novinsky [NN11] is used in @p3-sec-local. The steps in the construction of the pushed pyramids are the pseudo-stackings of Paffenholz and Werner [PW06, Wer09], and one member of the family is their polytope $P_(11)$. A related merging operation is due to Novik and Zheng [NZ24].

*What is open.* Are all section-prime types known (@p3-conj-section-prime)? Is there a bound, in terms of $f_0 + f_3$, for the number of flips in @p3-thm-intro-flips? Is every elementary type reduced to the simplex by five kinds of moves (@p3-que-kinds)? Is the number of missing triangles in no facet bounded by a function of $g_2$ (@p3-que-missing-triangles)?
