#import "notation.typ": *

= Overview <p5-sec-intro>

== The model: dimension three

For a $3$-polytope $P$ with $e$ edges the realization space $RR(P)$ is as simple as possible. A theorem that goes back to Steinitz [SR34] says that $RR(P)$ modulo affine maps is a cell of dimension $e - 6$; a proof is in Richter-Gebert's book [RG96, Thm 13.3.3]. In dimension four nothing like this holds: by the universality theorem of [RG96] the realization spaces of $4$-polytopes can have the homotopy type of any finite simplicial complex. By Part I the realization space of an elementary polytope is at least a smooth manifold (@p1-thm-elem). In this part we determine the topology: Steinitz' theorem extends to the elementary polytopes of all dimensions.

A _cell_ of dimension $n$ is a space that is diffeomorphic to $bb(R)^n$, or homeomorphic to it where no smooth structure is given. For a $d$-polytope $P$ put
$ lambda(P) = f_0 (P) + f_(d - 1)(P) - 2 (d + 1) . $ <p5-eq-lambda>
So $lambda(P) >= 0$, with equality only for the simplex, and $lambda(P) = e - 6$ for $d = 3$ by Euler's formula. Let $j(P)$ be the number of join factors of $P$ (@p5-sec-joins). For an elementary polytope it is $d + 1$ if $P$ is a simplex, and otherwise it is one more than the number of apexes; so $j(P) = 1$ if $P$ is not a pyramid.

== Results

_Realization spaces._ Let $P$ be an elementary $d$-polytope, $d >= 3$. Modulo affine maps $RR(P)$ is a cell of dimension $lambda(P)$, and modulo projective transformations it is a cell of dimension $lambda(P) - d - 1 + j(P)$ (@p5-thm-cells). So up to reflections $P$ has only one isotopy class of realizations (@p5-cor-isotopy).

_Gluings._ The proof goes through a statement for all polytopes, elementary or not. Let a section $Sigma$ cut the $d$-polytope $P$ into the pieces $Q_1$ and $Q_2$. Then $Rpr(P)$ is the product of $Rpr(Q_1)$, $Rpr(Q_2)$ and a cell, whose dimension is determined by $d$, the number $m(Sigma)$ of the ridges of $conv Sigma$ that are not faces of $P$, and the numbers of join factors (@p5-thm-product). For $m(Sigma) = 0$ this is a statement on connected sums along a simplex. It rests on a normal form for the gluings of two given realizations (@p5-thm-normal-form).

_Removal moves._ A $d$-polytope is elementary if and only if removal moves transform it into the simplex (@p5-thm-reduction). For $d = 3$ these are the operations of Steinitz' proof, and for $d = 4$ this is @p2-thm-reduction. So Steinitz' method extends exactly to the elementary polytopes. As a consequence the realizations with rational coordinates are dense in $RR(P)$ (@p5-thm-dense). Moreover elementary polytopes of all dimensions are flag-peelable (@p5-thm-peelable).

_Symmetric realizations._ By a theorem of Mani [Man71] every $3$-polytope has a realization in which every combinatorial automorphism is induced by an isometry. For $d = 4$ this is false in general, by an example of Bokowski, Ewald and Kleinschmidt [BEK84]. For elementary polytopes it is true in all dimensions (@p5-thm-full-symmetry).
For stacked polytopes, and for all elementary polytopes whose $2$-faces are triangles, this follows quickly from an equivariant version of the gluing (@p5-thm-equivariant), because no two of the simplices along which one cuts cross each other. In general they do cross, and we show that there is still an invariant way to make the polytope smaller (@p5-thm-symmetry-reduction). The proof also restricts the groups that occur (@p5-thm-symmetry-groups): _the automorphism group of the face lattice of an elementary $4$-polytope is isomorphic to a subgroup of $S_5$ or to a finite subgroup of $O(3)$._

== Ideas of the proofs

A realization is studied through the cone over it in $bb(R)^(d + 1)$, given by vectors $vb(V)_x$ for the vertices and linear forms $H_F$ for the facets. This makes vertices and facets symmetric, and it replaces projective transformations by linear maps and positive factors.
Let $P$ be cut along $Sigma = {n_1, ..., n_d}$ into $Q_1$ and $Q_2$. For a fixed cone over $Q_1$ the position of the cone over $Q_2$, within its class, is described by $d$ numbers $c_1, ..., c_d$, one for each ridge of $conv Sigma$. The main point is that convexity
of the union splits into $d$ independent conditions: $c_i = 0$ if the ridge opposite to $n_i$ is not a face of $P$, and $c_i > 0$ if it is a face. So the set of the gluings is a product with $pos^(d - m)$. The positive factors act on this product by translations, and this gives the product theorem. The theorem on cells follows with the classification, the case of $3$-polytopes, and an explicit reduction of the hypersimplices $hyp(m)$.

For the reduction by removal moves we use that a removal move of a piece away from the common simplex is a removal move of the whole polytope, together with the version of Steinitz' lemma for $3$-polytopes in which a given triangle is never touched (@p2-lem-rooted).

== What is used, and what was known

From Part I we use the description of cones and joins and the independence of the incidence equations, from Part II two lemmas on $3$-polytopes (@p2-lem-rooted, @p2-lem-peel-count), and from Part IV sections and gluings, the classification (@p4-thm-classification, @p4-thm-decomposition) and the results on crossing sections. The theorem on symmetric realizations also uses the theorem that polars of elementary polytopes are elementary (@p4-thm-polar) and the theorem of Koebe, Andreev and Thurston on $3$-polytopes with edges tangent to a sphere. @p5-sec-gluing, @p5-prop-affine and @p5-sec-symmetric hold for all polytopes and do not depend on the classification.

For $d = 3$ @p5-thm-cells is the theorem quoted above. For stacked polytopes it should also be regarded as known: Adiprasito and Padrol call their realization spaces trivial [AP14], without giving a proof, and for the stacking over one facet the product with a cell is elementary. A related result on stacking operations is in [AKN19]. For connected sums, Richter-Gebert shows that realizations of the summands with projectively equivalent facets can be glued after a projective transformation, and he observes that every realization of the sum can be cut if the common facet is necessarily flat; the shapes of this facet are then those that are possible in both summands [RG96, Section 3.2]. He gives no product formula. For a simplex there is only one shape up to projective maps; what @p5-thm-product adds are the ridges that are not faces, and the fibre. That simplices are essential is shown by the polytope of [BEK84]: it is a connected sum of two $4$-polytopes along an octahedron, and its realization space is not connected [RG96, Example 3.4.1]; there the six vertices of the octahedron cannot lie in a common hyperplane. (The numbers in [RG96] are those of the electronic version of the author.)

We found no source for @p5-thm-product, for @p5-thm-cells in the other cases with $d >= 4$, for @p5-thm-reduction, or for @p5-thm-full-symmetry. This rests on a few searches with general search engines; MathSciNet and zbMATH were not searched, and for stacked polytopes @p5-thm-full-symmetry may be known to experts.

Two questions remain open. Which polytopes other than the elementary ones have a cell as realization space modulo affine maps? The product of two triangles is an example (@p5-ex-two-triangles). And is there an elementary polytope for which the third case of @p5-thm-symmetry-reduction is needed?
