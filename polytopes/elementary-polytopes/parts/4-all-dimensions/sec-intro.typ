#import "notation.typ": *

= Overview <p4-sec-intro>

Part II describes the elementary $4$-polytopes. In this part we treat all dimensions $d >= 4$. We apply the result to two conjectures of Kalai from 1994 [Kal94], and we study the structure of elementary polytopes further: the uniqueness of the decompositions, facets and vertex figures, operations, and face numbers.

A $d$-polytope is elementary if its toric $g_2$ vanishes (@p4-def-elementary). All $3$-polytopes are elementary. A simplicial polytope of dimension $d >= 4$ is elementary if and only if it is stacked [Kal87]. Pyramids over elementary polytopes are elementary, and so are the _hypersimplices_ $hyp(m)$,
the convex hulls of the sums $vb(e)_i + vb(e)_j$, $1 <= i < j <= m$, of two different standard basis vectors.
Faces, quotients and polars of elementary polytopes are elementary, by theorems of Kalai and Braden (@p4-sec-elementary-faces). Paffenholz and Werner call it an interesting open problem to characterize the elementary polytopes [PW06, §1.1 of the arXiv version], and Adiprasito, Burens and Nevo ask more generally for which $d$-polytopes $g_k$ vanishes [ABN18, Problem 1.1].

== The classification

A _section_ of a $d$-polytope $P$ is a set $Sigma$ of $d$ vertices such that every $d - 1$ of them lie in a common facet and no facet contains all of them. Then $conv Sigma$ is a $(d-1)$-simplex that cuts $P$ into two $d$-polytopes with the common facet $conv Sigma$, and $g_2$ is additive (@p4-prop-additive). For every polytope, elementary or not, the sections are exactly the sets of $d$ vertices that separate the graph (@p4-prop-separators). A $3$-polytope $K$ that is not a tetrahedron has no section if and only if its graph is
$4$-connected.

#theorem(name: [@p4-thm-classification])[
  Let $d >= 4$. The elementary $d$-polytopes without section are exactly
  - the $d$-simplex,
  - the iterated pyramids $pyr^(d - 3)(K)$ over the $3$-polytopes $K$ with $4$-connected graph,
  - the iterated pyramids $pyr^(d - m + 1)(hyp(m))$, $5 <= m <= d + 1$.
] <p4-thm-intro-classification>

So, apart from pyramids, there is only one elementary $d$-polytope other than the simplex that has no section, the hypersimplex $hyp(d + 1)$. The cut along a section can be inverted: two polytopes can be glued along simplex facets, and some of the facets that become adjacent at the $d$ ridges of the common simplex can be united into one. There is one condition on simple vertices for this, the vertex condition (@p4-def-gluing, @p4-thm-gluing).

#theorem(name: [@p4-thm-decomposition])[
  Let $d >= 4$. A $d$-polytope is elementary if and only if it can be obtained from the polytopes in @p4-thm-intro-classification by repeated gluing along simplex facets with the vertex condition.
] <p4-thm-intro-decomposition>

For $d = 4$ these are @p2-cor-classification and @p2-cor-decomposition. The theorem is a recursive answer to the question of Paffenholz and Werner, and for $k = 2$ and $d >= 4$ to that of Adiprasito, Burens and Nevo. For simplicial polytopes it is the theorem of Kalai on stacked polytopes, which we use in the proof. As consequences, every elementary $d$-polytope other than the simplex has a section or its polar has one (@p4-cor-polar), and we obtain versions for polytopes whose $2$-faces are all triangles and for $(d-2)$-simple polytopes (@p4-sec-special-classes).

== Two conjectures of Kalai <p4-sec-intro-kalai>

In [Kal94] Kalai conjectured that every elementary polytope can be realized with rational coordinates, that the graph of every elementary $d$-polytope is $(d+1)$-colourable, and that this is even true for every graph that is obtained by triangulating the $2$-faces without new vertices. For $d = 3$ the first statement follows from Steinitz' theorem, and each of the other two is equivalent to the four colour theorem. We show that for $d >= 4$ the first two statements are true and the third is false.

#theorem(name: [@p4-thm-rational])[
  Every elementary $d$-polytope, $d >= 3$, has a realization with rational coordinates.
] <p4-thm-intro-rational>

#theorem(name: [@p4-thm-colour; depends on the four colour theorem])[
  The graph of every elementary $d$-polytope, $d >= 3$, is $(d + 1)$-colourable. Moreover, the $2$-faces can be triangulated without new vertices such that the graph of all bars is $(d + 1)$-colourable.
] <p4-thm-intro-colour>

#theorem(name: [@p4-thm-counterexample, @p4-thm-counterexample-all])[
  For every $d >= 4$ there are an elementary $d$-polytope and a triangulation of its $2$-faces without new vertices such that the graph of all bars is not $(d + 1)$-colourable. For $d = 4$ there is such a polytope with $14$ vertices.
] <p4-thm-intro-counterexample>

For $d = 4$ the first of these theorems is @p2-thm-rational. The proof of @p4-thm-intro-counterexample for $d = 4$ is short and can be checked by hand: the graph contains two copies of the Moser spindle, which has chromatic number four, and three more vertices that together force a sixth colour. The number of colours needed for the graphs of bars of elementary $d$-polytopes is between $d + 2$ and $2 d$ in the worst case; the upper bound is due to Kalai. In @p4-sec-what-remains we collect some cases in which Kalai's third statement holds.

== Decompositions, facets and face numbers <p4-sec-intro-structure>

The pieces in @p4-thm-intro-decomposition are not unique in general. For a section $Sigma$ let $m(Sigma)$, $0 <= m(Sigma) <= d$, be the number of ridges of the simplex $conv Sigma$ that are not faces of the polytope.

#theorem(name: [@p4-thm-unique, @p4-prop-sharp, @p4-thm-additive])[
  + Let $P$ be a $d$-polytope, $d >= 3$, elementary or not. If one cuts $P$ and then the pieces along sections with $m <= d - 1$ as long as possible, where $m$ is computed in the polytope that is cut, then the multiset of the types of the final pieces does not depend on the choices. This is false for every $d >= 3$ if sections with $m = d$ are allowed.
  + Let $d >= 4$. Every function on the types of elementary $d$-polytopes, with values in an abelian group, that is additive for all cuts along sections is a multiple of $f_0 - d$.
] <p4-thm-intro-unique>

If $P$ and its polar are both cut, the final types are still unique for all $d$-polytopes if only sections with $m <= d - 2$ are used in both, and neither bound can be raised (@p4-thm-two-sided). For cuts of $P$ alone with $m = 0$ the uniqueness is due to Nevo, Pineda-Villavicencio, Ugon and Yost [NPUY20]. For $d = 4$ both uniqueness statements are proved in Part III, @p3-sec-uniqueness. In @p4-sec-facets we ask which elementary $(d-1)$-polytopes are facets of elementary $d$-polytopes.

#theorem(name: [@p4-thm-facets, @p4-prop-cube-dodecahedron, @p4-thm-exceptional])[
  Let $d >= 4$, and let $F$ be an elementary $(d-1)$-polytope. There is an elementary $d$-polytope with a facet $F$ that is not the pyramid over $F$ if and only if $F$ has a facet that is a simplex, or a section with at least two vertices of $F$ strictly on each side. For example, the only elementary $4$-polytope with a cube, or with a dodecahedron, as a facet is the pyramid over it.
] <p4-thm-intro-facets>

We also show that a section of a facet extends to a section of the elementary polytope if its elements are pairwise adjacent (@p4-conj-extend). In @p4-sec-operations we determine which products, free sums and wedges are elementary, and we construct for every $d >= 4$ infinitely many self-dual elementary $d$-polytopes that are $2$-simple, $2$-simplicial and not pyramids (@p4-thm-self-dual-infinite). For $d = 4$ infinitely many elementary $2$-simple and $2$-simplicial polytopes were found by Paffenholz and Werner [PW06], who also announced such families for $d >= 5$, and infinitely many self-dual ones by Novik and Zheng [NZ24]. We use their merging operation, in particular the merge of a polytope and its polar. In @p4-sec-face-numbers we derive from the decomposition theorem that the toric $g$-polynomial of an elementary polytope has degree at most $1$, which is known, and
linear relations between the face numbers. They determine the pairs that occur as numbers of vertices and facets.

#theorem(name: [@p4-thm-pairs])[
  Let $d >= 3$. There is an elementary $d$-polytope with $n$ vertices and $f$ facets if and only if $n, f >= d + 1$, $f <= (d - 1) n - (d + 1)(d - 2)$ and $n <= (d - 1) f - (d + 1)(d - 2)$.
] <p4-thm-intro-pairs>

*What was known.* Known before are the results quoted above with their sources; every quoted statement is marked with its source where it is stated. For the other theorems of this part we know of no earlier proof. This rests on a few searches in general search engines. MathSciNet and zbMATH were not searched.

== The idea of the proof of the classification

We use induction on $d$, starting from $d = 4$, which is @p2-cor-classification. Let $P$ be an elementary $d$-polytope without section, $d >= 5$. Its facets are elementary, but they may have sections, so the induction hypothesis does not describe them directly. The proof has four steps.

+ _Bending (@p4-sec-bending)._ Suppose that a facet $F$ has a section $Sigma$. We show that one can move the vertices of $P$ slightly such that $F$ breaks into two facets along $Sigma$, and all other facets keep their vertices. This uses the main result of Part I: the incidence equations of an elementary polytope are independent. The new polytope is again elementary and has no section. So after finitely many steps no facet has a section, and then the facets are known by induction: they are simplices, pyramids or copies of $hyp(d)$.
+ _A facet that is a pyramid but not a simplex (@p4-sec-pyramid-facets)._ Let $e$ be its apex. We decompose the vertex figure $P \/ e$ along sections, find that it has none, and compare in a count of dimensions the velocity fields on the neighbours of $e$ with those on all vertices except $e$. The result is that every vertex is adjacent to $e$, and that $P$ is a pyramid.
+ _All facets are simplices or copies of $hyp(d)$ (@p4-sec-hypersimplex-facets)._ Here the facets fit together in only one way, and $P = hyp(d + 1)$.
+ _Back (@p4-lem-back-step)._ The bendings are undone. A bending of a polytope without section is never $hyp(d + 1)$, and if it is a pyramid, then so is the polytope.

An important tool in the first three steps is @p4-thm-cliques: in an elementary $d$-polytope any $d$ vertices that lie pairwise in common $2$-faces or edges form a section or lie in a facet. It rests on the independence of the bars.

== What is used from the other parts, and organization

From Part I we use the independence of the incidence equations (@p4-thm-incidence) and the basic facts on $g_2$ collected in @p4-sec-prelim. From Part II we use the classification for $d = 4$, @p2-cor-classification, as the start of the induction, and a lemma on $3$-polytopes, @p2-lem-rooted, in @p4-sec-uniqueness. In @p4-sec-extends we say how the definitions and statements of this part extend those of Part II. The proof of the classification in Part II also bends facets, but its other steps are different; the steps given here need $d >= 5$. Parts III, V and VI are mentioned in remarks only, and no proof uses them.

@p4-sec-sections and @p4-sec-gluing treat sections, cuts and gluings. @p4-sec-cliques contains the tools from rigidity and defines the set $BB_d$ of the building blocks. @p4-sec-bending, @p4-sec-pyramid-facets and @p4-sec-hypersimplex-facets contain the steps of the proof, and @p4-sec-classification the theorems and consequences. @p4-sec-kalai and @p4-sec-counterexample are about the conjectures of Kalai, and @p4-sec-uniqueness to @p4-sec-face-numbers about the further structure; these sections can be read independently of the conjectures. A reader who is interested only in the counterexample in dimension $4$ can read @p4-sec-rigidity and then @p4-sec-the-example. No theorem of this part rests on a computation, apart from the four colour theorem in @p4-thm-colour. In @p4-sec-checks we describe which statements were tested by programs.

*What is open.* We do not know how many colours are needed in the worst case for a triangulation of the $2$-faces (@p4-q-chi), nor the smallest counterexample to the third statement of Kalai (@p4-q-smallest). The question of Adiprasito, Burens and Nevo is open for $k >= 3$. Which triples $(f_0, f_1, f_3)$ occur for elementary $4$-polytopes is determined in Part VI.

#figure(
  table(
    columns: 3, align: left, inset: (x: 6pt, y: 3.4pt),
    [notation], [meaning], [where],
    [$cl(X)$, $P \/ Theta$], [smallest face containing $X$; quotient], [@p4-sec-faces],
    [$N(v)$, $N[v]$, $W^2_v$, $W^2_U$], [neighbours; with $v$; vertices related to $v$, to an element of $U$], [@p4-sec-faces, @p4-sec-rigidity],
    [$Fw$, $rho(x y)$, $vb(mu)$], [framework of Kalai; row of the rigidity matrix; velocity field], [@p4-sec-rigidity],
    [$hyp(m)$, $T_i$, $O_i$], [hypersimplex and its facets], [@p4-sec-hypersimplex],
    [$Sigma$, $Q_1$, $Q_2$], [section; its pieces], [@p4-sec-sections],
    [$M(Sigma)$, $m(Sigma)$], [ridges of $conv Sigma$ that are not faces; their number; also $M$, $m$], [@p4-sec-sections, @p4-sec-uniqueness],
    [$Gamma(Q_1, T_1, Q_2, T_2, beta, M)$], [gluing], [@p4-def-gluing],
    [$BB_d$, $K$, $E * B$], [building blocks; $3$-polytope without section; iterated pyramid with the set $E$ of apexes], [@p4-def-blocks],
    [$F$, $F'$, $F''$, $Ph$], [facet, its two parts, bent polytope], [@p4-sec-bending],
    [$Qb$, $Fw_N$, $Vel$, $Vel^+$], [final piece of $P \/ e$; bars and velocity fields on $N(e)$ and on all vertices but $e$], [@p4-sec-pyramid-facets],
    [$Tr$, $Gr(P, Tr)$], [triangulation; graph of the bars], [@p4-sec-colouring],
    [$DD$], [decomposition], [@p4-sec-uniqueness],
    [$g_1^j$, $phi_k (n, d)$], [sum of $g_1$ over the $j$-faces; numbers of $k$-faces of stacked polytopes], [@p4-sec-relations],
  ),
  caption: [Notation used in several sections.],
) <p4-tab-notation>
