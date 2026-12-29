#import "notation.typ": *

= Overview <p2-sec-intro>

The elementary $4$-polytopes, those with $g_2(P) = f_(03) - 3(f_0 + f_3) + 10 = 0$, contain the stacked polytopes and all pyramids over $3$-polytopes, and the class is closed under polarity. Paffenholz and Werner call it
"an interesting open problem to characterise all elementary polytopes" [PW06, §1.1]. In this part we give a characterization in dimension $4$. It is a
decomposition theorem, which generalizes the description of the stacked polytopes.

*Sections and gluings.* A _section_ of a $4$-polytope $P$ is a set $Sigma$ of four vertices of which every three lie
in a common facet and the four in none (@p2-def-section). The hyperplane of a section meets
$P$ in the tetrahedron $conv Sigma$ and cuts $P$ into two $4$-polytopes $Q_1$, $Q_2$, the
_pieces_, and $g_2(P) = g_2(Q_1) + g_2(Q_2)$ (@p2-prop-cut). So the pieces of an
elementary polytope are elementary. The inverse operation is a gluing. Let $Q_1$, $Q_2$ be $4$-polytopes with tetrahedral facets $T_1$, $T_2$, let
$beta$ be a bijection between the vertices of $T_1$ and $T_2$, and $M$ a set of triangles of
$T_1$. The _formal gluing_ identifies the vertices of $T_1$ and $T_2$ by $beta$, deletes
$T_1$ and $T_2$, and unites the two facets adjacent to $T_1$ and $T_2$ at each triangle of
$M$ (@p2-def-gluing). For $M = emptyset$ this is the connected sum.

*The main results.* We describe them here in words; the exact statements are in the sections.

- _The gluing theorem_ (@p2-thm-gluing). The formal gluing is a $4$-polytope with the given section if and only if it satisfies the _vertex condition_: no vertex $p$ of $T_1$ has all three
  triangles through $p$ in $M$ and is simple in $Q_1$ while $beta(p)$ is simple in $Q_2$. The two pieces can then be prescribed up to projective transformations.
- _The classification of the elementary $4$-polytopes without section_ (@p2-cor-classification). They are the simplex, the pyramids over the $3$-polytopes $K$ without triangular section, and the hypersimplex $hyp$. A _triangular section_ of $K$ is a set of three vertices of which every two lie in a common face and the three in
  none; for simplicial $K$ it is a separating triangle. The _hypersimplex_ $hyp$ is the convex hull of the ten points $vb(e)_i + vb(e)_j$, $1 <= i < j <= 5$. It has
  five tetrahedral and five octahedral facets.
- _The decomposition theorem_ (@p2-cor-decomposition). So a $4$-polytope is elementary if and only if it is obtained from these three kinds of building blocks by repeated formal gluing with the vertex condition. The pyramids are an infinite class of building blocks, which cannot be avoided. For polytopes all of whose $2$-faces are triangles there is a version within the class (@p2-cor-two-simplicial).
- _Sections exist_ (@p2-cor-S). Every elementary $4$-polytope other than the simplex has a section, or its polar has one.
- _Light elements and moves_ (@p2-thm-four-light, @p2-thm-reduction, @p2-cor-generation). A _light element_ is a simple vertex or a tetrahedral facet. Every elementary $4$-polytope other than the simplex has at least four of them. A $4$-polytope is elementary if and only if removal moves (@p1-thm-elem-move) reduce it to the simplex; no splitting of connected sums is needed. This is a $4$-dimensional analogue of the reduction in Steinitz' theorem.
- _Peeling and rational realizations_ (@p2-thm-peelable, @p2-thm-rational). Every elementary type is flag-peelable in the sense of @p1-sec-peel, and its realizations with rational vertices are dense in the realization space.
- _Realization spaces_ (@p2-thm-real). The realization space of a gluing is an open subset of the set that is defined, in the fibre product of the realization spaces of the pieces over the positions of the common tetrahedron, by one equation for each triangle in $M$. For elementary polytopes these equations are independent.

*Idea of the proof of the classification.* By @p1-thm-rigid a framework of Kalai of an elementary $4$-polytope, that is, its edges and the diagonals of a triangulation of its $2$-faces, has
$4 f_0 - 10$ bars, and their rows in the rigidity matrix are linearly independent. For simplicial $P$ Kalai
uses that the stars of vertices, and the unions of the stars along a path, are rigid [Kal87, §9]. For general $P$ the stars, taken with facets, are not rigid, and it matters whether the facets can be cut along triangles.
Let $P$ have no section and be not a pyramid. _First step_ (@p2-sec-bending). If a facet has a triangular section, a small motion of the vertices _bends_ it along the triangle into two facets. Such a motion exists because the incidence equations of an elementary polytope are independent, the main theorem of Part I, and the new polytope
is again elementary and without section. So we may assume that no facet has a triangular section; for a bending of a polytope without section is never $hyp$, and it is a pyramid only if the polytope is one. Now we count the bars in the facets at the two ends of an edge $u v$. If more than three facets contain $u v$, there are more common bars than
there is place for. So every edge lies in exactly three facets, and this gives $f_3(P) <= f_0(P)$. _Second step_ (@p2-sec-decomposition-thm). In the polar $Q$ of $P$ all $2$-faces are triangles, and $Q$ has at most as many vertices as $P$ and has a section. We cut from $Q$ a smallest possible piece that is not a simplex and cut off its simple vertices. The rest is a
building block by induction. It has tetrahedral facets, but $Q$ has none, so they must be covered by simplices; this is possible only if the rest is a simplex and each of its five facets is covered. Then $P$ is $hyp$.

*What is used from Part I.* The independence of the incidence equations of elementary polytopes (@p1-prop-elem-cone) is used for the bendings and for the realization spaces, the rigidity of the frameworks of Kalai (@p1-thm-rigid) in all arguments with bars, and the removal moves (@p1-thm-elem-move) from @p2-sec-moves on. Flag-peelability is defined in @p1-sec-peel.

*What is proved and what is computed.* Statements called Theorem, Proposition,
Lemma or Corollary are proved here, except those with a source in the header and no proof, which are quoted, and @p2-cor-ws-computed, which rests on computations and says so. Results of
programs are stated in environments called Computation. No computation is used in the proof of any theorem of this part. The programs are in the folder `code/part-2/`; its file `README.md` says for every program which statement it checks.

*What was known.* For simplicial polytopes, $g_2 = 0$ means stacked, and the missing
tetrahedra give the unique decomposition into simplices [Bar73, Kal87]; compare also [NN11].
Adiprasito, Burens and Nevo [ABN18] prove that missing triangles of polytopes with $g_2 = 0$
lie in facets and split polytopes along missing simplices. They ask for a characterization of the $2$-simplicial $4$-polytopes with $g_2 = 0$ and call
this "the simplest open case" of a general problem [ABN18, p. 2]; they reduce it to the polytopes without missing tetrahedra, that is, without
sections for which all four triangles are $2$-faces. @p2-cor-two-simplicial characterizes the whole class recursively. It does
not describe the polytopes without missing tetrahedra: the pieces of such a polytope can have missing
tetrahedra (@p2-sec-decomposition-cor). Nevo, Pineda-Villavicencio, Ugon
and Yost [NPUY20, Thm 3.5] describe the elementary polytopes with at most one facet that is
not a simplex; this contains our statements on pyramids in the case of a simplicial base.
Paffenholz and Werner [PW06] and Werner [Wer09] construct elementary $2$-simple
$2$-simplicial polytopes by pseudo-stacking, and Novik and Zheng [NZ24] by a merging
operation (@p2-rem-known-ops). The connected sum of polytopes and its realization space are classical
[RG96]. We know of no earlier proof of the decomposition theorem, of the classification or of their consequences for moves, peeling and rational realizations; our search of the literature was not systematic.

*What is open.* The building blocks of a decomposition are not determined by $P$ in general (@p2-rem-decomposition (4)); when they are is studied in Part III. Part IV proves the gluing theorem and the classification in all dimensions $d >= 4$, with the result for $d = 4$ of this part as the start of an induction. The fibres of the realization space of a gluing over those of its pieces are determined in Part V.
Removal moves that do not lower $f_0 + f_3$ cannot be avoided in a reduction to the simplex, and there is no bound for their number (@p3-thm-flips). We do not know a non-recursive description of the elementary $4$-polytopes.

*Organization.* @p2-sec-prelim proves the basic facts on cuts along sections. @p2-sec-counting
contains two counting identities and what counting and searches give for the existence of light elements. @p2-sec-sections
characterizes sections. @p2-sec-gluing proves the gluing theorem and studies light elements under gluing. @p2-sec-pyramids treats the building blocks. @p2-sec-bending and @p2-sec-decomposition-thm
contain the proof of the classification and of the decomposition theorem. They use from the earlier sections the characterization of sections (@p2-thm-char, @p2-cor-triangles), the rigid cores (@p2-prop-cores), the section at a simple vertex (@p2-lem-inverse), the
gluing theorem and the sections of pyramids and of $hyp$. @p2-sec-consequences contains the consequences for light elements, moves, peeling and rational realizations; it begins with the lemmas on families of sections that do not cross. @p2-sec-real describes the realization spaces of gluings.
