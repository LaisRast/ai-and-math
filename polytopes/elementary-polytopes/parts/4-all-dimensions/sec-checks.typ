#import "notation.typ": *

= Computations and checks <p4-sec-checks>

No theorem of this part depends on a computation, apart from the four colour theorem, which is used in @p4-thm-colour. The programs in the folder `code/part-4/` test the statements on examples; the file `README.md` there says which program belongs to which statement. A program stops with an error if a statement is wrong for one of its examples. This did not happen. The counterexample to @p4-conj-colour (2) is checked in @p4-comp-example.

_Random elementary polytopes_ are obtained as follows. One starts with simplices, iterated pyramids over hypersimplices and over random $3$-polytopes, and their polars, and applies random gluings with the vertex condition and polarity again and again. _Random hulls_ are the convex hulls of a few random points with small integer coordinates. All faces are computed from the vertex-facet incidences, and these are computed in exact arithmetic where coordinates are used. The samples are small and biased; the numbers below are those of one run, and a repetition gives other numbers.

#computation(name: "small polytopes")[
  Firsching's list of the $4$-polytopes with at most nine vertices [Fir20] contains $6213$ elementary types. The $2$-faces of these have $19098$ triangulations without new vertices, and all their graphs are $5$-colourable (`small_polytopes.py`). So, if the list is complete, a counterexample to @p4-conj-colour (2) for $d = 4$ has at least ten vertices.
] <p4-comp-small>

#computation(name: "sections, the classification, facets")[
  The program `structure.py` treated $863$, $326$ and $408$ different types of dimension $d = 4$, $5$ and $6$. Of these $786$, $266$ and $288$ are elementary. It confirmed:
  - for all of them, @p4-prop-separators, and for all cuts at sections (more than $12000$) @p4-prop-cut (3), @p4-prop-additive, @p4-thm-gluing (1), @p4-lem-sections-of-pieces and @p4-lem-crossing;
  - for the elementary ones, @p4-thm-cliques, @p4-cor-polar, @p4-conj-extend, the "only if" part of @p4-thm-facets, @p4-thm-exceptional, @p4-thm-face-relations and the inequalities in @p4-thm-pairs and @p4-thm-four;
  - @p4-thm-classification: each elementary polytope was cut along random sections as long as possible, and all final pieces are in $BB_d$. The most frequent piece is the simplex, but iterated pyramids over other $3$-polytopes and over $hyp(m)$, $5 <= m <= d + 1$, occur too.
] <p4-comp-classification>

#computation(name: "gluing and bending with coordinates")[
  - The construction in the proof of @p4-thm-gluing (2) was carried out in rational arithmetic for random polytopes with simplex facets, $d = 3, 4, 5, 6$, for all values of $m$ and with none, one or two of the pieces simplices. The convex hull of the constructed points is the gluing if and only if the vertex condition holds (`gluing.py`). Since the coordinates are rational, this also tests the proof of @p4-thm-rational.
  - For $45$ elementary $4$-polytopes and $12$ elementary $5$-polytopes the incidence equations of @p4-thm-incidence are independent, and $128$ and $43$ bendings were computed in floating-point arithmetic. The facets are those of @p4-prop-bending, the bent polytopes are elementary, and they have no new sections and no new related pairs (`bending.py`).
] <p4-comp-steps>

#computation(name: "uniqueness")[
  For $114$, $407$ and $169$ types of dimension $d = 3$, $4$ and $5$, random hulls and random elementary polytopes, _all_ orders of the cuts were followed, and the final types were compared up to isomorphism (`uniqueness.py`). $97$ and $56$ of the types for $d = 4$ and $d = 5$ are not elementary. The final types are unique for the cuts of $P$ with $m <= d - 1$ (@p4-thm-unique) and for the cuts of $P$ and $P^*$ with $m <= d - 2$ (@p4-thm-two-sided). If sections with $m = d$ are allowed, they are not unique for $6$, $15$ and $2$ of the types. With the bounds $d - 1$ for $P$ and $0$ for $P^*$ they are not unique for $4$, $18$ and $2$ of them.
] <p4-comp-uniqueness>

#computation(name: "operations and examples")[
  The program `operations.py` confirmed
  - @p4-prop-products and @p4-cor-products for $73$ products, and @p4-thm-wedges for $170$ wedges;
  - @p4-prop-sharp and @p4-prop-exchange for $d = 3, ..., 6$, @p4-prop-prism for all triangulations, $d = 3, ..., 6$, and the two examples in @p4-rem-extend;
  - the comparison of $K_T - y$ with $K$ in the proof of @p4-lem-additive-three for $343$ triangles of $3$-polytopes;
  - @p4-thm-self-dual for $d = 4, 5, 6$, and all statements on the polytopes in @p4-thm-self-dual-infinite and on the polytopes $Q_n$ in its proof for $d = 4$, $n <= 2$ and $d = 5$, $n <= 1$;
  - @p4-prop-g-hypersimplex for $m <= 7$, @p4-thm-g-elementary for $45$ elementary polytopes and @p4-prop-g-cuts for $30$ cuts;
  - the construction of the pairs in @p4-thm-pairs for $d = 3, 4, 5$ and $d + 2 <= f_0 <= d + 5$, and the dimension in @p4-prop-flag-vectors (2) for $d = 4, 5, 6$.
] <p4-comp-operations>

*What is not tested.* The random sources give few elementary polytopes that are not gluings: apart from the known building blocks only a few appeared among the random hulls. A counterexample to @p4-thm-classification with many vertices would not have been seen. For @p4-prop-all-adjacent, @p4-prop-pyramid and @p4-prop-hypersimplex there are, by the theorem itself, no examples other than the final ones; so these steps are checked only by hand. The bending was not computed for $d >= 6$. The statement for $d = 4$ from which the induction starts is proved in Part II.
