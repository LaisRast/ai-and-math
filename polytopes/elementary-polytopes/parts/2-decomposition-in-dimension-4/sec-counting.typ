#import "notation.typ": *

= Counting, and simple vertices or tetrahedral facets <p2-sec-counting>

== Two identities <p2-sec-identities>

#proposition[
  For every $4$-polytope $P$:
  + $f_1 + epsilon_2 = 4 f_0 - 10 + g_2$ and $f_2 + epsilon_1 = 4 f_3 - 10 + g_2$;
  + $sum_v (phi(v) - 4) = 3 f_3 - f_0 - 10 + g_2$ and $sum_F (f_0(F) - 4) = 3 f_0 - f_3 - 10 + g_2$;
  + $sum_v (phi(v) - 4) + sum_F (f_0(F) - 4) = 2 lev + 2 g_2$;
  + $sum_v (6 - phi(v)) + sum_F (6 - f_0(F)) = 20 - 2 g_2$.
] <p2-prop-identities>

#proof[
  The vertex figure of $v$ is a $3$-polytope with $deg v$ vertices, as many edges as there are
  $2$-faces through $v$, and $phi(v)$ faces. Euler's formula, summed over $v$, gives
  $2 f_1 - f_(0 2) + f_(0 3) = 2 f_0$. With $f_(0 2) = 3 f_2 + epsilon_2$ this is
  $f_(0 3) = 2 f_0 - 2 f_1 + 3 f_2 + epsilon_2$, and with $f_2 = f_1 + f_3 - f_0$, which is
  Euler's formula for $P$, we get $f_(0 3) = f_1 + epsilon_2 + 3 f_3 - f_0$. So
  $g_2 = f_(0 3) - 3 f_0 - 3 f_3 + 10 = f_1 + epsilon_2 - 4 f_0 + 10$. This is the first
  equation of (1); the second is the first for $P^*$, since $g_2(P^*) = g_2(P)$ and
  $epsilon_2(P^*) = epsilon_1(P)$. For (2) use
  $sum_v phi(v) = sum_F f_0(F) = f_(0 3) = 3 (f_0 + f_3) - 10 + g_2$. Adding the two equations
  of (2) gives (3), and (4) follows from (3).
]

The identities (1) are, in other notation, the case $d = 4$, $k = 1$ of an identity of Kalai
[Bra06, Prop. 4.6], for $P$ and for $P^*$.
For elementary polytopes we get the following.

#corollary[
  Let $P$ be an elementary $4$-polytope. Then:
  + $f_1 = 4 f_0 - 10 - epsilon_2$, $f_2 = 4 f_3 - 10 - epsilon_1$ and
    $epsilon_1 - epsilon_2 = 3 (f_3 - f_0)$. So the flag vector is determined by
    $(f_0, f_3, epsilon_2)$.
  + $sum_v (phi(v) - 4) + sum_F (f_0(F) - 4) = 2 lev$. In particular the number of
    non-simple vertices plus the number of non-tetrahedral facets is at most $2 lev$.
  + $sum_v (6 - phi(v)) + sum_F (6 - f_0(F)) = 20$. Hence $2 v_4 + v_5 + 2 t_4 + t_5 >= 20$,
    where $v_5$ and $t_5$ are the numbers of vertices in exactly five facets and of facets with
    exactly five vertices.
  + $0 <= epsilon_2 <= 2 f_0 - 10$ and $0 <= epsilon_1 <= 2 f_3 - 10$, with equality on the
    right if and only if $P$ is simple, respectively simplicial; $f_3 <= 3 f_0 - 10$ and
    $f_0 <= 3 f_3 - 10$, with equality if and only if $P$ is simplicial, respectively simple.
] <p2-cor-identities>

#proof[
  (1) @p2-prop-identities (1) with $g_2 = 0$; subtract the two equations and use
  $f_2 - f_1 = f_3 - f_0$. (2) and (3) are @p2-prop-identities (3), (4). (4) Every vertex has
  degree at least $4$, so $2 f_1 >= 4 f_0$, and $f_1 = 4 f_0 - 10 - epsilon_2$ gives
  $epsilon_2 <= 2 f_0 - 10$, with equality if and only if all vertices have degree $4$, that
  is, if and only if $P$ is simple; dually for $epsilon_1$. From $sum_F (f_0(F) - 4) >= 0$ and
  @p2-prop-identities (2) we get $f_3 <= 3 f_0 - 10$, with equality if and only if all facets are
  tetrahedra; dually for $f_0$.
]

The identity (3) is the analogue of $sum_v (4 - deg v) + sum_F (4 - f_0(F)) = 8$ for
$3$-polytopes, which shows that a $3$-polytope has a vertex of degree $3$ or a triangular
face. That the flag vectors of elementary $4$-polytopes lie in a $3$-dimensional face of the
cone of flag vectors is in [PW06] and [Wer09]; the elementary polytopes other than the simplex are the polytopes of
complexity exactly $3$ in the sense of Ziegler [Zie02]. By (1) the fatness
$(f_1 + f_2 - 20) \/ (f_0 + f_3 - 10)$ of such a polytope is
$4 - (epsilon_1 + epsilon_2) \/ lev$.

== Light elements by counting <p2-sec-ws>

Recall that a _light element_ is a simple vertex or a tetrahedral facet. For pyramids a light
element exists by the $3$-dimensional statement above; all families of elementary polytopes
in the literature that we know of have one by construction.

We call the following the _weak Steinitz statement_: _every elementary $4$-polytope other than the simplex has a simple
vertex or a tetrahedral facet._ A polytope with such an element has a removal move, so this says that the first
step of a reduction by removal moves alone exists. It is proved in @p2-sec-light-exist (@p2-thm-light-far) with the decomposition
theorem. In this section we give what
is independent of that theorem: counting decides the statement in low levels, and exhaustive searches decide some more. "Counterexample" always means a
counterexample to the weak Steinitz statement; now we know that there is none.

#theorem[
  Let $P$ be an elementary $4$-polytope.
  + $t_4 >= 2 f_3 - 3 f_0 + 10$ and $v_4 >= 2 f_0 - 3 f_3 + 10$; hence $v_4 + t_4 >= 10 - lev$.
  + If $P$ has no simple vertex and no tetrahedral facet, then
    $ eta_3 &= 3 f_0 - 2 f_3 - 10 >= 0, quad & eta_0 &= 3 f_3 - 2 f_0 - 10 >= 0, \
      eta_3 + eta_0 &= lev - 10, quad & eta_3 - eta_0 &= 5 (f_0 - f_3) . $ <p2-eq-eta>
    So $lev >= 10$, $f_0 >= 10$, $f_3 >= 10$ and $eta_3 equiv eta_0 mod 5$.
] <p2-thm-light>

#proof[
  By @p2-prop-identities (2), $eta_3 = sum_F (f_0(F) - 5) = 3 f_0 - f_3 - 10 - f_3$. Every facet
  contributes at least $-1$ to this sum, with $-1$ exactly for the tetrahedra; so
  $-t_4 <= 3 f_0 - 2 f_3 - 10$. Dually for $v_4$; adding the two inequalities gives (1). In (2)
  all summands are non-negative, and the equations are @p2-prop-identities (2). Solving them
  gives
  $ f_0 = (50 + 3 eta_3 + 2 eta_0) / 5, quad f_3 = (50 + 2 eta_3 + 3 eta_0) / 5 , $ <p2-eq-f-eta>
  and both numbers are at least $10$.
]

#corollary[
  Every elementary $4$-polytope other than the simplex with $lev <= 9$, or $lev = 11$, or
  $lev = 13$ has a simple vertex or a tetrahedral facet. So does every elementary $4$-polytope
  other than the simplex with $f_0 <= 9$ or $f_3 <= 9$.
] <p2-cor-ws-counting>

#proof[
  By @p2-thm-light (2), $lev <= 9$ contradicts $eta_3 + eta_0 = lev - 10 >= 0$. For $lev = 11$
  the pairs $(eta_3, eta_0)$ of non-negative integers with sum $1$ are $(1, 0)$, $(0, 1)$, and
  for $lev = 13$ those with sum $3$ are $(3, 0)$, $(2, 1)$, $(1, 2)$, $(0, 3)$; none has
  $eta_3 equiv eta_0 mod 5$. If $f_0 <= 9$ or $f_3 <= 9$, use $f_0, f_3 >= 10$ from
  @p2-thm-light (2).
]

Counting excludes exactly these levels: a pair $(eta_3, eta_0)$ of non-negative integers with
$eta_3 equiv eta_0 mod 5$ and $eta_3 + eta_0 = n$ exists if and only if $n$ is even
(take $eta_3 = eta_0$) or $n$ is odd and $n >= 5$ (take $eta_3 - eta_0 = plus.minus 5$). By
@p2-eq-f-eta the first cases in which counting leaves room for a counterexample are the following.

#figure(
  table(
    columns: 4,
    align: (center, center, center, left),
    table.header[$lev$][$(eta_3, eta_0)$][$(f_0, f_3)$][description],
    [$10$], [$(0, 0)$], [$(10, 10)$], [every vertex in exactly five facets, every facet with exactly five vertices],
    [$12$], [$(1, 1)$], [$(11, 11)$], [one facet with six vertices, one vertex in six facets, all others five],
    [$14$], [$(2, 2)$], [$(12, 12)$], [total excess two on each side],
    [$15$], [$(5, 0)$, $(0, 5)$], [$(13, 12)$, $(12, 13)$], [],
    [$16$], [$(3, 3)$], [$(13, 13)$], [],
    [$17$], [$(6, 1)$, $(1, 6)$], [$(14, 13)$, $(13, 14)$], [],
  ),
  caption: [The first cases in which counting does not give a simple vertex or a tetrahedral
    facet.],
) <p2-tab-ws-cases>

In particular, for the census ($f_0 <= 9$) the existence of a light element is a consequence
of counting, and the census is no test of the weak Steinitz statement; it is a test of @p2-thm-reduction, that is, of the statement that the moves can be continued.

#proposition[
  Let $P$ be an elementary $4$-polytope with $f_0 = f_3 = 10$ without simple vertex and
  without tetrahedral facet. Then every facet is a square pyramid or a triangular bipyramid,
  every vertex figure is a square pyramid or a triangular prism, $epsilon_1 = epsilon_2$ is
  the number of square $2$-faces, the $f$-vector is
  $(10, 30 - epsilon_2, 30 - epsilon_2, 10)$ with $0 <= epsilon_2 <= 5$, exactly
  $2 epsilon_2$ facets are square pyramids, exactly $2 epsilon_2$ vertex figures are square
  pyramids and $10 - 2 epsilon_2$ are prisms, and the $epsilon_2$ edges with $r_e = 4$ form a
  perfect matching of the $2 epsilon_2$ vertices whose vertex figure is a pyramid.
] <p2-prop-level-ten>

#proof[
  By @p2-tab-ws-cases every facet has five vertices and every vertex lies in five facets. The
  $3$-polytopes with five vertices are the square pyramid and the triangular bipyramid;
  those with five faces are the square pyramid and the triangular prism. The $2$-faces are
  triangles and squares, so $epsilon_2$ is the number of squares; a square lies in two facets
  and a square pyramid has one square, so $2 epsilon_2$ facets are square pyramids and
  $epsilon_2 <= 5$. By @p2-cor-identities (1), $epsilon_1 = epsilon_2$ and
  $f_1 = f_2 = 30 - epsilon_2$. A vertex has degree $5$ or $6$ according to its vertex figure,
  so $2 f_1 = 60 - ("number of vertex figures that are pyramids")$, which gives $2 epsilon_2$
  of them. An edge $u v$ has $r_e in {3, 4}$, and $r_e = 4$ if and only if $u v$ corresponds to
  the apex of the vertex figure of $u$, and of $v$; there are $epsilon_1 = epsilon_2$ such
  edges, each vertex whose vertex figure is a pyramid lies on exactly one, and both ends of
  such an edge are of this kind.
]

All these counts are consistent, so counting alone does not exclude this case. That such a polytope does not exist is shown by the
searches of the next subsection, and it follows from @p2-thm-light-far.

== Exhaustive searches <p2-sec-ws-computed>

The cases $(10, 10)$, $(11, 11)$, $(12, 12)$ and $(12, 13)$ of @p2-tab-ws-cases were searched by
computer. The programs enumerate sets of labelled $3$-polytopes, the facets, that satisfy
necessary conditions for the boundary complex of a $4$-polytope with the given numbers; none
uses polytopality or the sphere property. Weaker conditions only enlarge the search, so the
result "no such set" is valid for polytopes. These results are contained in @p2-thm-light-far. We give them because they do not use the
decomposition theorem; so they are an independent check of a consequence of it.

#computation(name: [two programs, `code/part-2/search_level_10.py` and `code/part-2/search_cells.py`])[
  There is no elementary $4$-polytope with $f_0 = f_3 = 10$ without simple vertex and without
  tetrahedral facet.
] <p2-comp-ten>

By @p2-prop-level-ten the facets of such a polytope are square pyramids and triangular
bipyramids, and every vertex lies in exactly five facets. The two programs share only the test whether two incidence structures are isomorphic, which is used in the controls.

_Program_ (A), `search_level_10.py`. It enumerates all sets of facets, each a labelled square
pyramid or triangular bipyramid with its $2$-faces and edges, with at most $10$ vertices and
at most $10$ facets, such that every vertex lies in at most five facets; every $2$-face, as a
vertex set, lies in exactly two facets; the vertex sets of two facets meet in at most one
vertex or in the vertex set of a common face of both, with the same edges if this is a
square; and the set is connected through $2$-faces. The search closes the first $2$-face
that lies in only one facet in all possible ways, introducing new vertices in order. The run
visits $142703$ search nodes and finds no closed complex.
Controls with the same program: with only bipyramids and at most six facets at a vertex it
finds exactly one complex with $10$ vertices and $10$ facets, the polar of $hyp$; with only
square pyramids, at most six facets at a vertex, $10$ vertices and $12$ facets exactly one, the bipyramid over the cube
(which has $g_2 = 4$); with $9$ vertices and $9$ facets none, in agreement with
@p2-cor-ws-counting. In the controls that find a complex, facets of both kinds do not occur together.

_Program_ (B), `search_cells.py` with the C program `search_cells.c`. All labelled $3$-polytopes with the allowed numbers of vertices on
subsets of the labels are generated, with their faces; the program computes for all pairs
of cells whether the intersection of their vertex sets is a proper face of both, the same
face, and searches for sets of $f_3$ pairwise compatible cells in which every polygon lies
in no or in two cells and the numbers of cells at the vertices lie in a prescribed interval.
There are two branching rules and a symmetry reduction that can be switched off. For $(10, 10)$ the four variants visit $3619$, $3145$, $217022$ and
$153185$ nodes and find no closed complex. With relaxed bounds the closed complexes with $g_2 = 0$ that the program finds are, up to isomorphism, exactly
the census types in the same range, in three ranges: $f_0, f_3 <= 7$, with at most six vertices in a facet and six facets at a vertex, $7$ types; $f_0, f_3 <= 8$, with at most five and seven, $8$ types; and $f_0, f_3 <= 9$, with at most five and six, $9$ types. It also finds the polar of $hyp$ and the bipyramid
over the cube, as program (A) does.

Both programs close an open $2$-face in all possible ways; we made no search of a different kind.

#computation(name: [one program, `code/part-2/search_cells.py`])[
  There is no elementary $4$-polytope without simple vertex and without tetrahedral facet
  with $(f_0, f_3) = (11, 11)$, $(12, 12)$ or $(12, 13)$, and hence, by polarity, none with
  $(f_0, f_3) = (13, 12)$.
] <p2-comp-eleven>

This is program (B) with other bounds and other first cells.

- $(11, 11)$, $eta_3 = eta_0 = 1$: one facet with six vertices and ten with five; one
  vertex in six facets and ten in five. The facet with six vertices is fixed, one run for each
  of the seven combinatorial types of $3$-polytopes with six vertices. The two branching rules lead to $224768$ and $155831$ nodes; no closed complex.
- $(12, 12)$, $eta_3 = eta_0 = 2$: one facet with seven vertices and eleven with five, or two
  facets with six vertices and ten with five. First subcase: the facet with seven vertices is
  each of the $34$ types; $3711045$ nodes, no closed complex. Second subcase: $1155$ pairs of
  two facets with six vertices that meet in a common face, possibly empty, up to symmetry; $55250536$ nodes,
  no closed complex. One variant for each subcase.
- $(12, 13)$, $(eta_3, eta_0) = (0, 5)$: $13$ facets with five vertices, between five and ten
  facets at each vertex; $59204091$ nodes, no closed complex. One variant.

The limits of this computation: one implementation; for $(12, 12)$ and $(12, 13)$ one variant
each, without the variant that would test the symmetry reduction, and without a
positive control with the same parameters. The case of two large cells was compared with
the census for at most eight vertices and eight facets only: it finds the $11$ types with exactly two facets with six vertices, at most five vertices in the others and at most six facets at a vertex.

#corollary[
  By @p2-cor-ws-counting, @p2-comp-ten and @p2-comp-eleven, every elementary $4$-polytope other than
  the simplex with $f_0 + f_3 <= 25$, that is, with $lev <= 15$, has a simple vertex or a
  tetrahedral facet, and so does every elementary $4$-polytope other than the simplex with at
  most $10$ vertices or at most $10$ facets. So these results leave room for a counterexample only with
  $f_0 + f_3 >= 26$, and with $f_0 = f_3 = 13$ if $f_0 + f_3 = 26$.
] <p2-cor-ws-computed>

For the statement on $10$ vertices or facets note that a polytope without light elements has
$3 min(f_0, f_3) >= 2 max(f_0, f_3) + 10$ by @p2-eq-eta, so $(10, 10)$ is the only case with
$min(f_0, f_3) <= 10$. The evidence that does not use the decomposition theorem differs from level to level.

#figure(
  table(
    columns: 3,
    align: (center, center, left),
    table.header[$lev$][$(f_0, f_3)$][proof without the decomposition theorem],
    [$<= 9$, $11$, $13$], [], [counting (@p2-cor-ws-counting): a theorem],
    [$10$], [$(10, 10)$], [two programs, the second in four variants],
    [$12$], [$(11, 11)$], [one program, two variants],
    [$14$], [$(12, 12)$], [one program, one variant],
    [$15$], [$(12, 13)$, $(13, 12)$], [one program, one variant; $(13, 12)$ by polarity],
    [$>= 16$], [$(13, 13)$, ...], [none known; @p2-thm-light-far],
  ),
  caption: [The weak Steinitz statement, level by level: what is known without @p2-thm-light-far.],
) <p2-tab-ws-status>
