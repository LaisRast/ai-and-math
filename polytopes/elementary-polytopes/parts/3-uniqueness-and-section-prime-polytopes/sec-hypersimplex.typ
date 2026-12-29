#import "notation.typ": *

= Cuts that lower the level <p3-sec-hypersimplex>

The decomposition theorem (@p2-cor-decomposition) uses all sections of $P$, also those of flip kind, and does not use $P^*$. A cut along a section of flip kind does not lower the level. In this section we allow cuts of $P$ and of $P^*$, but only along reducing sections, so that both pieces have smaller level. Then the building blocks are the section-irreducible types.
They are known by @p2-cor-section-irreducible: the simplex, the members of $Irr$, $hyp$ and $hyp^*$.

#theorem(name: [decomposition with smaller level])[
  Every elementary $4$-polytope is obtained from
  - simplices,
  - pyramids over section-irreducible $3$-polytopes, and
  - copies of $hyp$ and $hyp^*$
  by formal gluings with the vertex condition that are not of flip kind, and polarity. In every gluing both pieces have smaller level than the result.
] <p3-thm-smaller-level>

#proof[
  Induction on the level. Let $P$ be elementary. If neither $P$ nor $P^*$ has a reducing section, $P$ is in the list by @p2-cor-section-irreducible. Otherwise, since $lev(P^*) = lev(P)$ and polarity is allowed, we may assume that $P$ has a reducing section. Its pieces are elementary (@p2-prop-cut and $g_2 >= 0$) and have smaller level (@p2-lem-levels (1)). By induction they are obtained as stated, and
  $P$ is their gluing by @p2-thm-gluing (1).
]

Since polarity is allowed, $hyp^*$ and one of $pyr(K)$ and $pyr(K^*)$ for each $K$ can be omitted; the list contains them for symmetry. Of each pair of polar building blocks one is needed, since a type without a reducing section in $P$ and in $P^*$ is not a gluing of this kind, and neither is its polar. The class $Irr$ is infinite (@p2-cor-infinitely-many). The smallest ones are found easily, because a pyramid of level $lev$ has a base with $lev + 6$ edges, by @p2-eq-pyr-level.

#corollary(name: [low levels; the list of the $3$-polytopes is computed])[
  Every elementary $4$-polytope with $f_0 + f_3 <= 19$ is obtained from simplices and the pyramids over the octahedron, the cube, the pentagonal bipyramid and the pentagonal prism by gluings as in @p3-thm-smaller-level and polarity. The bound $19$ is sharp, by $hyp$.
] <p3-cor-nineteen>

#proof[
  In @p3-thm-smaller-level the building blocks have level at most $9$. The level of $hyp$ and of $hyp^*$ is $10$ (@p2-thm-hypersimplex), so they do not occur, and the pyramids have bases with at most $15$ edges. The section-irreducible $3$-polytopes with at most $15$ edges other than the tetrahedron are the four that are named, by @p3-comp-irreducible-three. As $hyp$ is section-irreducible and not a pyramid, it is not obtained in this way.
]

#computation(name: [section-irreducible $3$-polytopes; `examples.cpp`])[
  The criterion of @p2-prop-irreducible was tested for all $3$-polytopes with at most $18$ edges. Those with at most $15$ edges that satisfy it, other than the tetrahedron, are the octahedron and the cube, with $12$ edges, and the pentagonal bipyramid and the pentagonal prism, with $15$ edges.
] <p3-comp-irreducible-three>

A piece of a gluing may be a simplex, with at most three merged triangles; this is the inverse of a removal move with $q >= 1$. Simplices as pieces cannot be avoided, even if all pyramids are allowed as building blocks: a section-prime type that is not a pyramid is not a gluing of two polytopes that are not simplices, and neither is its polar. There are
infinitely many such types by @p3-sec-section-prime.

*The hypersimplex and flips.* All removal moves of $hyp$ are flips: no vertex of $hyp$ is simple, so these are the moves of type II at the five tetrahedra. After one flip a move with $q >= 1$ is possible (@p2-lem-block-moves (2)). The automorphism group of $hyp$ permutes the tetrahedra transitively, so the result of the flip is the same type for all five.

#computation(name: [the flip class of $hyp$, and types with only flips; `examples.cpp`, `levels.cpp`])[
  + The flip class of $hyp$ has two members. The other one has $(f_0, f_3) = (11, 9)$; it is the pushed pyramid $P(L, D)$ of @p3-sec-section-prime for the tetrahedron $L$ and the set $D$ of all its vertices.
  + The elementary types of level at most $12$, other than the simplex, all of whose removal moves are flips are $22$ in number: $2$, $2$, $5$, $2$, $11$ at the levels $6$, $9$, $10$, $11$, $12$. All of them have a move with $q >= 1$ after one flip. Five of the $22$ are not pyramids: $hyp$, $hyp^*$ and three types of level $12$. Two of these three are polar to each other, with $(f_0, f_3) = (10, 12)$ and $(12, 10)$; the
    third one is self-polar, with $(f_0, f_3) = (11, 11)$, four simple vertices and four tetrahedral facets. The three are in one flip class with $23$ members, and each of them and its polar has a proper section with $m = 4$.
] <p3-comp-hypersimplex>

So having only flips is weaker than being section-irreducible. The three types of level $12$ have reducing sections, in $P$ or in $P^*$, by @p2-cor-section-irreducible.

#remark(name: [rectifications])[
  The hypersimplex is the rectification of the simplex: the convex hull of one point on every edge, chosen such that near every vertex they lie in a hyperplane. For any $4$-polytope $P$ this is the polytope $D_1(P)$ of Paffenholz and Ziegler [PZ04, §3.1], if a realization with such points exists. If $P$ is a simple $4$-polytope, then $g_2(D_1(P)) = g_2(P)$. Indeed, $D_1(P)$ has the $f_1(P) = 2 f_0(P)$ edges of $P$ as vertices. Its facets are
  the $f_0(P)$ vertex figures, which are tetrahedra, and the $f_3(P)$ rectifications of the facets of $P$. An edge of $P$ has two ends and lies in three facets, so $f_(03)(D_1(P)) = 5 dot 2 f_0(P)$, and
  $ g_2(D_1(P)) = 10 f_0(P) - 3 (3 f_0(P) + f_3(P)) + 10 = f_0(P) - 3 f_3(P) + 10 . $
  This is $g_2(P)$, since $f_(03)(P) = 4 f_0(P)$. So the rectifications of the simple elementary $4$-polytopes are elementary, whenever they exist.
] <p3-rem-rectification>
