#import "notation.typ": *

= Projectively unique polytopes <p7-sec-unique>

We write $DD$ for the flip class of the product of two triangles.

#proposition(name: [the class $DD$])[
  The $4$-polytopes with $g_2 = 1$ and $f_0 + f_3 = 15$ are (computed from [Fir20]) the four polytopes of @p7-fig-path:
  the free sum $Delta_2 plus.o Delta_2$, which is the cyclic polytope $C_4(6)$, the product
  $Delta_2 times Delta_2$, and two polytopes with $f = (7, 17, 18, 8)$ and $f = (8, 18, 17, 7)$.
  They form the flip class $DD$, which is a path. None of them has another removal move, and
  none of them or of their polars is a connected sum; so $DD$ is a prime class. All four are
  projectively unique and unobstructed at every realization.
] <p7-prop-D>

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let xs = (0, 3.6, 7.2, 10.8)
    let names = ($Delta_2 plus.o Delta_2$, [7-8], [8-5], $Delta_2 times Delta_2$)
    let fs = ($(6, 15, 18, 9)$, $(7, 17, 18, 8)$, $(8, 18, 17, 7)$, $(9, 18, 15, 6)$)
    for t in range(3) {
      line((xs.at(t) + 1.15, 0), (xs.at(t + 1) - 1.15, 0), stroke: 0.8pt, mark: (end: ">", fill: black))
      content(((xs.at(t) + xs.at(t + 1)) / 2, 0.28), text(size: 8pt)[II, $q = 0$])
    }
    for t in range(4) {
      rect((xs.at(t) - 1.1, -0.55), (xs.at(t) + 1.1, 0.55), stroke: 0.6pt, radius: 0.1)
      content((xs.at(t), 0.17), text(size: 9pt, names.at(t)))
      content((xs.at(t), -0.22), text(size: 8pt, fs.at(t)))
    }
  }),
  caption: [The flip class $DD$ of the product of two triangles, with the $f$-vectors. Each arrow
    is a flip of type II: a tetrahedral facet without simple vertices is replaced by a simple
    vertex. The opposite direction is a flip of type I (@p2-lem-inverse). The two polytopes in the
    middle are 7-8 and 8-5 in the lists of [Fir20]; the outer ones are 6-4 and 9-1.],
) <p7-fig-path>

#proof[
  A $4$-polytope with $f_0 + f_3 = 15$ has at most seven vertices or at most seven facets, and
  the condition is invariant under polarity. Among the types with at most seven vertices in
  [Fir20] exactly 6-4 and 7-8 have $g_2 = 1$ and $f_0 + f_3 = 15$, and their polars are 9-1 and
  8-5. The moves and the connected sums are computed from the face lattices
  (`code/part-7/primes_flip_graph_small.py`). The free sum $Delta_2 plus.o Delta_2$ is projectively unique: it has six vertices and is not
  a pyramid, so the affine dependence of its vertices, which is unique up to a factor, has no
  zero coefficient; hence no five of the vertices lie in a hyperplane, the six vertices form a
  projective frame in every realization, and for any two realizations there is a projective
  transformation that maps the vertices of one to the vertices of the other, with the labels. In terms of the
  cones it multiplies the coefficients of the linear dependence of the six vectors by the
  factors of the vectors; the signs of these coefficients are determined by the type up to a common sign (two vertices have the same
  sign iff the other four do not span a facet), so the
  factors have one sign, which we may take positive after replacing the linear map by its negative; then the two cones lie in one orbit of $Gamma$. So all four are projectively unique, by @p7-cor-flip-class
  (for the product $Delta_2 times Delta_2$ see also [McM76; AZ15, Table A.1]); and the product $Delta_2 times Delta_2$ is simple, so $c = 0$ at every realization
  (@p1-sec-bounds), and the same holds for the other three by @p7-thm-intro-flip.
]

@p7-tab-shephard sorts Shephard's list by $g_2$.

#figure(
  table(
    columns: 4, align: (center, center, left, left),
    table.header[$g_2$][$f_0 + f_3$][polytopes][remark],
    [$0$], [$10$–$13$], [the pyramids over the tetrahedron, the square pyramid, the triangular bipyramid and the triangular prism], [pyramids],
    [$0$], [$14$], [the bipyramid over the tetrahedron; its polar, the prism over the tetrahedron; and the polytope $P_7$ with $f = (7, 17, 17, 7)$ of @p1-tab-elem-seven], [every removal move has $q >= 1$ and leads to a pyramid],
    [$1$], [$15$], [the four polytopes of $DD$], [one prime class],
  ),
  caption: [The eleven projectively unique $4$-polytopes of Shephard's list.],
) <p7-tab-shephard>

The first two rows are the projectively unique elementary $4$-polytopes (@p1-thm-seven). The
three polytopes of the second row have no flips (computed, same script); the bipyramid over the
tetrahedron is a connected sum of two simplices, its polar is the polar of one, and every
removal move from one of the three leads to an elementary polytope with $f_0 + f_3 < 14$, which
is a pyramid (@p1-cor-elem-fourteen).

#proof(title: [Proof of @p7-thm-intro-unique (2)])[
  The polytope $P$ is not a pyramid, since $g_2 >= 1$. All realizations of $cal(P)$ are
  projectively equivalent to $P$, so they are unobstructed, and
  $0 = dim Rpr(cal(P)) = f_0 + f_3 - 14 - g_2$ by @p1-thm-proj. By @p7-thm-intro-flip every
  member of the flip class is projectively unique and unobstructed, with the same $g_2$. This
  proves (2). Under the hypothesis of (2) there is a short proof of (1) by counting, which we
  give here; the proof of (1) in general is in @p7-sec-local. It is enough to show that $cal(P)$ is prime.

  _No removal move with_ $q >= 1$. Let $Q$ be obtained from $P$, or from a polar of $P$, by such
  a move. Then $c(Q) = 0$ and $g_2(cal(Q)) = g_2(cal(P)) >= 1$, so $Q$ is not a pyramid, and
  @p7-eq-count gives $0 >= 14 + g_2 - (f_0 + f_3 - q) = q$, a contradiction.

  _Not a connected sum._ Let $P$ be a connected sum with the summands $Q_1, Q_2$. Both are
  unobstructed by @p7-eq-sum. If $Q_i$ is not a pyramid, then
  $(f_0 + f_3)(cal(Q)_i) - g_2(cal(Q)_i) >= 14$ by @p7-eq-count. If $Q_i$ is a pyramid over a
  $3$-polytope with $e$ edges, then $g_2(cal(Q)_i) = 0$ and $(f_0 + f_3)(cal(Q)_i) = e + 4 >= 10$,
  with equality only for the simplex. By @p7-eq-sum and @p7-eq-sum-f,
  $ 14 = f_0 + f_3 - g_2 = sum_(i = 1, 2) ((f_0 + f_3)(cal(Q)_i) - g_2(cal(Q)_i)) - 6 , $
  so both summands are simplices. Then $P$ is the bipyramid over a tetrahedron, which has
  $g_2 = 0$. The same argument applies to the polar.
]

In this proof @p1-thm-proj cannot be applied to $Q$ or to the summands: it needs that all
their realizations are unobstructed, and we know this only for those that come from $P$. The
count @p7-eq-count holds at each realization.

#corollary[
  A projectively unique $4$-polytope that is unobstructed and has $g_2 <= 1$ is one of the
  eleven polytopes of Shephard's list.
] <p7-cor-shephard>

#proof[
  For $g_2 = 0$ this is @p1-thm-seven. For $g_2 = 1$, @p7-thm-intro-unique (2) gives
  $f_0 + f_3 = 15$, and @p7-prop-D applies.
]

So a projectively unique $4$-polytope that is not in Shephard's list belongs to a prime class
with $g_2 >= 1$ (@p7-thm-intro-unique (1)), and either it is obstructed at every realization, or
$g_2 >= 2$ and $f_0 + f_3 = 14 + g_2$.
