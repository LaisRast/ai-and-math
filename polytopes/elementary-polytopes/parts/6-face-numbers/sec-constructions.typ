#import "notation.typ": *

= Constructions <p6-sec-constructions>

#definition[
  An elementary $4$-polytope is _extendable_ if it has a tetrahedral facet $T$ with an edge that lies in at least four facets. It is _extendable in both directions_ if it has such a facet $T$ and also a simple vertex $v in.not T$ that lies in a $2$-face with at least four vertices.
] <p6-def-extendable>

The second property is invariant under polarity: tetrahedral facets and simple vertices are exchanged, and so are edges of $T$ in at least four facets and $2$-faces at $v$ with at least four vertices.

#lemma[
  Let $P$ be an elementary $4$-polytope with the point $(x, y, z)$.
  + If $P$ is extendable, there are extendable elementary $4$-polytopes with the points $(x, y, z) + delta$ for $delta = (0, 6, 0), (0, 3, 3), (0, 0, 6)$.
  + If $P$ is extendable in both directions, there are elementary $4$-polytopes with the same property and with the points $(x, y, z) + delta$ for $delta = (6, 0, 0), (0, 6, 0), (0, 0, 6), (0, 3, 3), (3, 0, 3)$.
] <p6-lem-extend>

#proof[
  (1) Glue a simplex with the new vertex $w$ to $T$, with $m <= 2$ merged triangles; the vertex condition holds. Let $e subset T$ be an edge in $r >= 4$ facets. An edge of $T$ that lies in $r'$ facets of $P$ and in $j$ merged triangles lies in $r' + 1 - j$ facets of the new polytope. For a triangle $tau$ of $T$ that is not merged, the tetrahedron on $tau union {w}$ is a facet.
  - $m = 0$: $delta = (0, 6, 0)$. Take a triangle $tau$ that contains $e$.
  - $m = 1$: $delta = (0, 3, 3)$. An edge of $T$ that is not in the merged triangle lies in at least four facets afterwards, and it is contained in triangles $tau$ that are not merged.
  - $m = 2$, where the two triangles that contain $e$ are merged: $e$ lies in $r - 1 >= 3$ facets afterwards, so no edge is lost and $delta = (0, 0, 6)$. The edge of $T$ opposite to $e$ lies in at least four facets, and it is contained in the two triangles that are not merged.

  (2) For the first three vectors use (1). The new tetrahedral facet is contained in $T union {w}$, so it does not contain $v$. The vertex $v in.not T$ remains simple, and its $2$-face remains or becomes larger. For $(6, 0, 0)$ and $(3, 0, 3)$ use the polar, and $(0, 0, 6)$ is its own mirror image.
]

#lemma[
  The following are the facets of elementary $4$-polytopes that are extendable in both directions, with the given $T$ and $v$.
  #figure(kind: "none", supplement: none, table(
    columns: 4, align: (center, left, center, center),
    table.header[$(x, y, z)$][facets][$T$][$v$],
    [$(1, 1, 2)$], [the pyramid with the apexes $4$, $5$ over the square $0123$: \ $01234$, $01235$, $0145$, $1245$, $2345$, $0345$], [$0145$], [$2$],
    [$(2, 2, 4)$], [$02345$, $0134$, $012356$, $12456$, $1345$, $0146$, $0246$], [$0134$], [$2$],
    [$(3, 6, 3)$], [$12356$, $02357$, $013567$, $01267$, $0124$, $0234$, $1234$, $0134$, $2567$], [$0124$], [$5$],
    [$(3, 3, 6)$], [$1234$, $023567$, $0135$, $0124567$, $01347$, $1236$, $1356$, $2347$], [$1234$], [$0$],
    [$(6, 6, 0)$], [$123457$, $023467$, $013456$, $0123$, $012567$, $4568$, $4578$, $4678$, $5678$], [$4568$], [$0$],
  ))
] <p6-lem-seeds>

#proof[
  The first one is a two-fold pyramid. Each of the others is reduced to the simplex if one removes simple vertices, one after the other: $2, 3$ for the second one, $4, 0, 1$ for the third, $0, 4, 2$ for the fourth and $0, 1, 2, 3$ for the fifth. So it is an iterated gluing of simplices, and by the gluing theorem it exists and is elementary. The points and the properties of $T$ and $v$ are read off from the lists. The polytopes were found with a program, and the lists were checked by another one (@p6-comp-seeds).
]

#proposition[
  Every point of $HH$ with $(x, y) != (0, 0)$ is the point of an elementary $4$-polytope.
] <p6-prop-existence>

#proof[
  Let $HH_0$ be as in the proof of @p6-lem-semigroup. We use @p6-lem-extend.

  _$x equiv 1$ or $x equiv 2 mod 3$._ The points are those of $(1, 1, 2) + HH_0$ and $(2, 2, 4) + HH_0$, respectively. Start from the first, respectively the second, polytope in @p6-lem-seeds and use (2).

  _$x equiv 0 mod 3$ and $x, y > 0$._ Let $(x, y, z) = (3 p, 3 q, 3 s)$ with $p, q >= 1$. If $p$ and $q$ are odd, then $s >= 2$ is even, and the point is $(3, 3, 6)$ plus a sum of the vectors $(6, 0, 0)$, $(0, 6, 0)$, $(0, 0, 6)$. If $p$ is odd and $q$ is even, then $s$ is odd, and the point is $(3, 6, 3)$ plus such a sum. If $p$ is even and $q$ is odd, take polars. If both are even, then $s$ is even and the point is $(6, 6, 0)$ plus such a sum.

  _$x = 0$ and $y = 3 q > 0$._ Then $q + s$ is even. The gluings of two simplices with $m = 0$ and $m = 1$ have the points $(0, 6, 0)$ and $(0, 3, 3)$. They are extendable: an edge of the seam outside the merged triangle lies in $3 + 3 - 2 = 4$ facets, and it lies in a tetrahedral facet. If $q >= 2$, the point is $(0, 6, 0)$ plus a sum of $(0, 6, 0)$, $(0, 3, 3)$ and $(0, 0, 6)$. If $q = 1$, it is $(0, 3, 3)$ plus a multiple of $(0, 0, 6)$. Use (1). The case $y = 0$ is polar.
]
