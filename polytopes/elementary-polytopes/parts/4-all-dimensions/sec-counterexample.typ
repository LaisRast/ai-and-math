#import "notation.typ": *
#import "fig-spindle.typ": fig-spindle

= Triangulated 2-faces: a counterexample and what remains true <p4-sec-counterexample>

== An elementary 4-polytope with a graph that needs six colours <p4-sec-the-example>

We give the counterexample to @p4-conj-colour (2) in dimension $4$. It is a polytope $P$ with $14$ vertices and rational coordinates. The argument has three parts, and each of them can be checked by hand.
+ _The faces._ We list the $16$ facets of $P$ and all its $2$-faces (@p4-lem-example). Six of the $2$-faces are quadrilaterals, the others are triangles. So $P$ has $40$ edges, $46$ bars and $14$ vertices, and $g_2 (P) = 46 - 4 dot 14 + 10 = 0$.
+ _The triangulation._ We choose one diagonal in each quadrilateral and read off the graph of the $46$ bars.
+ _The colouring._ The graph contains two copies of the Moser spindle, a graph with seven nodes that needs four colours. Three more nodes $r$, $f$, $F$ are joined to these copies such that in a colouring with five colours $r$, $f$ and $F$ would have the same colour. But $f F$ is a bar.

In this section the capital letters $A, B, E, F, G$ denote vertices. Let $P subset bb(R)^4$ be the convex hull of the following $14$ points. We write $(x, y, z, t)$ for the coordinates.
#align(center, table(
  columns: 3, align: left, stroke: none, inset: (x: 10pt, y: 3pt),
  $vb(p) = (3, 0, 0, 0)$, $vb(a) = (1, 1, 1, 1)$, $vb(A) = (1, 1, 1, -1)$,
  $vb(q) = (0, 0, 0, 0)$, $vb(b) = (1, 1, 0, 2)$, $vb(B) = (1, 1, 0, -2)$,
  $vb(r) = (0, 3, 0, 0)$, $vb(e) = (0, 2, 0, 1)$, $vb(E) = (0, 2, 0, -1)$,
  $vb(s) = (0, 0, 3, 0)$, $vb(f) = (1, 0, 0, 3)$, $vb(F) = (1, 0, 0, -3)$,
  [], $vb(g) = (0, 1, 1, 1)$, $vb(G) = (0, 1, 1, -1)$,
))
The reflection $t |-> -t$ is a symmetry of $P$. It fixes $p, q, r, s$ and exchanges $a, b, e, f, g$ with $A, B, E, F, G$; we call the image of a set its _mirror image_.

#lemma[
  $P$ is a $4$-polytope with the $14$ points as vertices. It has $16$ facets: the ten facets in @p4-tab-facets and the mirror images of the last six. Its $f$-vector is $(14, 40, 42, 16)$. Exactly six of its $2$-faces are not triangles. They are the quadrilaterals, given in cyclic order,
  $ b f e r, quad e g s r, quad B F E r, quad E G s r, quad f p F q, quad e q E r . $
  In particular $g_2(P) = 0$.
] <p4-lem-example>

#figure(
  table(
    columns: (auto, auto, ..(1.35em,) * 14),
    align: (left, left, ..(center,) * 14),
    inset: (x: 2.6pt, y: 3.4pt),
    [facet], [linear function $>= 0$], ..("p", "q", "r", "s", "a", "b", "e", "f", "g", "A", "B", "E", "F", "G").map(x => $#math.italic(x)$),
    ..(
      ($Z$, $z$, (0, 0, 0, 3, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1)),
      ($X$, $x$, (3, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0)),
      ($Y$, $y$, (0, 0, 3, 0, 1, 1, 2, 0, 1, 1, 1, 2, 0, 1)),
      ($S$, $3 - x - y - z$, (0, 3, 0, 0, 0, 1, 1, 2, 1, 0, 1, 1, 2, 1)),
      ($D_1$, $3 - y - z - t$, (3, 3, 0, 0, 0, 0, 0, 0, 0, 2, 4, 2, 6, 2)),
      ($D_2$, $9 - 3x - 2y - 2z - 2t$, (0, 9, 3, 3, 0, 0, 3, 0, 3, 4, 8, 7, 12, 7)),
      ($D_3$, $6 - 2x - 2y - z - t$, (0, 6, 0, 3, 0, 0, 1, 1, 2, 2, 4, 3, 7, 4)),
      ($D_4$, $9 - 3x - y - 3z - 2t$, (0, 9, 6, 0, 0, 1, 5, 0, 3, 4, 9, 9, 12, 7)),
      ($D_5$, $6x + y + z - 2t$, (18, 0, 3, 3, 6, 3, 0, 0, 0, 10, 11, 4, 12, 4)),
      ($D_6$, $3x + y - t$, (9, 0, 3, 0, 3, 2, 1, 0, 0, 5, 6, 3, 6, 2)),
    ).map(row => (row.at(0), row.at(1), ..row.at(2).map(v => if v == 0 { table.cell(fill: lightblue)[*0*] } else { [#v] }))).flatten()
  ),
  caption: [Ten facets of $P$. A row gives the values of a linear function at the $14$ vertices; the facet consists of the vertices with the value $0$. The facets $Z$, $X$, $Y$, $S$ are their own mirror images. The mirror images $overline(D)_i$ of $D_1, ..., D_6$ belong to the functions with $-t$ in place of $t$.],
) <p4-tab-facets>

#figure(
  table(
    columns: 2, align: left, inset: (x: 6pt, y: 3.6pt),
    [facet], [its $2$-faces, each with the other facet that contains it],
    [$Z = p q r b e f B E F$], [$b p r$ ($D_3$), $b f p$ ($D_2$), $e f q$ ($D_5$), $b f e r$ ($D_1$), their mirror images ($overline(D)_3, overline(D)_2, overline(D)_5, overline(D)_1$), $f p F q$ ($Y$), $e q E r$ ($X$)],
    [$X = q r s e g E G$], [$e g q$ ($D_5$), $g q s$ ($D_6$), $e g s r$ ($D_1$), their mirror images ($overline(D)_5, overline(D)_6, overline(D)_1$), $e q E r$ ($Z$)],
    [$Y = p q s f F$], [$f q s$ ($D_6$), $f p s$ ($D_4$), their mirror images ($overline(D)_6, overline(D)_4$), $f p F q$ ($Z$)],
    [$S = p r s a A$], [$a p r$ ($D_3$), $a p s$ ($D_4$), $a r s$ ($D_1$), their mirror images ($overline(D)_3, overline(D)_4, overline(D)_1$)],
    [$D_1 = r s a b e f g$], [$a f s$ ($D_4$), $a b f$ ($D_2$), $a b r$ ($D_3$), $a r s$ ($S$), $e f g$ ($D_5$), $f g s$ ($D_6$), $b f e r$ ($Z$), $e g s r$ ($X$)],
    [$D_2 = p a b f$], [$a f p$ ($D_4$), $a b p$ ($D_3$), $a b f$ ($D_1$), $b f p$ ($Z$)],
    [$D_3 = p r a b$], [$a b p$ ($D_2$), $a b r$ ($D_1$), $a p r$ ($S$), $b p r$ ($Z$)],
    [$D_4 = p s a f$], [$a f p$ ($D_2$), $a f s$ ($D_1$), $a p s$ ($S$), $f p s$ ($Y$)],
    [$D_5 = q e f g$], [$f g q$ ($D_6$), $e f g$ ($D_1$), $e g q$ ($X$), $e f q$ ($Z$)],
    [$D_6 = q s f g$], [$f g q$ ($D_5$), $f g s$ ($D_1$), $g q s$ ($X$), $f q s$ ($Y$)],
  ),
  caption: [The $2$-faces of $P$. The rows for the mirror images $overline(D)_i$ are the mirror images of the rows for $D_i$.],
) <p4-tab-two-faces>

#proof[
  _The facets._ The entries of @p4-tab-facets are computed directly from the coordinates; they are non-negative. So each row defines a face of $P$. In each row the vertices with the value $0$ affinely span the hyperplane; it is enough to check this on five sets, since $D_2, ..., D_6$ have four vertices each:
  $ Z: vb(q), vb(p), vb(r), vb(b); quad X: vb(q), vb(r), vb(s), vb(e); quad Y: vb(q), vb(p), vb(s), vb(f); quad S: vb(p), vb(r), vb(s), vb(a); quad D_1: vb(r), vb(s), vb(a), vb(b); $
  these sets, and the vertices of $D_2, ..., D_6$, are affinely independent. For example, for $Z$, $X$ and $Y$ the point $vb(q)$ is the origin, and the other three points are linearly independent. So we have $16$ facets. The points are vertices of $P$: we have
  $ {p} = Z inter Y inter S, quad {q} = X inter Y inter Z, quad {r} = X inter Z inter S, quad {s} = X inter Y inter S, \
    {a} = D_1 inter D_2 inter D_3 inter D_4, quad {b} = Z inter D_1 inter D_2 inter D_3, quad {e} = Z inter X inter D_1 inter D_5, \
    {f} = Z inter Y inter D_1, quad {g} = X inter D_1 inter D_5 inter D_6, $
  and the other five points are mirror images.

  _The $2$-faces._ For each pair of facets in @p4-tab-two-faces the intersection of the two sets of vertices is the set given there. It contains three points that are not on a line; so it is a $2$-face. Those with four elements are quadrilaterals with the cyclic orders given above, because the diagonals intersect in relative interior points:
  $ (vb(b) + vb(e)) / 2 = (vb(f) + vb(r)) / 2 , quad (3 vb(e) + vb(s)) / 4 = (3 vb(g) + vb(r)) / 4 , quad (vb(f) + vb(F)) / 2 = (vb(p) + 2 vb(q)) / 3 , quad (vb(e) + vb(E)) / 2 = (2 vb(r) + vb(q)) / 3 . $
  _The lists are complete._ In each row of @p4-tab-two-faces every edge of one of the listed polygons is an edge of exactly one other polygon in the row. So the set of the listed $2$-faces of a facet contains with every $2$-face all $2$-faces of the facet adjacent to it, and by @p4-sec-faces, applied to the facet, it is the set of all its $2$-faces. All other facets that contain them are in the list of the $16$ facets. So this list contains with every facet all adjacent facets, and by @p4-sec-faces it is complete.

  _Numbers._ The numbers of $2$-faces of $Z$, $X$, $Y$, $S$ are $10$, $7$, $5$, $6$; that of $D_1$ is $8$, and $D_2, ..., D_6$ have $4$ each. Every $2$-face lies in two facets. So $2 f_2 = 28 + 2 (8 + 20) = 84$ and $f_2 = 42$. Euler's formula gives $f_1 = f_0 + f_2 - f_3 = 40$. With the six quadrilaterals there are $46$ bars, and $g_2(P) = 46 - 4 dot 14 + 10 = 0$.
]

#theorem[
  Let $Tr$ be the triangulation of the $2$-faces of the polytope $P$ with the diagonals
  $ b e, quad g r, quad B E, quad G r, quad f F, quad q r . $
  The graph $Gr(P, Tr)$ is not $5$-colourable. Its chromatic number is $6$. So @p4-conj-colour (2) is false for $d = 4$.
] <p4-thm-counterexample>

#fig-spindle() <p4-fig-spindle>

#proof[
  The six pairs are diagonals of the six quadrilaterals of @p4-lem-example, one in each. By @p4-tab-two-faces the following pairs are bars, see @p4-fig-spindle.

  - The pairs $a b$, $a p$, $b p$; $a s$, $p s$; $e g$, $e q$, $g q$; $g s$, $q s$; and $b e$. Let $H$ be the graph on ${a, b, p, s, e, g, q}$ with these $11$ edges.
  - The vertex $r$ is joined to all seven vertices of $H$: by the edges $a r$, $b r$, $p r$, $r s$, $e r$ and the diagonals $g r$, $q r$.
  - The vertex $f$ is joined to all seven vertices of $H$, by the edges $a f$, $b f$, $f p$, $f s$, $e f$, $f g$, $f q$.
  - The mirror images of these pairs. Let $H'$ be the mirror image of $H$, a graph on ${A, B, p, s, E, G, q}$. So $r$ and $F$ are joined to all vertices of $H'$.
  - The pair $f F$.

  _$H$ is not $3$-colourable._ In a colouring with three colours $b$ and $s$ have the same colour, because both are joined to $a$ and $p$, and $a p$ is a bar. In the same way $e$ and $s$ have the same colour, because both are joined to the two ends of the bar $g q$. So $b$ and $e$ have the same colour, but $b e$ is a bar.

  _$Gr(P, Tr)$ is not $5$-colourable._ Suppose that there is a colouring with five colours. If $r$ and $f$ have different colours, then only three colours remain for the vertices of $H$, which are all joined to $r$ and $f$; this is impossible. So $r$ and $f$ have the same colour. By symmetry $r$ and $F$ have the same colour. So $f$ and $F$ have the same colour, but $f F$ is a bar.

  _A colouring with six colours_ is given by the classes ${r, f}$, ${F}$, ${b, s, B}$, ${a, g, A, G}$, ${p, q}$, ${e, E}$. No two elements of a class are joined by a bar: the bars are the pairs listed above. Indeed, these are $25$ pairs without the mirror images; five of them, $p s$, $q s$, $p r$, $r s$, $q r$, are their own mirror images; so with $f F$ they are $2 dot 25 - 5 + 1 = 46$ pairs, which is the number of all bars. None of $r f$, $b s$, $b B$, $s B$, $a g$, $a A$, $a G$, $g A$, $g G$, $A G$, $p q$, $e E$ is among them.
]

The graph $H$ is known as the _Moser spindle_, after [MM61]. Kalai uses it in [Kal13] as an example of a stress-free graph in the plane that is not $3$-colourable; it is planar. The pair $p q$ is not a bar in @p4-thm-counterexample: the segment is a diagonal of the quadrilateral $f p F q$, but $Tr$ uses the other diagonal.

#remark[
  _The structure of $P$._ The set $Sigma = {p, q, r, s}$ is a section of $P$: its triples lie in the facets $Z$, $X$, $Y$, $S$, and no facet contains it. The hyperplane $t = 0$ cuts $P$ into the polytope $Q = conv(a, b, e, f, g, p, q, r, s)$ and its mirror image. No triangle of $Sigma$ is a face of $P$, so $P$ is the gluing of $Q$ and its mirror image along $p q r s$ with $m = 4$. In $Q$ the segments $p q$ and $q r$ are edges. In $P$ they are diagonals of quadrilaterals. The triangulation $Tr$ uses the diagonal $q r$, but in $f p F q$ it uses the
  diagonal $f F$, which crosses the section. The bars in $Q$ without $p q$ still force that $r$ and $f$ have the same colour, the mirror image forces the same for $r$ and $F$, and the bar $f F$ contradicts this.
] <p4-rem-structure>

#computation[
  Two programs that have no code in common, `code/part-4/counterexample.py` and `code/part-4/counterexample_second.py`, start from the $14$ points and confirm @p4-lem-example and @p4-thm-counterexample. The first one also compares @p4-tab-facets, @p4-tab-two-faces and the list of bars in the proof with the coordinates, entry by entry, and shows the last of the following statements. Both show the others.
  - removing any one of the $46$ edges from $Gr(P, Tr)$ makes it $5$-colourable;
  - of the $2^6 = 64$ triangulations of the $2$-faces of $P$ only $Tr$ gives a graph that is not $5$-colourable;
  - $P$ has $12$ sections, and none of them is compatible with $Tr$;
  - the rows of the $46$ bars in the rigidity matrix have rank $46$. This is a second proof of $g_2 (P) = 0$, by @p4-thm-rigid.
] <p4-comp-example>

== All dimensions <p4-sec-all-dimensions>

#theorem[
  For every $d >= 4$ and every $n >= d + 10$ there is an elementary $d$-polytope with $n$ vertices and a triangulation $Tr$ of its $2$-faces without new vertices such that $Gr(P, Tr)$ is not $(d + 1)$-colourable. For $n >= d + 11$ the polytope can be chosen such that it is not a pyramid. So @p4-conj-colour (2) is false for every $d >= 4$.
] <p4-thm-counterexample-all>

#proof[
  Let $P$ and $Tr$ be as in @p4-thm-counterexample. The $2$-faces of a pyramid $a * C$ are those of $C$ and triangles. So $Tr$ is also a triangulation of the $2$-faces of $P_0 = pyr^(d - 4)(P)$, and its graph arises from $Gr(P, Tr)$ by adding $d - 4$ nodes that are joined to all other nodes. So the chromatic number is $6 + (d - 4) = d + 2$. The polytope $P_0$ is elementary by @p4-lem-pyramid and has $14 + (d - 4) = d + 10$ vertices.

  The facet $D_2$ of $P$ is a tetrahedron, so $P_0$ has a facet that is a simplex. Glue a $d$-simplex along a simplex facet with $M = emptyset$. The vertex condition holds, and the new polytope is elementary by @p4-thm-gluing. Since $M = emptyset$, all facets of the simplex $conv Sigma$ are faces of the new polytope, and these contain all pairs of elements of $Sigma$, because $d >= 4$. So all pairs in $Sigma$ are edges. By @p4-lem-section (4) no $2$-face is divided, and all $2$-faces of $P_0$ are $2$-faces of the new polytope. The new $2$-faces are triangles. So $Tr$ has exactly one extension to a triangulation of all $2$-faces, and its graph contains
  $Gr(P_0, Tr)$. The new polytope has again facets that are simplices, and we can repeat this. This gives all $n >= d + 10$.

  Let $R$ be the result of at least one such gluing, and $w$ the last vertex added. It has exactly $d$ neighbours, and $R$ has more than $d + 1$ vertices, so $w$ is not an apex. If another vertex were an apex, then all other vertices of $R$, more than $d$, would lie in one facet, and this facet would contain $w$. But the facets that contain $w$ are simplices with $d$ vertices. So $R$ is not a pyramid.
]

#corollary(name: "depends on the four colour theorem")[
  No elementary $4$-polytope has a graph that contains $Gr(P, Tr)$ of @p4-thm-counterexample as a subgraph.
] <p4-cor-not-contained>

#proof[
  Its graph would be $5$-colourable by @p4-thm-colour.
]

In particular, it is not possible in general to deform an elementary polytope $P$ to another elementary polytope in which all bars of a given triangulation of the $2$-faces are edges. This would have been a way to derive @p4-conj-colour (2) from (1).

== What remains true <p4-sec-what-remains>

By @p4-thm-colour every elementary polytope has at least one triangulation of its $2$-faces with a $(d + 1)$-colourable graph. By the proof of that theorem, for the building blocks in $BB_d$ this holds for all triangulations. We give some more cases in which @p4-conj-colour (2) holds. The first is @p4-prop-compatible. It implies: _if $P$ is an elementary $d$-polytope with the smallest number of vertices that has a triangulation $Tr$ of its $2$-faces such that $Gr(P, Tr)$ is not $(d + 1)$-colourable, then no section of $P$ is compatible with $Tr$._

#proposition(name: "depends on the four colour theorem")[
  Let $P$ be an elementary $4$-polytope with a triangulation $Tr$ of its $2$-faces, and let $v$ be a vertex that is joined by bars to all other vertices. Then $Gr(P, Tr)$ is $5$-colourable.
] <p4-prop-cone-vertex>

#proof[
  Let $D$ be the graph of the bars that do not contain $v$. We show that $D$ is planar. Then it is $4$-colourable by the four colour theorem, and $v$ gets a fifth colour. A bar is regarded as a segment. Realize the vertex figure $P \/ v$ in a hyperplane $h$, and let $pi$ be the map that maps a point $vb(z) != vb(v)$ of $P$ to the point in which the ray from $vb(v)$ through $vb(z)$ meets $h$. It is continuous.

  (a) _Let $x y$ be a bar in $D$. Then $pi$ maps the segment $x y$ injectively into the $2$-sphere $partial(P \/ v)$._ The vertices $v$, $x$, $y$ are pairwise related, because $v$ is joined to $x$ and $y$ by bars. By @p4-thm-triples they lie in a common $3$-face, that is, a facet of $P$. So the segment lies in a facet that contains $v$, and its image is in $partial (P \/ v)$. The points $vb(v)$, $vb(x)$, $vb(y)$ are three vertices of $P$, so they are not on a line, and $pi$ is injective on the segment.

  (b) _Two bars of $D$ have at most an end in common._ A bar is an edge, or its relative interior lies in the relative interior of a $2$-face. Diagonals of the same $2$-face in $Tr$ do not cross. So the relative interiors of two different bars are disjoint, and they contain no vertices.

  (c) _Let $vb(m)$ and $vb(m)'$ be points of bars in $D$ with $pi(vb(m)) = pi(vb(m)')$. Then $vb(m) = vb(m)'$._ Let $l$ be the ray from $vb(v)$ through $vb(m)$ and $vb(m)'$, and let $vb(m)_0$ be its last point in $P$. We show that $vb(m) = vb(m)_0$; the same proof gives $vb(m)' = vb(m)_0$. Suppose that $vb(m) != vb(m)_0$. Then $vb(m)$ is a relative interior point of the segment $l inter P$. Let $Theta$ be the smallest face of $P$ that contains $vb(m)$. It contains the whole segment (@p4-sec-faces), so $v in Theta$. Let $x y$ be a bar in $D$ that contains $vb(m)$.
  - If $vb(m)$ is a vertex, then $Theta = {vb(m)}$, which does not contain $v$.
  - If $vb(m)$ is a relative interior point of $x y$ and $x y$ is an edge of $P$, then $Theta = x y$. But $v != x, y$.
  - If $vb(m)$ is a relative interior point of $x y$ and $x y$ is a diagonal of a $2$-face $R$, then $Theta = R$. So $v in R$. If $R$ has $r$ vertices, then $v$ is joined by bars to the $r - 3$ vertices of $R$ that are not adjacent to it in $R$. These bars are diagonals of $R$ in $Tr$. Since $Tr$ uses exactly $r - 3$ diagonals of $R$, all of them contain $v$. But $x y$ does not.

  All cases are impossible.

  By (a), (b) and (c), $pi$ is a continuous injective map from the union of the bars in $D$ to a $2$-sphere, and this union is a drawing of the graph $D$ in which different edges have at most ends in common. So $D$ is planar.
]

#proposition[
  Let $P$ be the prism over a $(d-1)$-simplex, $d >= 3$. For every triangulation $Tr$ of the $2$-faces of $P$ without new vertices the graph $Gr(P, Tr)$ is $(d + 1)$-colourable.
] <p4-prop-prism>

The prism is elementary: it has $2 d$ vertices, $2 binom(d, 2) + d$ edges and $binom(d, 2)$ quadrilaterals as its only $2$-faces that are not triangles, so $g_2 = 3 binom(d, 2) + d - 2 d^2 + binom(d + 1, 2) = 0$.

#proof[
  Let $a_i$, $b_i$, $i = 1, ..., d$, be the vertices, with the edges $a_i a_j$, $b_i b_j$ and $a_i b_i$. For $i != j$ exactly one of the diagonals $a_i b_j$ and $a_j b_i$ of the quadrilateral $a_i a_j b_j b_i$ is a bar. Write $i -> j$ if it is $a_i b_j$. This defines a tournament on ${1, ..., d}$. Every tournament has a Hamiltonian path; this is a theorem of Rédei [Réd34]. Indeed, let $i_1 -> ... -> i_k$ be a path through all nodes but $j$. If $i_l -> j$ for no $l$, put $j$ at the beginning. Otherwise put $j$ directly after the last $i_l$ with $i_l -> j$. So after renumbering $1 -> 2 -> ... -> d$. Give $a_i$ the colour $i$ and $b_i$ the colour $i + 1$. The only pairs of different vertices with the same colour are $a_(i + 1)$, $b_i$ for $i = 1, ..., d - 1$. This pair is not a bar, because
  $a_i b_(i + 1)$ is one.
]

#proposition(name: "Kalai [Kal13]")[
  Let $P$ be an elementary $d$-polytope, $d >= 3$, with a triangulation $Tr$ of its $2$-faces. Then $Gr(P, Tr)$ is $2d$-colourable.
] <p4-prop-two-d>

Kalai states this in a comment in [Kal13] for stress-free geometric graphs in $bb(R)^d$, with the reason that such a graph has a vertex of degree at most $2 d - 1$. We give the argument.

#proof[
  Let $W$ be a non-empty set of vertices and $b$ the number of the bars with both ends in $W$. The rows of these bars are linearly independent (@p4-thm-rigid). They lie in the space of the velocity fields on $W$, which has dimension $d abs(W)$, and are orthogonal to the $d$-dimensional space of the constant fields. So $b <= d abs(W) - d < d abs(W)$, and some vertex in $W$ has at most $2 d - 1$ neighbours in $W$. So one can order the vertices such that each has at most $2 d - 1$ neighbours before it, and colour them in this order.
]

#question[
  For $d >= 4$ let $chi(d)$ be the largest chromatic number of a graph $Gr(P, Tr)$, where $P$ is an elementary $d$-polytope and $Tr$ a triangulation of its $2$-faces. By @p4-thm-counterexample-all and @p4-prop-two-d, $d + 2 <= chi(d) <= 2 d$. What is $chi(d)$? Is $chi(d) - d$ bounded?
] <p4-q-chi>

For stress-free geometric graphs in $bb(R)^d$ in general, Kalai expects the bound $2 d$ to be best possible, but writes that this is not certain [Kal13].
For $d = 4$ the number $chi(4)$ is $6$, $7$ or $8$. We have not searched systematically for graphs $Gr(P, Tr)$ that need $d + 3$ colours.

#question[
  What is the smallest number of vertices of an elementary $4$-polytope that has a triangulation $Tr$ of its $2$-faces such that $Gr(P, Tr)$ is not $5$-colourable?
] <p4-q-smallest>

By @p4-thm-counterexample it is at most $14$. By a computation it is at least $10$, if the list of the $4$-polytopes with at most nine vertices that we used is complete (@p4-comp-small).
