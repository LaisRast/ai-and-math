#import "notation.typ": *

= Facets and vertex figures of elementary polytopes <p4-sec-facets>

The facets and the vertex figures of an elementary $d$-polytope are elementary $(d-1)$-polytopes. We ask two questions: when does a section of a facet extend to a section of the polytope (@p4-sec-extend), and which elementary $(d-1)$-polytopes are facets of an elementary $d$-polytope in a non-trivial way (@p4-sec-which-facets)? Both answers use the classification. We use the following observation several times.

#lemma[
  Let $S$ be a section of a $d$-polytope $P$, $d >= 4$, and let $F$ be a facet with vertices strictly on both sides of $S$. Then $tau = S inter F$ has $d - 1$ elements and is a section of $F$, with the pieces $F inter Q_1$ and $F inter Q_2$, where $Q_1$, $Q_2$ are the pieces of $P$ at $S$.
] <p4-lem-trace>

#proof[
  By @p4-prop-cut (3) $tau$ is a ridge of $conv S$ and $F inter aff S = conv tau$. No edge of $F$ joins the two sides (@p4-lem-section (4)), so the graph of $F$ without the $d - 1 = dim F$ vertices of $tau$ is not connected, and $tau$ is a section of $F$ by @p4-prop-separators. In $aff F$ the hyperplane $aff tau$ is $aff F inter aff S$. So the pieces are $F inter Q_1$ and $F inter Q_2$.
]

We say that $S$ _cuts_ $F$, and we call $tau$ the _trace_ of $S$ on $F$.

== Sections of facets <p4-sec-extend>

In @p4-rem-extend we have seen that a section of a facet need not be a part of a section of $P$. In the examples the section contains two vertices that are not adjacent. The next theorem says that this is the only obstruction.

#theorem[
  Let $P$ be an elementary $d$-polytope, $d >= 4$, $F$ a facet of $P$, and $Sigma$ a section of $F$ whose elements are pairwise adjacent. Then there is a vertex $w in.not F$ such that $Sigma union {w}$ is a section of $P$.
] <p4-conj-extend>

#proof[
  We use induction on $f_0 (P)$.

  _$P$ has no section._ We show that then $F$ has no section with pairwise adjacent elements. By @p4-thm-classification, $P$ is a simplex, and then $F$ has no section, or $P = E * B$ as in @p4-lem-blocks (2). If $F = (E without {x}) * B$ with $x in E$, then $F$ has no section by @p4-lem-pyramid (2). Let $F = E * B'$ with a facet $B'$ of $B$. If $B = hyp(m)$, $m >= 5$, then $B'$ is a simplex or $hyp(m - 1)$, and $F$ has no section by @p4-lem-blocks (1) for $m >= 6$ and because the graph of the octahedron is $4$-connected for $m = 5$, together with @p4-lem-pyramid (2). If $B$ is a $3$-polytope, then $B'$ is a polygon and $abs(E) = d - 3 >= 1$. A set of $d - 1$ vertices of $F$ that
  separates the graph of $F$ contains $E$, because an apex is adjacent to all other vertices, and two vertices of the polygon $B'$ that separate its graph. These are not adjacent.

  _$P$ has a section $S$._ Let $Q_1$, $Q_2$ be the pieces. They are elementary and have fewer vertices than $P$. Suppose first that $S$ does not cut $F$, say $F subset Q_1$. Then $F$ is a facet of $Q_1$, and the edges of $P$ in $Q_1$ are edges of $Q_1$. By induction there is a vertex $w in.not F$ of $Q_1$ such that $Sigma union {w}$ is a section of $Q_1$. By @p4-lem-sections-of-pieces (1) it is a section of $P$. Now suppose that $S$ cuts $F$, with the trace $tau$. If $Sigma = tau$, let $w$ be the element of $S without tau$. Let $Sigma != tau$. No edge joins the two sides of $S$, so $Sigma$ is contained in one of
  the pieces of $F$ at $tau$, say in $F inter Q_1$, which is a facet of $Q_1$. By @p4-lem-sections-of-pieces (1), applied to the $(d-1)$-polytope $F$, $Sigma$ is a section of $F inter Q_1$. By induction there is a vertex $w$ of $Q_1$ outside $F$ such that $Sigma union {w}$ is a section of $Q_1$, and so of $P$.
]

#corollary[
  Let $F$ be a facet of an elementary $d$-polytope $P$, $d >= 4$. If all $2$-faces of $F$ are triangles, then every section of $F$ is contained in a section of $P$.
]

#proof[
  The elements of a section of $F$ are pairwise related in $F$, so here they are adjacent.
]

#remark[
  The vertex $w$ need not be unique. Let $Sigma$ be a set of $d - 1$ elements, $d >= 4$, and start with the simplex on $Sigma union {w, w'}$. Glue a simplex with the new vertex $p$ onto the facet $Sigma union {w}$, with $M = emptyset$, and then a simplex with the new vertex $q$ onto the facet $Sigma union {w'}$, with $M = {Sigma}$. In the result $P$ the set $F = Sigma union {p, q}$ is a facet, $Sigma$ is a section of it, and $Sigma union {w}$ and $Sigma union {w'}$ are sections of $P$.
]

For arbitrary sections of facets the proof gives the following description of the exceptions.

#proposition[
  Let $P$ be an elementary $d$-polytope, $d >= 4$, $DD$ a decomposition of $P$, and $Sigma$ a section of a facet $F$ of $P$ that is crossed by no trace on $F$ of an element of $DD$. Then
  - there is a vertex $w in.not F$ such that $Sigma union {w}$ is a section of $P$, or
  - there is a final piece $Z = E * K$ of $DD$ with a $3$-polytope $K$ such that $F inter Z = E * B'$ for a $2$-face $B'$ of $K$, and $Sigma = E union {p, q}$, where $p$, $q$ are vertices of $B'$ that are not adjacent in $B'$.
]

#proof[
  We use induction on the number of elements of $DD$. If $DD = emptyset$, then $P in BB_d$, and by the first part of the proof of @p4-conj-extend the only sections of facets are those in the second case. Let $S in DD$. The other elements of $DD$ in $Q_k$ are a decomposition of $Q_k$. If $S$ does not cut $F$, then $F$ is a facet of a piece, say of $Q_1$, and we use the induction hypothesis for $Q_1$. If $Sigma$ is the trace of $S$, then the first case holds with the element $w$ of $S without Sigma$. If $S$ cuts $F$ and $Sigma$ is not the trace of $S$, then by assumption $Sigma$ lies in one piece of $F$, say in $F inter Q_1$, and it is a section of this facet of $Q_1$. The traces on $F inter Q_1$ of the elements of $DD$ in $Q_1$ are their traces on $F$. So we can use the
  induction hypothesis for $Q_1$. As before, sections of $Q_1$ are sections of $P$.
]

For vertex figures the corresponding statement is simpler.

#proposition[
  Let $P$ be an elementary $d$-polytope, $d >= 4$, and $v$ a vertex.
  + Let $Sigma'$ be a section of $P \/ v$. Then ${v} union Sigma'$ is a section of $P$ if and only if the elements of $Sigma'$ are pairwise related in $P$.
  + Let $F_1, ..., F_(d - 1)$ be facets of $P$ that contain $v$ such that the $F_i \/ v$ are a dual section of $P \/ v$ and any two of the $F_i$ share a ridge. Then there is a facet $G$ of $P$ with $v in.not G$ such that $F_1, ..., F_(d - 1), G$ are a dual section of $P$.
]

#proof[
  (1) The elements of $Sigma'$ are neighbours of $v$. A facet of $P$ that contains ${v} union Sigma'$ would give a facet of $P \/ v$ that contains $Sigma'$. So the claim is @p4-thm-cliques. (2) This is @p4-conj-extend for the polar $P^*$, which is elementary by @p4-thm-polar, and its facet $v^*$, whose polar is $P \/ v$.
]

The condition in (1) is needed: $hyp(d + 1)$ has no section, but its vertex figures are prisms over $(d-2)$-simplices, and these have sections (@p4-ex-prism).

== Which polytopes are facets <p4-sec-which-facets>

Every elementary $(d - 1)$-polytope $F$ is a facet of an elementary $d$-polytope, namely of the pyramid over $F$. Are there others?

#theorem[
  Let $d >= 4$, and let $F$ be an elementary $(d-1)$-polytope. There is an elementary $d$-polytope that has a facet of the type of $F$ and is not the pyramid over this facet, if and only if
  #block(inset: (left: 1em))[
    (a) $F$ has a facet that is a simplex, or \
    (b) $F$ has a section with at least two vertices of $F$ strictly on each side.
  ]
] <p4-thm-facets>

The proof takes the rest of this subsection. The question is different from the classical one on "nonfacets" [PS67], where _all_ facets of a polytope are required to have the same given type.

#proof(title: [Proof of "if"])[
  (a) Let $rho$ be a facet of $F$ that is a simplex. The pyramid $e * F$ has the simplex facet $e * rho$. Glue a simplex with a new vertex $z$ onto it, with $M = emptyset$. The vertex condition holds, so the result $P$ is an elementary $d$-polytope. It has the facet $F$, and $e, z in.not F$.

  (b) Let $tau$ be such a section of $F$, $F^1$ and $F^2$ the pieces, and $A$ the set of all $a in tau$ such that $tau without {a}$ is not a face of $F$. The pieces are not simplices. Take new points $w$, $w'$, the pyramids $Q_1 = w * F^1$ and $Q_2 = w' * F^2$, and a simplex $Z$ with the vertex set $tau union {w, w'}$. Put $S = tau union {w}$ and $S' = tau union {w'}$. For a ridge $tau without {a}$ of $conv tau$ let $rho_a^k$ be the facet of $F^k$ other than $conv tau$ that contains it.

  _First gluing._ Let $P_1$ be the gluing of $Q_1$ and $Z$ along $S$ with $M_1 = {S without {a} : a in A}$. The vertex condition can fail only at $w$, because $tau$, a ridge of $conv S$ that contains all other vertices, is not in $M_1$. But $w$ is not simple in $w * F^1$, since $F^1$ has more than $d$ facets. So $P_1$ exists and is elementary. Its facets are $F^1$, $conv S'$, the pyramids $w * rho$ over the facets $rho$ of $F^1$ that are neither $conv tau$ nor $rho_a^1$ with $a in A$, the unions $w * rho_a^1 union Z without {a}$ for $a in A$, and the simplices on $Z without {a}$ for $a in tau without A$.

  _Second gluing._ Let $P$ be the gluing of $P_1$ and $Q_2$ along $S'$ with $M_2 = {tau} union {S' without {a} : a in A}$. If the vertex condition fails at $w'$, then $w'$ is simple in $w' * F^2$, which is impossible, since $F^2$ is not a simplex. Suppose that it fails at $v in tau$. Then $tau without {v} subset A$. By @p4-thm-gluing (1) the vertex condition holds for the gluing of $F^1$ and $F^2$ along $tau$ that gives $F$. So $v$ is not simple in $F^1$ or not simple in $F^2$. In the second case $v$ lies in at least $d$ facets of $F^2$, and in at least $d + 1$ facets of $Q_2$. In the first case $v$ lies in at least $d - 1$ facets $rho != conv tau$ of $F^1$. The $w * rho$ are
  contained in different facets of $P_1$, and these contain $w$. Together with $F^1$ and $conv S'$ there are at least $d + 1$ facets of $P_1$ that contain $v$. So in both cases $v$ is not simple in both polytopes, and the vertex condition holds. So $P$ exists and is elementary.

  _The facet._ The facets of $P_1$ and $Q_2$ across $tau$ from $conv S'$ are $F^1$ and $F^2$. Since $tau in M_2$, their union $Fh$ is a facet of $P$. It is cut by the section $S'$. By @p4-lem-trace $tau$ is a section of $Fh$ with the pieces $F^1$ and $F^2$. Let $a in tau$. The ridge $tau without {a}$ of $conv tau$ is not a face of $Fh$ if and only if some facet of $P$ other than $Fh$ contains both $rho_a^1$ and $rho_a^2$. For $a in A$ this is so: the facet of $P_1$ across $S' without {a}$ from $conv S'$ contains $w * rho_a^1$, and it is united with the facet $w' * rho_a^2$ of $Q_2$. For $a in.not A$ the only facets of $P$ that contain $rho_a^1$ are $Fh$ and
  $w * rho_a^1$, and the latter does not contain $rho_a^2$. So $Fh$ is the gluing of $F^1$ and $F^2$ along $tau$ with the set of the ridges $tau without {a}$, $a in A$. By @p4-thm-gluing (1) this is $F$. Since $w$ and $w'$ are not in $Fh$, $P$ is not the pyramid over $Fh$.
]

For the converse we need a count that is used again in the next subsection.

#lemma[
  Let $Z = E * hyp(m)$, $m >= 5$, be a piece of a decomposition $DD$ of a polytope $Y$ of dimension $n = abs(E) + m - 1$. Let $i != l$, and suppose that $S_i = E * T_i$ and $S_l = E * T_l$ are in $DD$, that all their ridges are in $M_Y (S_i)$ and $M_Y (S_l)$, respectively, and that behind each of them, seen from $Z$, there is only a simplex. Then the vertex $i l$ lies in at most $n - 1$ facets of $Y$. So this is impossible.
] <p4-lem-hypersimplex-star>

#proof[
  The simplex facets of $Z$ are the $E * T_k$. The vertex $i l$ lies in $T_k$ only for $k = i, l$. So no other elements of $DD$ in $partial Z$ contain it, and the final pieces that contain it are $Z$ and the simplices $D_i$ and $D_l$ behind $S_i$ and $S_l$. Let $D_i$ have the vertices $S_i union {v}$. A facet of $D_i$ that contains $i l$ and is not $conv S_i$ is $conv(D_i without {a})$ with $a in S_i$, $a != i l$. Let $H$ be the facet of $Z$ across the ridge $S_i without {a}$ from $conv S_i$. It is not in $DD$, because the intersection $S_i inter (E * T_k) = E union {i k}$ has only $n - m + 2 < n - 1$ elements. Since $S_i without {a} in M_Y (S_i)$, the facet of $Y$ that contains
  $D_i without {a}$ contains $H$ too. So every facet of $Y$ that contains $i l$ contains a facet of $Z$ that contains $i l$ and is not $conv S_i$ or $conv S_l$. The number of all facets of $Z$ at $i l$ is $abs(E) + m = n + 1$: they are $(E without {x}) * hyp(m)$, $E * T_i$, $E * T_l$ and $E * O_k$ with $k != i, l$. So $i l$ lies in at most $n - 1$ facets of $Y$. But every vertex of $Y$ lies in at least $n$ facets.
]

#proof(title: [Proof of "only if"])[
  Suppose that neither (a) nor (b) holds. So $F$ has no simplex facet, and for every section $tau$ of $F$ there is a side with only one vertex $v$. Then $N_F (v) subset tau$, and since $v$ has at least $d - 1 = abs(tau)$ neighbours, $v$ is a simple vertex of $F$ and $tau = N_F (v)$. For every section $tau$ of $F$ we fix one such vertex $v = v_tau$. Let $P$ be an elementary $d$-polytope with the facet $F$. We show by induction on $f_0(P)$ that $P$ is the pyramid over $F$.

  _Step 0: $P$ has no section._ If $P$ is a simplex, then $F$ has simplex facets. So let $P = E * B$ as in @p4-lem-blocks (2). If $F = (E without {x}) * B$, then $P = x * F$. Otherwise $F = E * B'$ with a facet $B'$ of $B$, and $F$ has a simplex facet: if $B'$ is a polygon, take $E * k$ for an edge $k$ of $B'$; if $B' = O_j$, take $E * (T_i inter O_j)$ with $i != j$; and if $B' = T_j$, then $F$ is a simplex. So this case does not occur.

  _Step 1: $P$ has a section $S$ that does not cut $F$._ Then $F$ is a facet of a piece $Q_1$ of $P$ at $S$, and by induction $Q_1 = w * F$. The facet $conv S$ of $Q_1$ is not $F$, so it is $w * rho$ for a facet $rho$ of $F$, and $rho$ is a simplex, a contradiction.

  _Step 2: $P$ has a section, and every section of $P$ cuts $F$._ Let $DD$ be a decomposition of $P$; it is not empty, and its final pieces are in $BB_d$. Let $S in DD$, $tau = S inter F$ its trace, $v = v_tau$, and $S = tau union {w_S}$. For $a in tau$ let $rho_a$ be the facet of $F$ that contains $v$ and $tau without {a}$ but not $a$; it exists, because $v$ is simple. Let $G_a$ be the facet of $P$ with $G_a inter F = rho_a$. Since $rho_a$ is not a simplex, it has a vertex different from $v$ and not in $tau$. This vertex is on the other side of $tau$. So $S$ cuts $G_a$, and $G_a inter S$ has $d - 1$ elements. It contains $tau without {a}$ and not $a$. So
  $ G_a inter S = S without {a} , quad "in particular" w_S in G_a , quad quad "for all" a in tau . $ <p4-eq-facets-at-v>
  So $S without {a} in M(S)$ for all $a in tau$, and also $tau in M(S)$, because $S$ cuts $F$. The part of $P$ on the side of $S$ that contains $v$ lies in the half-spaces that belong to $S$, $F$ and the $G_a$. Their boundaries are the $d + 1$ facet hyperplanes of the simplex $conv(S union {v})$, by @p4-eq-facets-at-v. So
  $ "the part of" P "on the side of" S "that contains" v "is the simplex" conv(S union {v}) . $ <p4-eq-corner>

  Let $Z$ be a final piece and $S in DD$ a facet of $Z$, with $tau$, $v$, $w_S$ as above. We look at the facet of $Z$ across $tau$ from $conv S$. Since $tau in M(S)$, the only facet of $P$ that contains $tau$ is $F$. So by @p4-lem-tree (1) the facet across $tau$ is $F inter Z$ or $conv S'$ with $S' in DD$, $tau subset S'$.

  (i) _The second case does not occur._ Let $S' = tau union {w'}$. The trace of $S'$ is $tau$, so the vertex $v$ is the same for $S$ and $S'$, and by @p4-eq-facets-at-v, for $S$ and for $S'$, all $G_a$, $a in tau$, contain $v$, $w_S$ and $w'$. In $aff F$ the $d - 1$ hyperplanes $aff rho_a$ have only the point $vb(v)$ in common, because $v$ is simple in $F$. So the intersection of the $d - 1$ hyperplanes $aff G_a$ meets $aff F$ in one point, and it is a line. It contains the three different vertices $v$, $w_S$, $w'$ of $P$, a contradiction.

  So the traces of the elements of $DD$ are pairwise different. They are sections of $F$ (@p4-lem-trace), and they do not cross: if a trace $S inter F$ separated two elements of $S' inter F$, then $S$ would separate two elements of $S'$. The pieces of $F$ at the traces are the sets $F inter Z$. So we can apply @p4-lem-tree to $F$ and the traces. In particular $F_Z = F inter Z$ is a facet of every final piece $Z$, and for every $S in DD$ in the boundary of $Z$ it is adjacent to $conv S$ along the trace of $S$.

  (ii) _Good pieces._ We call $Z$ _good_ if $Z$ is a pyramid over $F_Z$, that is, if $Z$ is a simplex or $Z = E * B$ and $F_Z = (E without {x}) * B$. Then $Z = w * F_Z$ with one vertex $w$, and $w_S = w$ for all $S in DD$ in the boundary of $Z$. We show in (iii) that all final pieces are good. Then $w$ is the same vertex for all pieces, because the tree of the pieces is connected. Every facet $G != F$ of $P$ meets some piece $Z$ in a facet of $Z$. It is neither $F_Z$ nor $conv S$ with $S in DD$, so it is a facet of $w * F_Z$ that contains $w$. So $F$ is the only facet of $P$ that does not contain $w$, and $P = w * F$ (@p4-sec-faces).

  (iii) _There are no other pieces._ Suppose that $Z = E * B$ is not good. So $F_Z = E * B'$ with a facet $B'$ of $B$. For $S in DD$ in the boundary of $Z$ the simplex $conv(S union {v})$ of @p4-eq-corner is not on the side of $Z$, because $Z$ is not a simplex. So it is a final piece, and it is the only one behind $S$. Hence the final pieces are $Z$ and one simplex for each $S in DD$, and all elements of $DD$ lie in the boundary of $Z$.

  _Let $B = hyp(m)$, $m >= 5$._ The simplex facets of $Z$ are the $E * T_i$. If $B' = T_j$, then for $S = E * T_i$ in $DD$ the set $S inter F_Z = E union {i j}$ has $d - m + 2 < d - 1$ elements, against the adjacency along $tau$. So $B' = O_j$. The polytope $F_Z$ has the simplex facets $sigma_i = E * (T_i without {i j})$, $i != j$. We claim that $E * T_i in DD$ for all $i != j$. Otherwise $sigma_i$ is not the trace of an element of $DD$: an element of $DD$ with this trace is some $E * T_l$ with $l != i$, and it does not contain $sigma_i$. So by @p4-lem-tree (1), applied to $F$ and the traces of $DD$, $sigma_i = rho inter Z$ for a facet $rho$ of $F$. Since $rho$ is not a simplex, it has
  vertices outside $Z$, so it is cut by the trace of some $E * T_l$ in $DD$, $l != i$. It meets this trace in $d - 2$ elements, which lie in $sigma_i inter (E * T_l) = E union {i l}$. But this set has only $d - m + 2 < d - 2$ elements, a contradiction. This proves the claim. By @p4-eq-facets-at-v all ridges of $E * T_i$ are in $M(E * T_i)$. Since $m >= 5$, there are $i, l != j$ with $i != l$, and @p4-lem-hypersimplex-star gives a contradiction.

  _Let $B = K$ be a $3$-polytope._ Then $B'$ is a polygon. The simplex facets of $Z$ are the $E * T$ for the triangles $T$ of $K$. Let $S = E * T$ be an element of $DD$, with the trace $tau$ and $v = v_tau$. Since $tau = S inter F_Z$ has $d - 1$ elements, $T inter B'$ is an edge $a b$, and $T = {a, b, w}$ with $w in.not B'$. So $tau = E union {a, b}$. Let $c != a$ be the other neighbour of $b$ in $B'$, and let $B''$ be the $2$-face of $K$ other than $T$ that contains the edge $b w$.

  _$c in.not B''$._ Otherwise $B'' inter B' = {b, c}$, and at the vertex $b$ the $2$-face $T$ is adjacent to $B''$ and $B'$, and these two are adjacent to each other. So $b$ lies in only three $2$-faces of $K$, against @p4-lem-blocks (3).

  _$G_a inter Z = E * B''$._ The facet $E * B''$ of $Z$ is not in $DD$: otherwise $B''$ is a triangle that contains $b$, $w$ and an edge of $B'$. This edge contains $b$, and it is not $a b$, because $B'' != T$; so it is $b c$, against $c in.not B''$. So $E * B'' = G inter Z$ for a facet $G$ of $P$, and $G$ contains $E union {b, w} = S without {a}$. This is an element of $M(S)$, so $G$ is the only facet of $P$ that contains it, and $G = G_a$ by @p4-eq-facets-at-v.

  _$S'' = E * {b, c, w''} in DD$ for the triangle ${b, c, w''}$ of $K$ on the other side of $b c$._ Let $vb(o)$ be a relative interior point of $conv(E union {b}) = conv(tau without {a})$. The trace $tau$ cuts $rho_a$. So by @p4-prop-cut (3) for $F$ the point $vb(o)$ is a relative interior point of $rho_a$, and
  $ rho_a "is the only facet of" F "that contains" vb(o) . $ <p4-eq-only-rho>
  The set $E union {b, c}$ is a facet of $F_Z$. Suppose that it is not the trace of an element of $DD$. Then by @p4-lem-tree (1) for $F$ it lies in a facet of $F$. This facet contains $vb(o)$, so it is $rho_a$. Hence $c in rho_a subset G_a$, and $c in G_a inter Z = E * B''$, a contradiction. So $E union {b, c}$ is the trace of an element $S''$ of $DD$. It has the form $E * T''$ with a triangle $T''$ of $K$ that contains $b c$.

  _The facets of $F$ that contain $b$._ An element of $DD$ is $E * T'$ with a triangle $T'$ that meets $B'$ in an edge, and it contains $b$ only if this edge is $a b$ or $b c$. So only $S$ and $S''$ contain $b$. The parts of $F$ that contain $b$ are therefore $F_Z$, $conv(tau union {v})$ and $conv(tau'' union {v''})$, where $tau'' = E union {b, c}$ is the trace of $S''$ and $v'' = v_(tau'')$. Every facet of $F$ that contains $b$ contains a facet of one of these three parts that contains $b$ and is not $conv tau$ or $conv tau''$. For $F_Z$ these are the $(E without {x}) * B'$, $x in E$. For $conv(tau union {v})$ they are $v * (tau without {a})$, which lies in $rho_a$, and
  $v * (tau without {x})$ for $x in E$, which lies in $rho_x$. Since $tau$ cuts $rho_x$, this facet of $F$ contains also the facet of $F_Z$ across $tau without {x}$ from $conv tau$, which is $(E without {x}) * B'$. For $conv(tau'' union {v''})$ and $x in E$ we obtain in the same way a facet of $F$ that contains $(E without {x}) * B'$, so again $rho_x$. The last facet to consider is $v'' * (tau'' without {c}) = v'' * (E union {b})$. It contains $vb(o)$, so it lies in $rho_a$ by @p4-eq-only-rho. So $b$ lies in at most $abs(E) + 1 = d - 2$ facets of $F$. But $F$ has dimension $d - 1$, a contradiction.

  So all final pieces are good.
]

== Polytopes that are facets only of their pyramids <p4-sec-exceptional>

Let $n >= 3$. We call an elementary $n$-polytope $F$ _exceptional_ if every elementary $(n+1)$-polytope with a facet $F$ is the pyramid over $F$. By @p4-thm-facets this holds if and only if $F$ has no simplex facet and every section of $F$ has a side with only one vertex $v$; then the section is $N(v)$, and $v$ is simple. For $n = 3$ there are many examples.

#proposition[
  Let $L$ be a simple $3$-polytope, not a tetrahedron, such that the graph of $L^*$ is $4$-connected. Then $L$ is exceptional. In particular, every elementary $4$-polytope that has a cube or a dodecahedron as a facet is the pyramid over this facet.
] <p4-prop-cube-dodecahedron>

#proof[
  A triangle of $L$ would be a simple vertex of $L^*$, and by @p4-cor-no-section $L^*$ would have a section. So $L$ has no triangle. Let ${x_1, x_2, x_3}$ be a section of $L$, and let $R_i$ be a $2$-face that contains the two $x_j$ with $j != i$. The three faces are different, because no $2$-face contains the section. Two of them have a vertex in common, so they have an edge in common, since $L$ is simple. So $R_1$, $R_2$, $R_3$ correspond to three pairwise adjacent vertices of $L^*$. They are not a section of $L^*$, so they lie in a common $2$-face of $L^*$. So $R_1$, $R_2$, $R_3$ have a vertex $v$ in common, and they are the three $2$-faces at $v$. The vertex $x_1$ is in the edge
  $R_2 inter R_3$ and so on. None of the $x_i$ is $v$: if for example $x_1 = v$, then $R_1$ contains the whole section. So the section is $N(v)$.

  The graphs of the octahedron and the icosahedron are $4$-connected.
]

In dimension $n >= 4$ there are only few more.

#theorem[
  Let $n >= 4$. The exceptional elementary $n$-polytopes are exactly the following:
  - $E * L$ with $abs(E) = n - 3$ and an exceptional $3$-polytope $L$, that is, a $3$-polytope without triangles in which every section is the set of neighbours of a simple vertex;
  - $E * hyp(t)^*$ with $5 <= t <= n + 1$ and $abs(E) = n - t + 1$.
] <p4-thm-exceptional>

#proof[
  _These polytopes are exceptional._ The facets of $E * L$ are $(E without {x}) * L$ and the $E * R$ for the $2$-faces $R$ of $L$. None is a simplex. The sections are $E union N_L (v) = N(v)$ (@p4-lem-pyramid (2)).

  Let $t >= 5$. The facets of $hyp(t)^*$ are the polars of the vertex figures of $hyp(t)$, which are prisms over $(t-3)$-simplices. So they are bipyramids over simplices and not simplices. Let $z_i$ and $v_i$ be the vertices of $hyp(t)^*$ that correspond to the facets $O_i$ and $T_i$ of $hyp(t)$. By @p4-sec-hypersimplex any two of the $z_i$ are adjacent, $v_i$ is adjacent to the $z_k$ with $k != i$, and no two of the $v_i$ are adjacent. Let $U$ be a section, that is, a set of $t - 1$ vertices that separates the graph. The $z_k$ that are not in $U$ are pairwise adjacent, so there is a component that contains only vertices $v_i$. If $v_i$ is in it, then $U$ contains the $t - 1$ vertices $z_k$,
  $k != i$, so $U = N(v_i)$. So $hyp(t)^*$ has the required properties. For $E * hyp(t)^*$ use @p4-lem-pyramid (2) as before; its facets $(E without {x}) * hyp(t)^*$ and $E * F'$ are not simplices.

  _There are no others._ Let $F$ be an exceptional elementary $n$-polytope. All elements of $BB_n$ have simplex facets or are pyramids $E * K$ over a $3$-polytope $K$; and $K$ has a triangle, as shown in the proof of @p4-cor-polar. So all elements of $BB_n$ have simplex facets, and $F$ has a section. Let $DD$ be a decomposition of $F$, and $S = N(v) in DD$. The part of $F$ on the side of $v$ is the simplex $conv(S union {v})$. All $n$ facets of $F$ that contain $v$ are not simplices. So each of them has a vertex on the other side of $S$ and is cut by $S$, and $M(S)$ consists of all ridges of $conv S$. The simplex $conv(S union {v})$ is a final piece and an end of the
  tree of pieces. So every edge of this tree has an end that is a leaf, and the tree is a star: there is a final piece $Z in BB_n$ with facets $conv S_i$, $i in I$, that are simplices, such that $DD = {S_i : i in I}$, $I != emptyset$, and behind $S_i$ there is only a simplex with a vertex $v_i$.

  _$Z = E * hyp(m)$, $m >= 5$._ Suppose that a facet $E * T_i$ of $Z$ is not in $DD$. Then it is $G inter Z$ for a facet $G$ of $F$. Since $G$ is not a simplex, it is cut by some element $E * T_l$ of $DD$, $l != i$, and meets it in $n - 1$ elements. They lie in $(E * T_i) inter (E * T_l) = E union {i l}$, which has only $n - m + 2 <= n - 3$ elements, a contradiction. So all $E * T_i$ are in $DD$. This contradicts @p4-lem-hypersimplex-star.

  _$Z = E * K$ with a $3$-polytope $K$, $abs(E) = n - 3$._ Let $x in E$. The only facet of $Z$ that does not contain $x$ is $(E without {x}) * K$. The facet of the simplex $conv(S_i union {v_i})$ that does not contain $x$ meets $S_i$ in the ridge $S_i without {x}$. This is in $M(S_i)$, and the facet of $Z$ across it is $(E without {x}) * K$. So all these facets are parts of the same facet of $F$, and it is the only facet of $F$ that does not contain $x$. So all $x in E$ are apexes of $F$, and $F = E * L$ with a $3$-polytope $L$. If $T$ were a triangle of $L$, then $E * T$ would be a simplex facet of $F$. If $Sigma$ is a section of $L$, then $E union Sigma$ is a section of $F$, so it
  is $N_F (v)$ for a simple vertex $v$ of $F$, and $v in L$, $Sigma = N_L (v)$. So $L$ is exceptional by @p4-thm-facets.

  _$Z$ is a simplex_ with the vertices $z_0, ..., z_n$ and $S_i = Z without {z_i}$ for $i in I subset {0, ..., n}$. Put $t = abs(I) >= 1$. Since all ridges of the $S_i$ are in $M(S_i)$, the facets of $F$ are
  $ G_(i l) = Z without {z_i, z_l} union {v_i, v_l} quad (i, l in I, i != l) quad "and" quad H_j = Z without {z_j} union {v_i : i in I} quad (j in.not I) . $
  A vertex $z_k$ with $k in.not I$ lies in $binom(t, 2) + n - t$ of them, and a vertex $z_k$ with $k in I$ in $binom(t - 1, 2) + n + 1 - t$. Both numbers are at least $n$. If $t <= n$, there is a $k in.not I$, and the first number gives $binom(t, 2) >= t$, so $t >= 3$; then the second gives $binom(t - 1, 2) >= t - 1$, so $t >= 4$. If $t = n + 1$, then $t >= 5$. For $j in.not I$ the only facet that does not contain $z_j$ is $H_j$, so $z_j$ is an apex. So $F = {z_j : j in.not I} * F_0$, where $F_0$ is a polytope of dimension $t - 1$ with the vertices $z_i$, $v_i$, $i in I$, and the facets ${v_i, v_l} union {z_k : k in I without {i, l}}$. In $hyp(t)$ the vertex $i l$
  lies in the facets $T_i$, $T_l$ and $O_k$, $k != i, l$. So $F_0 = hyp(t)^*$. For $t >= 5$ this is the second family. For $t = 4$, $F_0$ is the cube, which is an exceptional $3$-polytope, and $F$ belongs to the first family.
]

#corollary[
  Let $d >= 4$, and let $Q$ be an elementary $(d-1)$-polytope. The following are equivalent.
  - Every elementary $d$-polytope with a vertex $v$ such that $P \/ v = Q$ is a pyramid with apex $v$.
  - $Q^*$ is exceptional; that is, $Q = E * L^*$ with an exceptional $3$-polytope $L$, or $d >= 5$ and $Q = E * hyp(t)$ with $5 <= t <= d$.
] <p4-cor-vertex-figures>

#proof[
  By @p4-thm-polar $P$ is elementary if and only if $P^*$ is. We have $P \/ v = Q$ if and only if the facet $v^*$ of $P^*$ is $Q^*$, and $v$ is an apex of $P$ if and only if $P^*$ is the pyramid over $v^*$. The polar of a pyramid over $B$ is a pyramid over $B^*$. For $d >= 5$ use @p4-thm-exceptional for $n = d - 1$; for $d = 4$ the second condition is the definition.
]

For example, if an elementary $4$-polytope has an octahedron or an icosahedron as a vertex figure, then it is the pyramid over it. An elementary $d$-polytope, $d >= 5$, with a vertex figure $hyp(d)$ is the pyramid over $hyp(d)$.

#remark[
  Let $F$ be as in @p4-thm-facets. If $F$ is not a pyramid, then "not the pyramid over $F$" means the same as "not a pyramid": if $P = a * C$ and $F != C$ is a facet of $P$, then $F$ is a pyramid with apex $a$. If $F$ has a simplex facet, then the polytope $P$ in the proof of (a) is not a pyramid. Indeed, the facets that contain $z$ are simplices with $d$ vertices. If $z$ were an apex, then $e$ and $F$ would lie in one facet, and if another vertex were an apex, then all other vertices, more than $d$, would lie in a facet that contains $z$. If $F$ is a pyramid without simplex facets that satisfies (b), then we do not know whether there is always an elementary polytope with the facet $F$ that
  is not a pyramid.
] <p4-rem-non-pyramid>
