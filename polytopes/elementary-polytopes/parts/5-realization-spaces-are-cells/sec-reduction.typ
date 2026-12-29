#import "notation.typ": *

= Reduction to the simplex by removal moves <p5-sec-reduction>

For $d = 4$ the results of this section are contained in @p2-sec-consequences, and we extend them to all dimensions. The arguments are written for all $d >= 4$, because those of Part II use the list of the pieces in dimension four. The proof of @p5-thm-reduction given here is shorter also in this case: neither the tree of pieces nor the class of the polars is needed. New for $d = 4$ is the rational isomorphism in @p5-thm-dense.

== Light elements <p5-sec-light>

Recall that a light element is a simple vertex or a facet that is a simplex. Two light elements are _far_ from each other if they are different and not adjacent, that is, two vertices do not form an edge, two facets do not share a ridge, and a vertex does not lie in a facet.

#theorem(name: [for $d = 4$ @p2-thm-light-far])[
  Let $P$ be an elementary $d$-polytope, $d >= 4$.
  + For every facet $T$ of $P$ that is a simplex there is a light element of $P$ far from $T$.
  + If $P$ is not a simplex, then $P$ has two light elements that are far from each other, and for every light element there is one that is far from it.
] <p5-thm-light>

#proof[
  (1) We use induction on $f_0$. Suppose first that $P$ has no section, so $P in BB_d$ (@p4-thm-classification). In the simplex take the vertex opposite to $T$. Let $P = E * K$ with $abs(E) = d - 3$. All vertices of $K$ have degree at least $4$, so $K$ has at least $8$ triangles by @p5-eq-euler. The facets of $P$ that are simplices are the $E * tau$ for the triangles $tau$ of $K$, since the facets $(E without {x}) * K$ are not simplices. Two of them share a ridge if and only if the triangles share an edge. So
  at least $8 - 1 - 3 = 4$ of them are far from $T$. Let $P = E * hyp(m)$. The facets that are simplices are the $E * T_i$. Two of them have $abs(E) + 1$ common vertices, fewer than the $abs(E) + m - 2$ vertices of a ridge of $T$. So all others are far from $T$.

  Now let $Sigma$ be a section of $P$ with the pieces $Q_1$, $Q_2$. The facet $T$ is not cut, so it is a facet of one piece, say of $Q_1$. By induction $Q_2$ has a light element $X$ far from $conv Sigma$. If $X$ is a vertex, then it is not in $Sigma$, so $P$ and $Q_2$ coincide near it, and it is simple in $P$. It is not in $T$. If $X$ is a facet of $Q_2$, then it shares no ridge with $conv Sigma$. So it is not a part of a cut facet (@p4-prop-cut (3)), and it is a facet of $P$. If $X$ and $T$ shared a ridge of $P$,
  this ridge would lie in $Q_1 inter Q_2 = conv Sigma$, and it would be a common ridge of $X$ and $conv Sigma$, a contradiction. For the same reason $X != T$.

  (2) If $P$ has no section, then $P$ is $E * K$ or $E * hyp(m)$ and has a facet that is a simplex. Use (1). Let $Sigma$ be a section of $P$. By (1) $Q_k$ has a light element $X_k$ far from $conv Sigma$, $k = 1, 2$. As above both are light elements of $P$. Two vertices strictly on different sides of $Sigma$ are not adjacent, a vertex strictly on side $1$ lies in no facet of $Q_2$, and if $X_1$, $X_2$ are facets, they share no ridge by the argument above. So $X_1$ and $X_2$ are far from each other. The last statement is
  (1) if the light element is a facet. For a simple vertex use (1) for $P^*$, which is also elementary.
]

== Moves of a piece are moves of the polytope <p5-sec-transfer>

#lemma(name: [transfer of moves; for $d = 4$ @p2-lem-transfer])[
  Let $Sigma$ be a section of the $d$-polytope $P$, $d >= 3$, with the pieces $Q_1$, $Q_2$, and let $Q_1$ be not a simplex.
  + Let $v in.not Sigma$ be a simple vertex of $Q_1$. Then $v$ is a simple vertex of $P$, and $Sigma$ is a section of $conv(vert P without {v})$ with the pieces $conv(vert Q_1 without {v})$ and $Q_2$.
  + Let $T != conv Sigma$ be a facet of $Q_1$ that is a simplex and shares no ridge with $conv Sigma$. Then $T$ is a facet of $P$. If no vertex in $T inter Sigma$ is simple in $P$, then the removal move of type II at $T$ transforms $P$ into a polytope with the section $Sigma$ and the pieces $Q'_1$ and $Q_2$, where $Q'_1$ is the result of the move at $T$ in $Q_1$.
] <p5-lem-transfer>

The hypothesis in (2) holds if the move at $T$ in $P$ is a flip. It cannot be omitted, by the example after @p2-lem-transfer.

#proof[
  (1) Near $v$ the polytopes $P$ and $Q_1$ coincide. So $v$ is simple in $P$, with the same set $N(v)$. Let $h = aff N(v)$, let $h^+$ be its closed half-space that contains $v$ and $h^-$ the other one. By @p4-cor-no-section (2), applied to $P$ and to $Q_1$,
  $ P' &:= conv(vert P without {v}) = P inter h^- , quad quad Q'_1 := conv(vert Q_1 without {v}) = Q_1 inter h^- , \ S &:= conv N[v] = P inter h^+ = Q_1 inter h^+ . $
  The hyperplane $aff Sigma$ supports $Q_1$, hence $S$. So $Q_2 inter S subset S inter aff Sigma$, and this is a face of $S$ that does not contain $v$, so it lies in $h$. As $Q_2 inter h^+ subset Q_2 inter S$, we have $Q_2 subset h^-$ and $P' = Q'_1 union Q_2$. The polytope $Q'_1$ is $d$-dimensional, since $Q_1$ is not a simplex, and it contains $conv Sigma$, since $v in.not Sigma$. So the relative interior of $conv Sigma$ is in the interior of
  $P'$, and no facet of $P'$ contains $Sigma$. A ridge of $conv Sigma$ lies in $partial P inter P' subset partial P'$, so in a facet of $P'$. So $Sigma$ is a section of $P'$ with the pieces $Q'_1$ and $Q_2$.

  (2) The facet $T$ of $Q_1$ is not a part of a cut facet, because such a part shares a ridge with $conv Sigma$. So $T$ is a facet of $P$.

  _The piece $Q'_1$._ Any two facets at a simple vertex share a ridge. So no $p in T inter Sigma$ is simple in $Q_1$. By @p5-eq-type-two the vertices of $Sigma$ are vertices of $Q'_1$. The facet $conv Sigma$ is not adjacent to $T$, so it is a facet of $Q'_1$ with exactly the vertices in $Sigma$. The facet of $Q'_1$ adjacent to it at a ridge $tau$ is the facet of $Q_1$ at $tau$, up to $w$ and lost vertices outside $Sigma$.

  _The vertex condition._ Let $M = M(Sigma)$, and consider the gluing $Gamma'$ of $Q'_1$ and $Q_2$ along $conv Sigma$ with the set $M$. Suppose that the vertex condition fails at $p in Sigma$. So all $d - 1$ ridges of $conv Sigma$ at $p$ are in $M$, and $p$ is simple in $Q'_1$ and in $Q_2$. By @p4-thm-gluing (1) the vertex condition holds for $P$, so $p$ is not simple in $Q_1$. So the move changes the number of the facets at $p$. Hence $p in T$, and $p$ lies in $d + 1$ facets of $Q_1$. In $P$ the vertex $p$ then
  lies in $(d + 1 - 1) + (d - 1) - (d - 1) = d$ facets: the facet $conv Sigma$ is omitted in both pieces, and $d - 1$ pairs of facets are united. So $p in T inter Sigma$ is simple in $P$, which is excluded.

  _Conclusion._ By @p4-thm-gluing (2) $Gamma'$ is the set of the facets of a polytope with the section $Sigma$ and the pieces $Q'_1$, $Q_2$. We compare it with the result of the move at $T$ in $P$, by @p5-eq-type-two. The facets of $Q_1$ adjacent to $T$ are not $conv Sigma$. They are the parts in $Q_1$ of the facets of $P$ adjacent to $T$, so $w$ lies in the same facets. A vertex of $T$ outside $Sigma$ is simple in $P$ if and only if it is simple in $Q_1$. A vertex in $T inter Sigma$ is simple neither in $Q_1$ nor in $P$. So the
  same vertices are deleted, and the two incidence structures agree.
]

== The reduction theorem <p5-sec-reduction-theorem>

For $d >= 4$ let $DD_0$ be the set of the following $d$-polytopes: the simplex, all iterated pyramids $E * K$ over $3$-polytopes $K$ with $abs(E) = d - 3$, where now $K$ may have a section, and all $E * hyp(m)$, $5 <= m <= d + 1$. For $n >= 1$ let $DD_n$ be the set of the $d$-polytopes with a section such that one piece is in $DD_0$ and the other one in $DD_(n - 1)$.

#lemma[
  Every elementary $d$-polytope, $d >= 4$, is in some $DD_n$.
] <p5-lem-chain>

#proof[
  We use induction on $f_0$. If $P$ has no section, then $P in BB_d subset DD_0$. Otherwise take the piece $B$ of @p5-lem-smallest. It is elementary and has no section, so $B in DD_0$. The other piece is elementary with fewer vertices than $P$. By induction it is in some $DD_(n - 1)$, so $P in DD_n$.
]

#theorem(name: [reduction to the simplex; for $d = 4$ @p2-thm-reduction])[
  Let $d >= 3$. A $d$-polytope is elementary if and only if finitely many removal moves transform it into the simplex. More precisely, from every elementary $d$-polytope other than the simplex one reaches by flips a polytope that has a removal move with $q >= 1$.
] <p5-thm-reduction>

#proof[
  "If" is @p5-lem-move-elementary. The "only if" part follows from the last statement, because a move with $q >= 1$ lowers $f_0 + f_(d - 1)$ and flips do not change it. For $d = 3$ the last statement is contained in @p5-sec-steps. Let $d >= 4$, and suppose that it fails for $P_0$. Let $cal(C)$ be the set of all polytopes that are reached from $P_0$ by removal moves. Then
  $ #block(width: 80%)[#align(center)[all removal moves of all members of $cal(C)$ are flips.]] $ <p5-eq-only-flips>
  All members of $cal(C)$ are elementary, and none is a simplex, since $lambda$ is constant on $cal(C)$. By @p5-lem-chain we can choose $P in cal(C) inter DD_n$ with $n$ minimal.

  _The case $n = 0$._ If $P = E * hyp(m)$, then after the move at $E * T_1$ the move at $E * T_2$ has $q = 1$ (@p5-lem-moves-hyp, @p5-lem-moves-pyramids), against @p5-eq-only-flips. If $P = E * K$, then $K$ is not a tetrahedron, and by @p5-sec-steps some sequence of removal moves of $K$ ends with a move with $q >= 1$. By @p5-lem-moves-pyramids it gives a sequence of moves of $P$ with the same $q$, a contradiction.

  _The case $n >= 1$._ Let $Sigma$ be a section of $P$ with the pieces $B in DD_0$ and $Q in DD_(n - 1)$.

  (a) _$B$ is a simplex,_ with the vertex $v in.not Sigma$. Then $v$ is simple in $P$, and the move at $v$ gives $Q$. So $Q in cal(C) inter DD_(n - 1)$, against the choice of $n$.

  (b) _$B = E * hyp(m)$._ We may assume $conv Sigma = E * T_m$. By @p5-lem-moves-hyp the facet $E * T_1$ of $B$ shares no ridge with $conv Sigma$. So it is a facet of $P$, and by @p5-eq-only-flips the move at it is a flip. By @p5-lem-transfer (2) the result $P_1$ has the section $Sigma$ with the pieces $B'$ and $Q$, where $B'$ is the result of the move in $B$. In $B'$ the vertex $12$ is simple, and it lies in the facet $E * T_2$, which is a simplex and shares no ridge with $conv Sigma$ (@p5-lem-moves-hyp). As $m >= 5$, we have
  $12 in.not Sigma$. So $12$ is simple in $P_1$, $E * T_2$ is a facet of $P_1$, and the move of $P_1$ at $E * T_2$ has $q >= 1$, against @p5-eq-only-flips.

  (c) _$B = E * K$, and $K$ is not a tetrahedron._ The facets $(E without {x}) * K$ of $B$ are not simplices. So $conv Sigma = E * tau$ for a triangle $tau$ of $K$. By @p2-lem-rooted there is a sequence of $tau$-far steps $K = K_0, K_1, ..., K_s$, where $K_s$ is a tetrahedron with the face $tau$. We claim that $cal(C)$ contains polytopes $P = R_0, ..., R_s$ such that $Sigma$ is a section of $R_i$ with the pieces $E * K_i$ and $Q$. Suppose that $R_i$ is found, $i < s$. By @p5-lem-far-steps the step from $K_i$ to $K_(i + 1)$ is a removal move of
  $E * K_i$ at a simple vertex outside $Sigma$, or at a facet that is a simplex and shares no ridge with $conv Sigma$. By @p5-lem-transfer it is a removal move of $R_i$, with a result $R_(i + 1)$ as claimed; for moves of type II the hypothesis in (2) holds by @p5-eq-only-flips. (The number $q$ of the move in $E * K_i$ can be positive, because facets of $E * K_i$ can be united with facets of $Q$. This does not matter.) So $R_s in cal(C)$ has the section $Sigma$ with a simplex and $Q in DD_(n - 1)$ as pieces, and (a) gives a contradiction.
]

Read backwards, the theorem says that every elementary $d$-polytope arises from the simplex by gluing one simplex at a time with the vertex condition, and polarity.

== Rational realizations are dense <p5-sec-dense>

#theorem[
  Let $P$ be an elementary $d$-polytope, $d >= 3$. Then there are numbers $k, n >= 0$ and a rational isomorphism
  $ XX(P) times pos^k tilde.equiv GL_(d + 1)(bb(R)) times pos^n $
  that is given in both directions by rational functions with rational coefficients. The realizations of $P$ with rational coordinates are dense in $RR(P)$.
] <p5-thm-dense>

That an elementary polytope has a rational realization at all was proved in @p4-thm-rational, and that they are dense, for $d = 4$, in @p2-sec-rational.

#proof[
  A cone over the simplex consists of a basis of $bb(R)^(d + 1)$ and positive multiples of the forms of the dual basis. So the first statement holds for the simplex with $k = 0$ and $n = d + 1$. In general it follows from @p5-thm-reduction and @p5-prop-cone-move by induction on the number of moves.

  The rational points are dense in $GL_(d + 1)(bb(R)) times pos^n$. The isomorphism maps rational points to rational points in both directions. So the rational points are dense in $XX(P) times pos^k$, and therefore in $XX(P)$. Let $(vb(w)_x)_x$ be a realization of $P$, and take a cone $(V, H)$ over $P$ with $vb(V)_x = (vb(w)_x, 1)$. There are rational cones $(V', H')$ arbitrarily near to $(V, H)$. The last coordinates of the $vb(V)'_x$ are near $1$. If we divide $vb(V)'_x$ by its last coordinate, we obtain a rational
  realization of $P$ near the given one.
]
