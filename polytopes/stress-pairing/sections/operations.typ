#import "../preamble.typ": *

= Connected sums and removal of a simple vertex <sec-operations>

There are two operations that make a $4$-polytope smaller: cutting it along a tetrahedron into the
two summands of a connected sum, and removing a simple vertex or, dually, a tetrahedral facet. We
show that the pairing is compatible with both. Since @thm-perfect holds for every
$4$-polytope, this is not needed for its proof; the statements on the spaces $S(P^*)$ below use
@thm-perfect.

== The statement <sec-ops-statement>

#proposition[
  + _Connected sum along a tetrahedron._ Let a hyperplane $Pi$ meet $P$ in a tetrahedron
    $Delta$ that is spanned by four vertices of $P$ and is not a facet of $P$, and let every
    facet of $P$ lie on one side of $Pi$, that is, in one of the two closed half-spaces. Then
    $Pi$ cuts $P$ into two polytopes $Q_1$ and $Q_2$; the facets of $Q_i$ are $Delta$ and the
    facets of $P$ in $Q_i$, and the triangles and edges of $Delta$ are faces of $P$. Use for
    $Q_1, Q_2$ the cones in the same $W$ with the same orientation. Then
    $S(P) = S(Q_1) plus.o S(Q_2)$, $S(P^*) = S(Q_1^*) plus.o S(Q_2^*)$, and
    $ lk_P = lk_(Q_1) plus.o lk_(Q_2) . $
    If $Q_2$ is given in another position and glued by a linear map $g$, the second summand gets
    the factor $sign(det g)$, by @prop-inv.
  + _Removal of a simple vertex._ Let $v$ be a simple vertex of $P$, $P$ not a simplex, and
    $Q = conv("vert" P without {v})$; its facets are the tetrahedron $Delta$ spanned by the four
    neighbours of $v$, the facets of $P$ not through $v$, and $conv(F without {v})$ for the
    facets $F$ through $v$ that are not tetrahedra. Use for $Q$ the cone spanned by the
    $vb(V)_i$, $i != v$, in the same $W$ with the same orientation. Then
    $S_T (P) = S_(T') (Q)$ as spaces of matrices, for a triangulation $T$ that cuts off $v$ in
    every $2$-face through $v$ and the induced triangulation $T'$ (the row and the column of
    $v$, which are $0$, are deleted); so $S(P) = S(Q)$ by @lem-tri (2). There is a linear
    isomorphism $S(P^*) -> S(Q^*)$, $M |-> M'$, and
    $ lk_P (L, M) = lk_Q (L, M') . $
  + _Removal of a tetrahedral facet._ Let $F$ be a tetrahedral facet of $P$, $P$ not a simplex,
    and $Q$ the polytope with the cone
    ${ vb(x) in W : H_j (vb(x)) >= 0 "for all facets" F_j != F }$; so
    $Q^* = conv("vert" P^* without {F})$, and (2) applies to $P^*$, $Q^*$ and the simple vertex
    $F$ of $P^*$, with the cones in $W^*$ and the orientation $o^*$. Then $S(P^*) = S(Q^*)$,
    there is a linear isomorphism $S(P) -> S(Q)$, $L |-> L'$, and
    $ lk_P (L, M) = lk_Q (L', M) . $
] <prop-ops>

The hypothesis on the facets in (1) does not follow from "$Pi inter P = Delta$, and the six
edges of $Delta$ are edges of $P$": let $P = conv(a, b, c, d, x, y)$ with $x, y$ on the two
sides of the hyperplane $Pi$ through $a, b, c, d$ and the segment $x y$ through the relative
interior of the triangle $a b c$; then $conv(a, b, c, x, y)$ is a facet of $P$ that is cut by
$Pi$. The removal of a simple vertex in (2) is shown in @fig-removal.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let a = ((-1.7, 0), (1.7, 0.15), (0.35, -0.95))
    let v = (0.05, 1.75)
    line(..a, close: true, fill: lblue, stroke: none)
    line(a.at(0), a.at(2), a.at(1), stroke: 0.6pt)
    line(a.at(0), a.at(1), stroke: (thickness: 0.6pt, dash: "dotted"))
    for p in a {
      line(v, p, stroke: 0.9pt)
    }
    // further edges at the a_i: not collinear with the edges v a_i
    let further = ((-0.12, -0.55), (0.12, -0.55), (-0.3, -0.45))
    for (p, d) in a.zip(further) {
      line(p, (p.at(0) + d.at(0), p.at(1) + d.at(1)), stroke: 0.6pt + gray)
    }
    for p in a { circle(p, radius: 0.055, fill: black) }
    circle(v, radius: 0.055, fill: black)
    content((v.at(0) + 0.22, v.at(1) + 0.12), text(size: 8pt, $v$))
    content((-1.98, 0.08), text(size: 8pt, $a_1$))
    content((1.98, 0.22), text(size: 8pt, $a_2$))
    content((0.68, -1.05), text(size: 8pt, $a_3$))
    content((0.15, -0.32), text(size: 8pt, $Delta$))
    content((0.8, 0.35), text(size: 8pt, $F_1$))
    content((-0.35, 0.55), text(size: 8pt, $F_2$))
  }),
  caption: [The removal of a simple vertex $v$, one dimension lower: $v$ has the neighbours
    $a_1, a_2, a_3$, and the facet $F_i$ through $v$ does not contain $a_i$ ($F_3$ is the hidden
    one). The convex hull $Q$ of the other vertices has the new facet $Delta$ (blue). Here
    $a_1 a_3$ and $a_2 a_3$ are edges of $P$, so that $F_1$ and $F_2$ are simplices and
    disappear; a facet $F_i$ that is not a simplex loses $v$ and is cut along $a_j a_k$. The
    gray lines indicate further edges at the $a_i$.],
) <fig-removal>

== Proof for connected sums <sec-ops-sum>

#proof(title: [Proof of @prop-ops (1)])[
  _The faces._ No facet of $P$ lies in $Pi$, since it would be contained in
  $Pi inter P = Delta$ and equal to $Delta$. A facet of $Q_i$ other than $Delta$ is
  $F inter Q_i$ for a facet $F$ of $P$, and then $F$ lies on the side of $Q_i$ and
  $F inter Q_i = F$; conversely a facet of $P$ contained in $Q_i$ is a facet of $Q_i$. So the
  facets of $Q_i$ are $Delta$ and the facets of $P$ in $Q_i$. Each of the four triangles $t$ of
  $Delta$ is a $2$-face of $P$: $t = Delta inter F^((1)) = Delta inter F^((2))$ for a facet
  $F^((1)) != Delta$ of $Q_1$ and a facet $F^((2)) != Delta$ of $Q_2$, both facets of $P$; so
  $t subset F^((1)) inter F^((2))$, and
  $F^((1)) inter F^((2)) subset Q_1 inter Q_2 inter F^((1)) = Delta inter F^((1)) = t$. Here
  $F^((1)) != F^((2))$, since their intersection $t$ is $2$-dimensional; so $t$ is a $2$-face of
  $P$, and the edges of $Delta$, being edges of the triangles, are edges of $P$. Every $2$-face
  of $P$ lies in a facet of $P$, hence, by the hypothesis on the facets, in $Q_1$ or in $Q_2$.
  So the $2$-faces of $Q_i$ are the $2$-faces of $P$ contained in $Q_i$, and those contained in
  both are the four triangles of $Delta$. A triangulation $T$ of the $2$-faces of $P$ therefore
  restricts to triangulations $T_1, T_2$ of the $2$-faces of $Q_1, Q_2$; the bars of $T_i$ are
  the bars of $T$ contained in $Q_i$, and the bars contained in both are the six edges of
  $Delta$.

  _$S(P) = S(Q_1) plus.o S(Q_2)$._ Work in a chart $vb(V)_i = (vb(w)_i, 1)$ with
  $vb(w)_i in bb(R)^4$ (@sec-stress), and let $L in S_T (P)$. For a vertex $i$ of $Q_1$ put
  $ vb(ell)_i = sum_k L_(i k) (vb(w)_k - vb(w)_i) , $
  the sum over the bars $i k$ of $T_1$ that are not edges of $Delta$. If $i$ is not a vertex of
  $Delta$, then every facet of $P$ through $i$ lies in $Q_1$, so the bars of $T$ at $i$ are
  exactly these bars, and $vb(ell)_i = vb(0)$ by the equilibrium of $L$ at $i$. The end forces of
  any set of bars have sum $0$ and moment $0$. So the $vb(ell)_i$ at the four vertices of
  $Delta$ form an equilibrium load: $sum_i vb(ell)_i = vb(0)$ and
  $sum_i vb(w)_i and vb(ell)_i = 0$. The four vertices of $Delta$ are affinely independent
  points of $bb(R)^4$, and the equilibrium loads on them form a space of dimension
  $16 - 10 = 6$: the $4 + 6$ conditions are independent, because an infinitesimal isometry of
  $bb(R)^4$ that vanishes at four affinely independent points is $0$ (its skew-symmetric part
  vanishes on three independent vectors, so it has rank at most $1$, and the rank of a
  skew-symmetric matrix is even). A self-stress supported on the six edges of $Delta$ is $0$,
  since at a vertex of $Delta$ the three edge directions are independent. So the loads resolved
  by tensions on the six edges form a space of dimension $6$, which is the space of all
  equilibrium loads: there are unique numbers $omega_(i k)$ on the six edges of $Delta$ with
  $ vb(ell)_i + sum_k omega_(i k) (vb(w)_k - vb(w)_i) = vb(0) quad
    "at the four vertices" i "of" Delta . $
  Let $L_1$ be the symmetric matrix with the entries of $L$ on the bars of $T_1$ that are not
  edges of $Delta$, the entries $omega_(i k)$ on the edges of $Delta$, and the diagonal entries
  determined by these. Then $L_1 in S_(T_1) (Q_1)$, and $L_2 = L - L_1$ satisfies the equations
  and is supported on the bars of $T_2$ and the diagonal, so $L_2 in S_(T_2) (Q_2)$. Conversely
  $S_(T_i) (Q_i) subset S_T (P)$, a matrix being extended by $0$. An element of
  $S_(T_1) (Q_1) inter S_(T_2) (Q_2)$ is supported on the six edges of $Delta$ and is $0$. So
  $S_T (P) = S_(T_1) (Q_1) plus.o S_(T_2) (Q_2)$, and $S(P) = S(Q_1) plus.o S(Q_2)$ by
  @lem-tri (2). This identification does not depend on $T$: extension by $0$ maps
  $Sfull (Q_i)$ into $Sfull (P)$ and, for every $2$-face $G$ of $Q_i$, the space $Planar(G)$
  formed for $Q_i$ onto the space $Planar(G)$ formed for $P$ (the $2$-faces of $Q_i$ are
  $2$-faces of $P$); so it induces linear maps
  $S(Q_i) -> S(P)$, defined without a triangulation, and the decomposition is their sum.

  _The map $S(Q_1^*) plus.o S(Q_2^*) -> S(P^*)$._ $Delta$ is a facet of $Q_i$, hence a vertex
  of $Q_i^*$. Its neighbours in $Q_i^*$ are the four facets of $Q_i$ adjacent to $Delta$. The
  form $H_Delta$ and the forms of these four facets are independent: the form of the facet
  adjacent to $Delta$ through the triangle opposite to a vertex $a$ of $Delta$ is positive at
  $vb(V)_a$ (otherwise that facet would contain $Delta$) and vanishes at the three other
  vertices of $Delta$, and $H_Delta$ vanishes at all four. The $2$-faces of $Q_i^*$ through
  $Delta$ are the $e^*$ for the six edges $e$ of $Delta$. Choose a triangulation $T_i^*$ of the
  $2$-faces of $Q_i^*$ in which $Delta$ is cut off in each of them: if $e^*$ is not a triangle,
  the diagonal joins the two neighbours of $Delta$ in $e^*$. Then $Delta$ lies in four bars
  only, and the row of $Delta$ of every $M in S_(T_i^*) (Q_i^*)$ is a relation between five
  independent forms; so it vanishes. The other bars of $T_i^*$ join two facets of $Q_i$ other
  than $Delta$ that contain a common edge $e$ of $Q_i$. Every edge of $Q_i$ is an edge of $P$
  (the edges of $Delta$ as shown above, the others because they lie in a facet of $P$). So these
  pairs are admissible for $P^*$, and $M$, extended by $0$, is an element of $Sfull (P^*)$. By
  @lem-tri (2) for $Q_i^*$ every class of $S(Q_i^*)$ has such a representative.

  Two elements of $Sfull (Q_i^*)$ with zero row at $Delta$ that represent the same class (both
  are elements of $Sfull (P^*)$ when extended by $0$, by the same argument) differ by a sum
  $sum_e M^e$ with $M^e in Planar(e^*)$, $e$ an edge of $Q_i$, that vanishes on all pairs at
  $Delta$. A chord at $Delta$ belongs to one $2$-face only, so every $M^e$ vanishes on the
  chords at $Delta$. For an edge $e$ of $Delta$ the row of $Delta$ of $M^e$ then reads
  $M^e_(Delta Delta) dot H_Delta + x dot H' + y dot H'' = 0$, where $H', H''$ are the forms of
  the two neighbours of $Delta$ in the polygon $e^*$; three consecutive vertices of a polygon
  are independent, so this row vanishes. So every $M^e$ vanishes at $Delta$, and it is a planar
  stress of $P^*$: for an edge $e$ of $Delta$ the $2$-face $e^*$ of $P^*$ has as vertices the
  facets of $Q_1$ and of $Q_2$ through $e$ other than $Delta$, and for the other edges of $Q_i$
  the $2$-face $e^*$ is the same for $Q_i^*$ and for $P^*$. Hence the class in $S(P^*)$ does not
  depend on the representative, and we have a linear map
  $S(Q_1^*) plus.o S(Q_2^*) -> S(P^*)$, $(M_1, M_2) |-> M_1 + M_2$.

  _The block formula._ Let $L = L_1 + L_2$ and $M = M_1 + M_2$ as above, with $M_i$ extended by
  $0$ from a matrix with zero row at $Delta$. The $2$-faces of $Q_1$ are $2$-faces of $P$, with
  the same boundary arcs; so $C_2 (X_0 (Q_1)) subset C_2 (X_0 (P))$ with the same boundary map,
  the paths $gamma_(i k)$ for $L_1$ in $Q_1$ are paths in $P$, and a chain $Y_1$ with
  $partial Y_1 = z_(L_1)$ in $X_0 (Q_1)$ is a bounding chain of $z_(L_1)$ in $X_0 (P)$. Let $e$
  be the common edge of a pair of facets with a non-zero entry of $M_1$. If $e$ is not an edge
  of $Delta$, the facets and $2$-faces around $e$ are the same in $Q_1$ and in $P$. If $e$ is
  an edge of $Delta$, the cyclic sequence around $e$ in $P$ consists of the facets of $Q_1$
  through $e$ other than $Delta$, followed by those of $Q_2$, and the two triangles of $Delta$
  at $e$ are the $2$-faces between the two groups; in $Q_1$ the second group is replaced by
  $Delta$. Both facets of the pair are in the first group, and we take the arc inside it, in
  $P$ and in $Q_1$. It crosses no triangle of $Delta$. For a facet $F != Delta$ of $Q_1$ and a
  $2$-face $G subset F$ the number $[F : G]$ is the same in $P$ and in $Q_1$, since the
  vertices outside $F$ lie on one side of $W_F$ in both. So $c_(M_1)$, formed in $P$, is
  supported on $2$-faces of $Q_1$ that are not triangles of $Delta$ and agrees there with
  $c_(M_1)$ formed in $Q_1$; the same holds for $M_2$ and $Q_2$. A $2$-face of $Q_1$ that is
  also a $2$-face of $Q_2$ is a triangle of $Delta$. Hence
  $ip(Y_1, c_(M_1)) = lk_(Q_1) (L_1, M_1)$ and $ip(Y_1, c_(M_2)) = 0$, and in the same way for
  $Y_2$. With $Y = Y_1 + Y_2$,
  $ lk_P (L_1 + L_2, M_1 + M_2) = lk_(Q_1) (L_1, M_1) + lk_(Q_2) (L_2, M_2) . $

  _Bijectivity of $S(Q_1^*) plus.o S(Q_2^*) -> S(P^*)$._ If $M_1 + M_2 = 0$ in $S(P^*)$, then
  by the block formula $lk_(Q_i) (L_i, M_i) = 0$ for all $L_i in S(Q_i)$, and $M_i = 0$ in
  $S(Q_i^*)$ by @thm-perfect for $Q_i$. So the map is injective. The dimensions agree:
  $dim S(P^*) = dim S(P) = dim S(Q_1) + dim S(Q_2) = dim S(Q_1^*) + dim S(Q_2^*)$, by
  @cor-main for $P, Q_1, Q_2$ and the direct sum decomposition of $S(P)$ proved above.
]

Whiteley's theorem is not used in this proof.

== The removal of a simple vertex <sec-ops-removal-body>

The proof of @prop-ops (2) and (3) is given in @sec-ops-removal. For (2), the classes of $S(P)$ are represented by matrices with zero row at
$v$, which are matrices for $Q$. Every class of $S(P^*)$ has a representative with zero rows at
the tetrahedral facets through $v$ (@lem-rep), and such a matrix, read on the facets of $Q$ with
a zero row for $Delta$, is the matrix $M'$ (@lem-transfer). The identity
$lk_P (L, M) = lk_Q (L, M')$ for these representatives (@prop-removal) is proved in a common
subdivision $X'$ of $X_0 (P)$ that contains all cells of $X_0 (Q)$ other than $Delta$, by means
of the subdivision map $C_* (X_0 (P)) -> C_* (X')$, which is a chain map. Part (3) follows from
(2) for $P^*$ and from @thm-sym.
