#import "../preamble.typ": *

= Removal of a simple vertex: proof of @prop-ops (2) and (3) <sec-ops-removal>

*Notation for this appendix.* $v$ is a simple vertex of $P$, and $P$ is not a simplex. Let
$a_1, ..., a_4$ be the neighbours of $v$; the vectors
$vb(V)_v, vb(V)_(a_1), ..., vb(V)_(a_4)$ are a basis of $W$. In this appendix $F_1, ..., F_4$
denote the four facets through $v$, $F_i$ being the one that does not contain $a_i$ (this
replaces the numbering of all facets of @sec-cones; forms are written $H_F$). For $i != j$ let
$G_(i j)$ be the $2$-face through $v, a_i, a_j$; it is the intersection of the two facets
$F_k, F_l$ with ${k, l}$ the complement of ${i, j}$. Let $t_i$ be the triangle with the vertices
$a_k$, $k != i$, and $Delta = conv(a_1, ..., a_4)$ (@fig-removal).

*The facets of $Q$.* In a chart $vb(V)_i = (vb(w)_i, 1)$ every vertex $u$ of $P$ other than $v$
and the $a_i$ is $vb(w)_u = vb(w)_v + sum_i s_i (vb(w)_(a_i) - vb(w)_v)$ with $s_i >= 0$ and
$sum_i s_i > 1$ (otherwise $u$ lies in $conv(v, Delta) subset P$ and is not a vertex). So
$Q = P inter {sum_i s_i >= 1}$,
$P = Q union conv(v, Delta)$, and the facets of $Q$ are as stated in @prop-ops (2): $Delta$,
the facets of $P$ not through $v$, and $F'_i = conv(F_i without {v})$ for the $F_i$ that are not
tetrahedra. The facet $F'_i$ lies in the hyperplane of $F_i$ and has the form $H_(F_i)$. Let
$I subset {1, 2, 3, 4}$ be the set of the $i$ for which $F_i$ is a tetrahedron, that is,
$F_i = conv(v, t_i)$. For $i in I$ the triangle $t_i$ is a $2$-face of $P$; let $N_i$ be the
facet of $P$ on the other side of $t_i$. Then
$ H_(N_i) (vb(V)_v) > 0 ; quad H_(N_i) (vb(V)_(a_k)) = 0 "for" k != i ; quad H_(N_i) (vb(V)_(a_i)) > 0 $ <eq-Ni>
(the last one because otherwise $N_i supset Delta$ would span the hyperplane of $Delta$, which
does not support $P$). In particular the facets $N_i$, $i in I$, are different.

*The triangulations, and $S_T (P) = S_(T') (Q)$.* Let $T$ be a triangulation of the $2$-faces
of $P$ that contains the chord $a_i a_j$ for every $G_(i j)$ that is not a triangle. Then $v$
lies in four bars only, the edges $v a_i$, and since $vb(V)_v, vb(V)_(a_1), ..., vb(V)_(a_4)$
are independent, the row of $v$ of every $L in S_T (P)$ vanishes. The $2$-faces of $Q$ are the
$2$-faces of $P$ not through $v$, the polygons $G'_(i j) = conv(G_(i j) without {v})$ for the
$G_(i j)$ that are not triangles, and the triangles $t_i$, $i in.not I$. The triangles of $T$
that do not contain $v$ triangulate the $2$-faces of the first two kinds; they form the induced
triangulation $T'$. The bars of $T'$ are the bars of $T$ not at $v$. So deleting the row and
the column of $v$ identifies $S_T (P)$ with $S_(T') (Q)$, and $S(P) = S(Q)$ by @lem-tri (2). In
the same way a matrix $L in Sfull (P)$ with zero row at $v$ is an element of $Sfull (Q)$: two
vertices other than $v$ in a common $2$-face $G$ of $P$ lie in a common $2$-face of $Q$ ($G$
itself if $v in.not G$; $G'_(i j)$ if $G = G_(i j)$ is not a triangle) or are the ends of the
edge $a_i a_j$ of $Q$ (if $G = G_(i j)$ is a triangle). Every class of $S(P) = S(Q)$ has such a
representative, namely the one in $S_T (P)$.

The identification $S(P) = S(Q)$ does not depend on $T$, and a matrix $L in Sfull (P)$ with
zero row at $v$ has the same class in $S(P)$ and, read in $Sfull (Q)$, in $S(Q)$: let
$sum_G L^G$ with $L^G in Planar(G)$, formed for $P$, have zero row at $v$. A chord at $v$
belongs to one $2$-face only, so for $G = G_(i j)$ the entries of $L^G$ on the chords at $v$
vanish; the row of $v$ of $L^G$ is then a relation between
$vb(V)_v, vb(V)_(a_i), vb(V)_(a_j)$ and vanishes. So $L^G$ is a planar stress of the $2$-face
$G'_(i j)$ of $Q$ (and it is $0$ if $G_(i j)$ is a triangle); for $v in.not G$ it is a planar
stress of the $2$-face $G$ of $Q$. Conversely a planar stress of $G'_(i j)$, extended by $0$, is
one of $G_(i j)$.

#lemma[
  Every class of $S(P^*)$ has a representative $M in Sfull (P^*)$ whose rows at the $F_i$,
  $i in I$, vanish.
] <lem-rep>

#proof[
  Order $I$ as $i_1 < i_2 < dots$. We choose a triangulation $T^*$ of the $2$-faces of $P^*$.
  The $2$-faces of $P^*$ that contain the vertex $F_i$, $i in I$, are the $e^*$ for the six
  edges $e$ of the tetrahedron $F_i$. For $e = v a_j$, $e^*$ is a triangle. For
  $e = a_j a_k$, the facets through $v$ that contain $e$ are $F_i$ and $F_l$, where ${i, l}$ is
  the complement of ${j, k}$; they are adjacent, and the cyclic sequence of the $R$ facets
  around $e$ is $F_i, F_l, Z, ..., N_i$ with a facet $Z$. If $l in.not I$, take the diagonal
  $F_l N_i$ of $e^*$ (if $R >= 4$), so that $F_i$ is cut off. If $l in I$, then $Z = N_l$ and
  $R >= 4$; cut off first the one of $F_i, F_l$ that is earlier in the order, then the other
  one in the remaining polygon: if $l$ is earlier than $i$, the diagonals are $F_i N_l$ and, if
  $R >= 5$, $N_l N_i$. Triangulate the rest arbitrarily. By @lem-tri (2) for $P^*$ every class
  has a representative $M in S_(T^*) (P^*)$. The bars of $T^*$ at $F_(i_s)$ are: the four edges
  of $P^*$ at $F_(i_s)$, which lead to the three other $F_j$ and to $N_(i_s)$, and one diagonal
  to $N_(i_r)$ for every $r < s$. We show by induction on $s$ that the row of $F_(i_s)$
  vanishes. By induction and symmetry the entries of this row towards the $F_(i_r)$, $r < s$,
  are $0$. So the row is a linear relation between the five forms
  $ H_(F_(i_s)) ; quad H_(F_j) " " (j in.not {i_1, ..., i_s}; " " 4 - s "forms") ; quad
    H_(N_(i_s)) ; quad H_(N_(i_r)) " " (r < s; " " s - 1 "forms") . $
  They are independent: evaluating a relation at $vb(V)_(a_(i_r))$, $r < s$, kills all terms
  except that of $H_(N_(i_r))$, because all $F_j$ with $j != i_r$ and all $N_i$ with
  $i != i_r$ contain $a_(i_r)$; so the coefficient of $H_(N_(i_r))$ is $0$. Evaluating at
  $vb(V)_v$ then gives the coefficient $0$ for $H_(N_(i_s))$, by @eq-Ni. The remaining forms
  are among the four forms of the facets at the simple vertex $v$, which are independent. So
  the row vanishes.
]

The order cannot be avoided in this argument: one cannot choose $T^*$ so that every $F_i$,
$i in I$, lies in four bars only. If two tetrahedra $F_i, F_l$ through $v$ are present, the
edge $a_j a_k$ of their common triangle lies in $R >= 4$ facets, as was shown in the proof, and
in a triangulation of the $R$-gon $(a_j a_k)^*$ of $P^*$ two adjacent vertices cannot both be
without a diagonal.

#lemma[
  Let $M in Sfull (P^*)$ vanish in the rows of the $F_i$, $i in I$. Delete these rows and
  columns, read the remaining rows and columns on the facets of $Q$ other than $Delta$ ($F'_i$
  in the place of $F_i$ for $i in.not I$), and add a zero row and column for $Delta$. The
  result $M'$ is an element of $Sfull (Q^*)$, with zero row at $Delta$.
] <lem-transfer>

#proof[
  The forms are the same, so the equations hold. Admissibility: let ${F, F''}$ be a pair of
  facets of $P$ that is admissible for $P^*$, with common edge $e$, neither of them an $F_i$
  with $i in I$. If $v in.not e$, then $e$ is an edge of $Q$ contained in both corresponding
  facets of $Q$. If $e = v a_k$, the pair is ${F_i, F_l}$ with $i, l != k$, and
  $F'_i inter F'_l$ contains the edge $a_k a_m$ of $Delta$, where $m$ is the fourth index.
]

#proposition[
  Let $L in Sfull (P)$ have zero row at $v$, let $M in Sfull (P^*)$ have zero rows at the
  $F_i$, $i in I$, and let $M'$ be as in @lem-transfer. Then, for the cones in the same $W$ and
  the same $o$,
  $ lk_P (L, M) = lk_Q (L, M') . $
] <prop-removal>

#proof[
  We write $X_0 (P)$, $X_0 (Q)$ for the face complexes of $partial P$, $partial Q$ and
  $z_L^P$, $z_L^Q$, $c_M^P$, $c_(M')^Q$ for the cycles and cocycles of @sec-def formed for $P$
  and for $Q$.

  _The common subdivision._ Let $X'$ be the subdivision of $X_0 (P)$ in which every $F_i$,
  $i in.not I$, is cut by $t_i$ into $F'_i$ and $Delta_i = conv(v, t_i)$, and every $G_(i j)$
  that is not a triangle is cut by the chord $a_i a_j$ into $G'_(i j)$ and the triangle
  $v a_i a_j$. $X'$ is a polyhedral complex on $partial P$. We use the orientation rule of
  @sec-complexes: the cells $F'_i$ and $Delta_i$ take the orientation of $W_(F_i)$; the cells
  $G'_(i j)$ and $v a_i a_j$ span $W_(G_(i j))$; orientations of the spans of the new cells are
  chosen. Then $X'$ computes the homology of the $3$-sphere, and the two $3$-cells at a
  $2$-cell have opposite signs. This is seen as follows. Every cell of $X'$ is a convex
  polytope and its faces are cells of $X'$ (a $G_(j k) = F_i inter F_l$ that is not a triangle
  is cut by the same chord $a_j a_k$ in both facets, which are then both not tetrahedra), so
  $X'$ is a regular cell complex. For a $3$-cell $sigma$ and an edge $rho$ of $sigma$, and for
  a $2$-cell and a vertex of it, the argument of @lem-inc applies inside the polytope $sigma$;
  with the rule this gives the hypotheses of @lem-regular. A $2$-cell
  $sigma'$ lies in exactly two $3$-cells. If they span different hyperplanes, the argument of
  @lem-inc for $sigma = P$ applies. If $sigma' = t_i$, $i in.not I$, the cells $F'_i$ and
  $Delta_i$ carry the same orientation of $W_(F_i)$ and lie on opposite sides of $W_(t_i)$ in
  $W_(F_i)$, so $[F'_i : t_i] = -[Delta_i : t_i]$.

  Let $cal(B) subset X'$ be the subcomplex of the cells that do not contain $v$. Then the cells
  of $X_0 (Q)$ are those of $cal(B)$ and $Delta$, in particular
  $C_2 (X_0 (Q)) = C_2 (cal(B))$, and the incidence numbers of $cal(B)$ in $X'$ and in
  $X_0 (Q)$ agree (same spans, same rule). Let $sd : C_* (X_0 (P)) -> C_* (X')$ be the
  subdivision map, as in the proof of @lem-triform. It is a chain map: the sign of a piece of
  $G_(i j)$ in $sd(G_(i j))$ is $+1$ if and only if the piece is oriented like $G_(i j)$, the
  two pieces cancel on the chord $a_i a_j$, and $sd(F_i) = F'_i + Delta_i$ for $i in.not I$,
  with $t_i$ cancelling in the boundary.

  _Paths for $L$._ Every pair ${i, k}$ with $L_(i k) != 0$ avoids $v$. For a chord of a
  $2$-face $G in.rev v$ take the arc of $partial G$ that avoids $v$. Then $z_L^P$ is supported
  on edges of $P$ not at $v$, which are edges of $Q$, and $sd(z_L^P) = z_L^P$. In $Q$ the same
  paths are admissible (the arc of $partial G_(i j)$ that avoids $v$ is the arc of
  $partial G'_(i j)$ that avoids the edge $a_i a_j$), except for the pairs ${a_i, a_j}$ with
  $G_(i j)$ not a triangle, which are chords in $P$ and edges of $Q$. So
  $ z_L^Q = z_L^P + sum epsilon_(i j) L_(a_i a_j) (vb(V)_(a_i) and vb(V)_(a_j)) dot partial G'_(i j) ,
    quad epsilon_(i j) = plus.minus 1 , $
  the sum over the $G_(i j)$ that are not triangles.

  _Paths for $M$._ Every pair $b$ of facets with $M_b != 0$ avoids the $F_i$, $i in I$. We
  claim that the paths can be chosen so that they cross only $2$-faces of $P$ that do not
  contain $v$, or $2$-faces $G_(i j)$ that are not triangles, and never pass through a facet
  $F_i$, $i in I$. There are three cases for the common edge $e$ of the pair.

  - _Case 1: $v in.not e$, and $e$ is not an edge of a triangle $G_(i j)$._ No tetrahedron
    $F_i$ contains $e$, and $e subset.not Delta$. The facets and $2$-faces around $e$ in $P$ are
    those around $e$ in $Q$, with $F'_i$, $G'_(i j)$ in the place of $F_i$, $G_(i j)$. Any path
    will do.
  - _Case 2: $e = a_i a_j$ with $G_(i j)$ a triangle._ The facets through $v$ around $e$ are
    $F_k, F_l$ (${k, l}$ the complement of ${i, j}$); they are consecutive, and $G_(i j)$ is the
    only $2$-face through $e$ that contains $v$. Take the arc that does not use the step between
    $F_k$ and $F_l$. The cyclic sequence without this step is a path with the ends $F_k, F_l$;
    the two facets of the pair are not among the $F_i$, $i in I$, so the arc between them does
    not pass through an end that is one of the $F_i$, $i in I$.
  - _Case 3: $e = v a_k$._ The pair is ${F_i, F_l}$, adjacent along $G = G_(k m)$ ($m$ the
    fourth index). If $G$ is not a triangle, take the direct step. If $G$ is a triangle,
    $a_k a_m$ is an edge of $P$ and a common edge of the pair; use Case 2.

  With these paths define $c' in C^2 (X'; Lambda^2 W^*)$ by the formula @eq-cM for $c_M$, with
  $G'_(i j)$ in the place of $G_(i j)$ and with the incidence numbers of $X'$. Then:

  + The restriction of $c'$ to $C_2 (cal(B))$ is $c_(M')^Q$, formed with the corresponding
    paths in $Q$. In Case 2 the cyclic sequence around $a_i a_j$ in $Q$ is that of $P$ with the
    consecutive $F_k, F_l$ replaced by $F'_k$ (if $k in.not I$), $Delta$, $F'_l$ (if
    $l in.not I$), and the chosen arc is common to both. The paths in $Q$ never pass through
    $Delta$.
  + $c' compose sd = c_M^P$, as in the proof of @lem-triform: the sign of $G'_(i j)$ in
    $sd(G_(i j))$ is $[F : G_(i j)] dot [F' : G'_(i j)]$ for a facet $F supset G_(i j)$ of $P$
    and the $3$-cell $F' = conv(F without {v})$ of $X'$.
  + $delta c' = 0$. On the $3$-cells in $cal(B)$ this is $delta c_(M')^Q = 0$. On $Delta_i$
    ($i in.not I$) and on $F_i$ ($i in I$) it holds because $c'$ vanishes on all their
    $2$-cells: on the triangles $v a_j a_k$, which are never crossed, and on $t_i$ (for
    $i in I$ it is a $2$-face of $P$ which is crossed only by steps into or out of $F_i$; for
    $i in.not I$ it is not crossed by definition).

  _The identity._ Let $Y_0 in C_2 (X_0 (P); Lambda^2 W)$ with $partial Y_0 = z_L^P$ and
  $Y^Q in C_2 (X_0 (Q); Lambda^2 W)$ with $partial Y^Q = z_L^Q$. Then
  $ Y' = Y^Q - sum epsilon_(i j) L_(a_i a_j) (vb(V)_(a_i) and vb(V)_(a_j)) dot G'_(i j) $
  is a chain of $X'$ with $partial Y' = z_L^P = partial sd(Y_0)$. So $sd(Y_0) - Y'$ is a
  boundary in $X'$, and
  $ lk_P (L, M) &= ip(Y_0, c' compose sd) = ip(sd(Y_0), c') = ip(Y', c') \
      &= ip(Y^Q, c_(M')^Q) - sum epsilon_(i j) L_(a_i a_j) ip(vb(V)_(a_i) and vb(V)_(a_j), c_(M')^Q (G'_(i j)))
       = lk_Q (L, M') , $
  because $c_(M')^Q (G'_(i j))$ vanishes on $Lambda^2 W_(G'_(i j))$, by @eq-key for $Q$.
]

#proof(title: [Proof of @prop-ops (2) and (3)])[
  (2) $S_T (P) = S_(T') (Q)$ and $S(P) = S(Q)$ were shown above. The map $M |-> M'$ of
  @lem-transfer is linear on the space of the matrices $M in Sfull (P^*)$ whose rows at the
  $F_i$, $i in I$, vanish, and by @lem-rep these represent all classes of $S(P^*)$. If such an
  $M$ is a sum of planar stresses of $P^*$, then $lk_Q (L, M') = lk_P (L, M) = 0$ for all
  $L in Sfull (P)$ with zero row at $v$ (@prop-removal, @thm-well (3)), and $M' = 0$ in
  $S(Q^*)$ by @thm-perfect for $Q$. So the map $S(P^*) -> S(Q^*)$, $M |-> M'$, is well defined.
  It is injective: if $M' = 0$ in $S(Q^*)$, then $lk_P (L, M) = lk_Q (L, M') = 0$ for all $L$,
  and $M = 0$ in $S(P^*)$ by @thm-perfect for $P$. Hence it is bijective, since the dimensions
  agree (@cor-main for $P$ and for $Q$, and $S(P) = S(Q)$). The identity
  $lk_P (L, M) = lk_Q (L, M')$ on classes is @prop-removal, for every $L in Sfull (P)$ with
  zero row at $v$ and not only for $L in S_T (P)$, by the last paragraph before @lem-rep.

  (3) $F$ is a simple vertex of $P^*$, and $P^*$ is not a simplex. By (2) for
  $(W^*, C^or, o^*)$, $S(P^*) = S(Q^*)$, there is an isomorphism
  $S(P) = S(P^(**)) -> S(Q^(**)) = S(Q)$, $L |-> L'$, and
  $lk_(P^*) (M, L) = lk_(Q^*) (M, L')$. So, by @thm-sym for $P$ and for $Q$,
  $ lk_P (L, M) = lk_(P^*) (M, L) = lk_(Q^*) (M, L') = lk_Q (L', M) , $
  which is the claim of (3).
]

What is used in this appendix: @lem-tri (2) for $P$ and for $P^*$, @thm-well with the fact
@eq-key for $P$ and for $Q$, the subdivision map of the proof of @lem-triform, the regularity
of $X'$ (through @lem-regular), @thm-perfect and
@cor-main only for the statement on classes, and @thm-sym only for (3).
