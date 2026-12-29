#import "notation.typ": *
#import "fig-gluing.typ": fig-gluing

= The gluing theorem <p2-sec-gluing>

== The formal gluing and the vertex condition <p2-sec-formal>

Let $Q_1$, $Q_2$ be $4$-polytopes with tetrahedral facets $T_1$, $T_2$, let
$beta : vert T_1 -> vert T_2$ be a bijection and $M$ a set of triangles of $T_1$. For a
triangle $tau$ of $T_1$ let $G_1^tau$ be the facet of $Q_1$ that meets $T_1$ in $tau$, and
$G_2^tau$ the facet of $Q_2$ that meets $T_2$ in $beta(tau)$.

#definition[
  The _formal gluing_ $Gamma = Gamma(Q_1, T_1, Q_2, T_2, beta, M)$ is the vertex–facet
  incidence structure with the vertex set $vert Q_1 union.sq vert Q_2$ modulo $beta$ and with
  the facets: the facets of $Q_1$ other than $T_1$ and of $Q_2$ other than $T_2$, where for
  $tau in M$ the two facets $G_1^tau$ and $G_2^tau$ are replaced by their union. The triangles
  in $M$ are called _merged_. The data satisfy the _vertex condition_ if there is no vertex
  $p$ of $T_1$ such that all three triangles of $T_1$ through $p$ are in $M$ and $p$ is
  simple in $Q_1$ and $beta(p)$ is simple in $Q_2$.
] <p2-def-gluing>

The formal gluing is symmetric:
$Gamma(Q_1, T_1, Q_2, T_2, beta, M) = Gamma(Q_2, T_2, Q_1, T_1, beta^(-1), beta(M))$. The
vertex condition involves only the numbers of facets through the vertices of $T_1$ and $T_2$.
If both $Q_k$ are simplices, it says $abs(M) <= 2$, since three triangles of a tetrahedron
have a common vertex. If $Q_1$ is a simplex and $M$ consists of all four triangles, it says
that no vertex of $T_2$ is simple in $Q_2$.

== The theorem <p2-sec-gluing-thm>

#theorem(name: [gluing theorem])[
  + If $Sigma$ is a section of a $4$-polytope $P$ with pieces $Q_1$, $Q_2$ and $M$ is the set
    of the triangles of $Sigma$ that are not $2$-faces of $P$, then $P$ has the incidence
    structure $Gamma(Q_1, conv Sigma, Q_2, conv Sigma, "id", M)$, and the vertex condition
    holds.
  + Conversely, let $Q_1$, $Q_2$ be realizations of two $4$-polytopes, and $T_1$, $T_2$,
    $beta$, $M$ as above with the vertex condition. Then there is a $4$-polytope $P$ with the
    incidence structure $Gamma$ in which the image $Sigma$ of $vert T_1$ is a section, with
    exactly the triangles of $M$ not $2$-faces, and whose pieces at $Sigma$ are projective
    images of the given realizations $Q_1$ and $Q_2$, each under its own admissible
    projective transformation. In particular $P$ exists for every pair of combinatorial
    types, $g_2(P) = g_2(Q_1) + g_2(Q_2)$ and $lev(P) = lev(Q_1) + lev(Q_2) + 4 - abs(M)$.
  + If the vertex condition fails, no $4$-polytope has a section with these data.
] <p2-thm-gluing>

In particular the class of elementary $4$-polytopes is closed under all formal gluings that
satisfy the vertex condition, and "$P$ has a section with pieces $Q_1$, $Q_2$" is the same as
"$P$ is a gluing of $Q_1$ and $Q_2$ with the vertex condition". For $M = emptyset$ the
gluing is the connected sum along a simplex, which is classical. @p2-fig-gluing shows the
construction of the proof one dimension lower.

#fig-gluing() <p2-fig-gluing>

#proof(title: [Proof of (1) and (3)])[
  By @p2-prop-cut (2), (3) the facets of $P$ are the facets other than $conv Sigma$ of the
  pieces, where the two parts of a cut facet are united, and the cut facets correspond to the
  triangles of $M$; this is $Gamma$. Let $p in Sigma$ be such that all three triangles of
  $Sigma$ through $p$ are in $M$ and $p$ is simple in $Q_1$ and in $Q_2$. The facets of $Q_k$
  through $p$ are $conv Sigma$ and the three facets $G_k^tau$, $tau in.rev p$. A facet $G$ of
  $P$ through $p$ has a vertex outside $Sigma$, on side $k$ say; then $G inter Q_k$ is a facet
  of $Q_k$ through $p$ other than $conv Sigma$ (@p2-prop-cut (2)), so it is $G_k^tau$ for a
  triangle $tau in.rev p$, and since $tau in M$, $G$ is the cut facet of $tau$. So $p$ lies
  in only three facets of $P$, which is impossible for a vertex of a $4$-polytope.
]

#proof(title: [Proof of (2)])[
  We write points of $bb(R)^4 = bb(R)^3 times bb(R)$ as $(vb(xi), t)$ and call the direction
  of the last coordinate _vertical_. For a convex set $Q$ and a point $vb(p) in Q$ we write
  $tc_(vb(p)) (Q)$ for the tangent cone of $Q$ at $vb(p)$, the closed cone spanned by
  $Q - vb(p)$.

  _Step 1: the frame point of a tetrahedral facet._ Let $Q$ be a $4$-polytope with a
  tetrahedral facet $T$, let $H_0 = aff T$, and let $H_tau$ be the hyperplane of the facet
  $G^tau$, for the four triangles $tau$ of $T$. Then $H_tau inter H_0 = aff tau$. In the
  projective space the four hyperplanes $H_tau$ have a common point $vb(o)$ (four linear
  equations in five homogeneous unknowns), and $vb(o) in.not H_0$: a point of $H_0$ in all
  $H_tau$ would lie in the four planes $aff tau$, which have no common point, also not at
  infinity, since in the projective closure of $H_0$ they are the four planes of a
  tetrahedron. The common point is unique, since a common line would meet $H_0$. We call
  $vb(o)$ the _frame point_ of $(Q, T)$.

  If $vb(o)$ is a point of $Q$, then $Q$ is a simplex. Indeed, $Q$ lies in the region
  ${ell_0 >= 0, ell_tau >= 0 "for all" tau}$ bounded by $H_0$ and the $H_tau$, where the affine
  functions $ell_0$, $ell_tau$ with these zero sets are chosen non-negative on $Q$. A point
  $vb(o)$ of $Q$ is finite and has $ell_0(vb(o)) > 0$, because $vb(o) in.not H_0$; then the
  cone ${ell_tau >= 0 "for all" tau}$ is the cone with apex $vb(o)$ over $T$, and the region
  is the simplex $conv(T union {vb(o)})$. The polytope $Q$ is contained in it and contains
  $T$ and $vb(o)$, so $Q$ is this simplex.

  _Step 2: tent form._ Let $Q$ be not a simplex. Then $vb(o) in.not Q$, so there is a
  hyperplane through $vb(o)$ that misses $Q$: the hyperplane at infinity if $vb(o)$ is at
  infinity; otherwise separate $vb(o)$ strictly from $Q$ and move the separating hyperplane
  parallel to itself to $vb(o)$. The projective transformation that sends this hyperplane to
  infinity is admissible for $Q$ and makes the four $H_tau$ parallel to one direction, which
  is not parallel to $H_0$. After an affine map, and after the reflection $t |-> -t$ if
  necessary, we have: $H_0 = {t = 0}$; $T = T_0 times {0}$ for a tetrahedron
  $T_0 subset bb(R)^3$ that may be prescribed together with the images of its four labelled
  vertices (an affine map of $bb(R)^4$ is determined by its values on the four vertices and
  by the image of the vertical direction); the $H_tau$ are the _walls_ $aff tau times bb(R)$,
  where we write $tau$ also for the corresponding triangle of $T_0$; and
  $Q subset {t >= 0}$. Then $Q subset T_0 times [0, oo)$ and $T_0 times {0} subset Q$, so
  $ Q = {(vb(xi), t) : vb(xi) in T_0, 0 <= t <= t^+(vb(xi))} quad
    "with" t^+ >= 0 "concave on" T_0 , $
  where $t^+(vb(xi))$ is the maximum of $t$ on $Q$ over $vb(xi)$. We say that $Q$ is _in tent
  form above_ $H_0$; the mirror image is the tent form below $H_0$.

  _Remark A._ A vertex $p$ of $T$ is simple in $Q$ if and only if $tc_(vb(p)) (Q)$ contains the
  vertical ray upwards. Indeed, if $p$ is simple, its facets are $T$ and the three walls
  through $p$, whose intersection is the vertical line through $vb(p)$; this line carries the
  fourth edge at $p$. Conversely the tangent cone lies in
  $tc_(vb(p)) (T_0) times [0, oo)$ and contains $tc_(vb(p)) (T_0) times {0}$; if it contains
  the vertical ray, it equals $tc_(vb(p)) (T_0) times [0, oo)$, and $p$ lies in four facets.

  _Remark B._ Let $Omega^+ = {(vb(xi), t) : vb(xi) in T_0, 0 <= t <= t^+(vb(xi))}$ with
  $t^+ >= 0$ concave, and let $Omega$ be a compact convex set with
  $T_0 times {0} subset Omega subset T_0 times (-oo, 0]$. Then
  $Omega = {(vb(xi), t) : vb(xi) in T_0, -t^-(vb(xi)) <= t <= 0}$ with $t^- >= 0$ concave,
  where $-t^-(vb(xi))$ is the minimum of $t$ on $Omega$ over $vb(xi)$, and
  $Omega^+ union Omega = {(vb(xi), t) : vb(xi) in T_0, -t^-(vb(xi)) <= t <= t^+(vb(xi))}$ is
  convex.

  _Step 3: the map $psi$._ For a point $vb(xi)_0 in T_0$ and a number $h > 0$ let
  $ psi(vb(xi), t) = ((vb(xi) - t vb(xi)_0 \/ h, t)) / (1 - t \/ h) . $ <p2-eq-psi>
  It is a projective transformation, defined on ${t <= 0}$, where the denominator is at least
  $1$; it fixes $H_0$ pointwise, and it maps ${t <= 0}$ into ${-h < t <= 0}$. It maps the
  vertical line through $(vb(xi), 0)$ to the line through $(vb(xi), 0)$ and
  $vb(o)' = (vb(xi)_0, -h)$: with $s = t \/ (1 - t \/ h)$ the image of $(vb(xi), t)$ is
  $(vb(xi) + (s \/ h)(vb(xi) - vb(xi)_0), s)$, and the point at vertical infinity goes to
  $vb(o)'$. So $psi$ maps the wall $aff tau times bb(R)$ to the hyperplane spanned by $tau$
  and $vb(o)'$; this is the wall itself if and only if $vb(xi)_0 in aff tau$. And
  $psi(T_0 times (-oo, 0])$ is $conv(T_0 times {0} union {vb(o)'})$ without the point
  $vb(o)'$, a subset of $T_0 times (-h, 0]$.

  _Step 4: the face of $T_0$ that belongs to $M$._ For a set $M$ of triangles of $T_0$ let
  $T_0(M)$ be the intersection of the triangles in $M$: $T_0(emptyset) = T_0$; for
  $abs(M) = 1, 2, 3$ it is a triangle, an edge, a vertex; for $abs(M) = 4$ it is empty. For
  $abs(M) <= 3$ the triangles that contain $T_0(M)$ are exactly those of $M$. So for
  $abs(M) <= 3$ and $vb(xi)_0$ in the relative interior of $T_0(M)$ we have
  $vb(xi)_0 in aff tau$ if and only if $tau in M$.

  _Step 5: the construction if neither $Q_1$ nor $Q_2$ is a simplex._ Put $Q_1$ in tent form
  above $H_0$ and $Q_2$ in tent form below $H_0$, with the same tetrahedron $T_0$ and the
  vertices matched by $beta$. Let $Omega = Q_2$ if $abs(M) = 4$, and $Omega = psi(Q_2)$ with
  $vb(xi)_0$ in the relative interior of $T_0(M)$ otherwise; $Omega$ is a compact convex set,
  a projective image of $Q_2$ under a transformation defined on it, with
  $T_0 times {0} subset Omega subset T_0 times (-oo, 0]$. Let $P = Q_1 union Omega$.

  (i) _$P$ is a $4$-polytope with $P inter {t >= 0} = Q_1$ and $P inter {t <= 0} = Omega$._ By
  Remark B, $P$ is convex. It is the convex hull of the vertices of $Q_1$ and of $Omega$.
  Near a point with $t != 0$ it coincides with $Q_1$ or with $Omega$, so the vertices of
  $Q_1$ and of $Omega$ outside $H_0$ are vertices of $P$. The functions $t^+$ and $t^-$ are
  concave, non-negative and not identically zero, so they are positive on the interior of
  $T_0$; hence the relative interior of $T_0 times {0}$ is interior to $P$.

  (ii) _The triangles of $M$._ The walls support $P$, because $P subset T_0 times bb(R)$. For
  $tau in M$ the facet $G_1^tau$ and the image of $G_2^tau$ lie in the same wall, and their
  union is the intersection of $P$ with this wall, a facet of $P$. Since $t^+$ and $t^-$ are
  positive on the relative interior of $tau$ (the facets $G_k^tau$ are $3$-dimensional), the
  relative interior of $tau times {0}$ lies in the relative interior of this facet; so
  $tau$ is not a $2$-face of $P$.

  (iii) _The triangles outside $M$_ (here $abs(M) <= 3$ and $Omega = psi(Q_2)$). For
  $tau in.not M$ let $ell$ be the affine function on $bb(R)^3$ that vanishes on $aff tau$ and
  is positive on the rest of $T_0$. The image under $psi$ of the wall of $tau$ is the
  hyperplane ${ell(vb(xi)) + ell(vb(xi)_0) t \/ h = 0}$, and $ell(vb(xi)_0) > 0$ by Step 4. On
  $Q_1$ we have $ell >= 0$ and $t >= 0$, so this hyperplane supports $P$ and meets $Q_1$ in
  $tau$ only; it meets $Omega$ in $psi(G_2^tau)$. So $psi(G_2^tau)$ is a facet of $P$. The
  wall of $tau$ meets $Omega$ in $tau$ only, because $Omega$ lies in
  $conv(T_0 times {0} union {vb(o)'})$ and $ell(vb(xi)_0) > 0$; so $G_1^tau$ is a facet of
  $P$. The intersection $tau$ of these two facets is a $2$-face of $P$.

  (iv) _The points of $vert T$ are vertices of $P$._ Let $p in vert T$, at the point
  $(vb(p), 0)$. The tangent cone of $P$ at this point is the union of the tangent cones of
  $Q_1$ and of $Omega$, and it lies in $tc_(vb(p)) (T_0) times bb(R)$, where
  $tc_(vb(p)) (T_0)$ is pointed. If $p$ is not a vertex of $P$, this cone contains a line; the
  projection of the line to $bb(R)^3$ is a line or a point in $tc_(vb(p)) (T_0)$, hence a
  point, so the line is vertical. The upward ray lies in the tangent cone of $Q_1$, since
  that of $Omega$ lies in ${t <= 0}$; so $p$ is simple in $Q_1$ by Remark A. The downward
  ray lies in the tangent cone of $Omega$. If $abs(M) = 4$, then $Omega = Q_2$ and $beta(p)$
  is simple in $Q_2$ by Remark A; all three triangles through $p$ are in $M$, and the vertex
  condition fails. If $abs(M) <= 3$, the tangent cone of $Omega$ lies in that of
  $conv(T_0 times {0} union {vb(o)'})$, which is spanned by the vectors
  $(vb(p)_j - vb(p), 0)$ for the three other vertices $vb(p)_j$ of $T_0$ and by
  $(vb(xi)_0 - vb(p), -h)$. Writing
  $(vb(0), -1) = sum_j alpha_j (vb(p)_j - vb(p), 0) + alpha_0 (vb(xi)_0 - vb(p), -h)$ with
  $alpha_j, alpha_0 >= 0$ gives $alpha_0 = 1 \/ h$ and
  $vb(xi)_0 - vb(p) = -h sum_j alpha_j (vb(p)_j - vb(p))$; and
  $vb(xi)_0 - vb(p) = sum_j gamma_j (vb(p)_j - vb(p))$ with $gamma_j >= 0$, because
  $vb(xi)_0 in T_0$. So $sum_j (gamma_j + h alpha_j)(vb(p)_j - vb(p)) = vb(0)$, all $gamma_j$
  vanish, and $vb(xi)_0 = vb(p)$. Then $T_0(M) = {vb(p)}$, that is, $M$ consists of the three
  triangles through $p$. Moreover $psi$ maps the vertical line through $(vb(p), 0)$ to itself
  and fixes this point and the downward direction at it; so the downward ray lies in the
  tangent cone of $Q_2$, and $beta(p)$ is simple in $Q_2$ by Remark A. Again the vertex
  condition fails.

  (v) _Conclusion._ The four points of $Sigma = vert T$ are vertices of $P$. Every three of
  them lie in a facet (the facet $G_1^tau$ or the united facet of $tau$), and no facet
  contains the four, because the relative interior of $T$ is interior to $P$. So $Sigma$ is a
  section. Its pieces are $P inter {t >= 0} = Q_1$ and $P inter {t <= 0} = Omega$, a
  projective image of $Q_2$; the set of its triangles that are not $2$-faces is $M$ by (ii)
  and (iii); and by part (1) of the theorem $P$ has the incidence structure $Gamma$. The
  formulas for $g_2$ and $lev$ are those of @p2-prop-cut.

  _Step 6: $Q_1$ a simplex, $Q_2$ not._ The case "$Q_2$ a simplex, $Q_1$ not" follows by the
  symmetry of $Gamma$. Put $Q_2$ in tent form below $H_0$.

  _The case $abs(M) <= 3$._ Let $Q_1 = conv(T_0 times {0} union {(vb(xi)_0, 1)})$ with
  $vb(xi)_0$ in the relative interior of $T_0(M)$, and $P = Q_1 union Q_2$. Remark B, with the
  roles of up and down exchanged, gives convexity, and (i) holds as in Step 5. The apex
  $(vb(xi)_0, 1)$ lies in the wall of $tau$ if and only if $tau in M$; for $tau in M$ this
  gives (ii). For $tau in.not M$ the hyperplane of the facet of the simplex over $tau$ is
  ${ell(vb(xi)) - ell(vb(xi)_0) t = 0}$ with $ell$ as in (iii); on $Q_2$ we have $ell >= 0$
  and $t <= 0$, so it supports $P$ and meets $Q_2$ in $tau$ only, and the wall of $tau$ meets
  the simplex in $tau$ only; this gives (iii). For (iv): if $p in vert T$ is not a vertex of
  $P$, the downward ray lies in the tangent cone of $Q_2$, so $beta(p)$ is simple in $Q_2$,
  and the upward ray lies in the tangent cone of the simplex, which is spanned by the
  vectors $(vb(p)_j - vb(p), 0)$ and $(vb(xi)_0 - vb(p), 1)$; as in Step 5 this forces
  $vb(xi)_0 = vb(p)$, so $M$ consists of the three triangles through $p$, and $p$ is simple
  in the simplex: the vertex condition fails. (v) is as before.

  _The case $abs(M) = 4$._ Consider the polyhedron
  $Omega_oo = {(vb(xi), t) : vb(xi) in T_0, t >= -t^-(vb(xi))} = Q_2 union (T_0 times [0, oo))$. It
  is convex, contains no line, and its recession cone is the vertical ray upwards. Its
  unbounded facets are exactly the four intersections of $Omega_oo$ with the walls; its other
  facets are the facets of $Q_2$ that are not $T$ and do not lie in a wall. Take a
  projective transformation that sends a hyperplane ${t = -t_0}$, $t_0 > max t^-$, to
  infinity. The point at vertical infinity does not lie on the projective closure of
  ${t = -t_0}$, and the closure of $Omega_oo$ in the projective space is $Omega_oo$ together with this
  point; so the image of $Omega_oo$ is bounded, and its closure $P$ is the image of $Omega_oo$ together
  with one point $vb(o)''$, the image of the point at vertical infinity. $P$ is a
  $4$-polytope in which $vb(o)''$ is a vertex that lies in exactly four facets, the images of
  the four walls; the image of $T$ spans a tetrahedron whose relative interior is interior to
  $P$; the part of $P$ on one side of it is the image of $Q_2$, and the part on the other
  side is the simplex on the image of $T$ and $vb(o)''$. The image of $p in vert T$ is a
  vertex of $P$ if and only if the tangent cone of $Omega_oo$ at $(vb(p), 0)$ contains no line, that
  is, no vertical line (as in (iv)), that is, if and only if the downward ray is not in the
  tangent cone of $Q_2$, that is, if and only if $beta(p)$ is not simple in $Q_2$
  (Remark A). This is the vertex condition, since every vertex of a simplex is simple and
  all triangles are in $M$. Then the image of $vert T$ is a section: every three of its
  points lie in the image of a wall, and no facet contains the four. Its four triangles lie
  with their relative interiors in the relative interiors of the images of the walls, so $M$
  is the set of all four triangles; (v) follows as before.

  _Step 7: both simplices._ The vertex condition says that $M$ does not contain the three
  triangles through a vertex, that is, $abs(M) <= 2$. Take $vb(xi)_0$ in the relative
  interior of $T_0(M)$, which is a triangle, an edge, or $T_0$ itself, and
  $P = conv(T_0 times {0} union {(vb(xi)_0, 1), (vb(xi)_0, -1)})$, the union of two
  simplices, convex by Remark B. The two apexes and $(vb(xi)_0, 0)$ are collinear, so the two
  facets at $tau$ lie in one hyperplane if and only if $vb(xi)_0 in aff tau$, that is, if and
  only if $tau in M$; for $tau in.not M$ the two hyperplanes
  ${ell(vb(xi)) minus.plus ell(vb(xi)_0) t = 0}$ support $P$ as in Step 6. The points of
  $vert T$ are vertices of $P$, since $vb(xi)_0$ is none of them, by the argument of (iv). (v) is as before.
]

In this proof each piece gets its own projective transformation; nothing has to be done
simultaneously for both. The tent form satisfies all four coplanarity conditions at once,
with the four parameters of the frame point; the map $psi$ then undoes the merging exactly
at the triangles that do not contain $vb(xi)_0$. The only obstruction is that a vertex of
$T$ may stop being a vertex, which is the vertex condition. The existence of the frame point
is the one place where the dimension enters: $d$ facets adjacent to a simplex facet, in
projective $d$-space. The theorem holds in every dimension $d >= 3$, with
the $(d - 2)$-faces of a $(d - 1)$-simplex in place of the triangles; this is proved in @p4-thm-gluing.

#example[
  #block(sticky: true)[The following gluings can be checked by hand.]
  #align(center, table(
      columns: 4,
      align: (left, left, left, left),
      table.header[pieces][$M$][vertex condition][result],
      [simplex, simplex], [$emptyset$], [holds], [the bipyramid over the tetrahedron, $lev = 4$ (@p2-ex-bipyramid)],
      [simplex, simplex], [one triangle], [holds], [the pyramid over the triangular bipyramid, $lev = 3$],
      [simplex, simplex], [two triangles], [holds], [the $2$-fold pyramid over a square, $lev = 2$],
      [simplex, simplex], [three or four], [fails], [none: a vertex would lie in three facets],
      [simplex and the pyramid over the triangular prism, at $T =$ apex and a triangle], [all four], [fails at the three vertices of the base, which are simple], [none],
      [the same], [the three triangles through the apex], [holds: the apex lies in five facets], [the prism over the tetrahedron, with $(f_0, f_3) = (8, 6)$],
    ))
  For the last row: removing a vertex of the prism over the tetrahedron leaves the pyramid
  over the triangular prism.
] <p2-ex-gluings>

#computation(name: [`code/part-2/glue_coordinates.py`])[
  @p2-thm-gluing was tested with exact rational coordinates. The pieces were the simplex, $hyp$ and the convex hulls of $58$ random sets of five to eight points with small integer coordinates; $g_2$ was between $0$ and $4$. For $600$ random choices of $Q_1$, $T_1$, $Q_2$, $T_2$, $beta$, $M$ the program built the
  point set of the proof and computed the facets of its convex hull. In all $562$ cases with the vertex condition the hull has exactly the
  incidence structure $Gamma$, with the labels; $abs(M) = 0, ..., 4$ and zero, one or
  two simplex pieces occur. In the $38$ cases without the vertex condition a vertex of $T$ is not
  a vertex of the union ($21$ cases), or both pieces are simplices and $abs(M) >= 3$, and there is nothing to build ($17$ cases).
] <p2-comp-gluing>

#remark[
  _Relation to known operations._ (1) For $M = emptyset$ the gluing is the connected sum
  along a simplex; the splitting along a missing tetrahedron, with additivity of $g_2$, is
  used in [ABN18].

  (2) _Pseudo-stacking._ Let $S$ be a simplex facet of $Q_2$ and $cal(F)$ a set of facets adjacent to $S$. Paffenholz and Werner [PW06, Def. 2.2] take the convex hull of $Q_2$ and a point $v$ that lies beyond $S$, in the hyperplanes of the facets in $cal(F)$ and beneath all other facets; their definition allows a second set $cal(N)$ of facets adjacent to $S$ that $v$ lies beyond, and here $cal(N) = emptyset$. Such a point exists after a projective transformation [PW06, Rem. 2.7, Lemma 2.8]. If the four vertices of $S$ remain vertices of $conv(Q_2 union {v})$, they are a section with the pieces $Q_2$ and the simplex $conv(S union {v})$, and $M$ is the set of the triangles at the facets in $cal(F)$. Conversely, in a gluing of $Q_2$ and a simplex the vertex of the simplex outside the section lies beyond $T_2$, in the hyperplanes of the facets $G_2^tau$, $tau in M$, and beneath all other facets of $Q_2$, because these are facets of the gluing. So the gluings with a simplex $Q_1$ and the vertex condition are the pseudo-stackings with $cal(N) = emptyset$ that keep all vertices. If the vertex condition fails, a vertex of $S$ is lost. The assumption of [PW06, Def. 2.5], that $cal(F)$ is _nonsimple_, is for $d = 4$ that no edge of $S$ in exactly three facets of $Q_2$ has both adjacent facets at $S$ in $cal(F)$; this is the edge condition of @p2-def-edge-condition for a simplex $Q_1$.

  (3) _The merge._ Let $P_1$ have a simplex facet $T_1$, and let $v$ be a simple vertex of a polytope $P_2$ that is not a simplex. The merge of Novik and Zheng [NZ24, Def. 4.1] is the union of projective images of $P_1$ and of the polytope $Q_2$ that results from the removal of $v$, along $T_1$ and the new facet $T_2$ of $Q_2$, such that the four facets of $P_1$ adjacent to $T_1$ and the corresponding four facets of $P_2$ through $v$ lie in common hyperplanes. By their Lemma 4.5 no vertex is lost. So the merge is $Gamma(P_1, T_1, Q_2, T_2, beta, M)$, where $M$ is the set of the triangles for which the facet of $P_2$ through $v$ is not a tetrahedron. Conversely, let $P_1$ and $Q_2$ be not simplices, and suppose that no vertex $p$ with all three triangles in $M$ has a simple image $beta(p)$ in $Q_2$. Then the gluing $P_2$ of $Q_2$ and a simplex with the same $M$ exists, and $Gamma(P_1, T_1, Q_2, T_2, beta, M)$ is the merge of $P_1$ and $P_2$.

  (4) The polar operation glues along simple vertices of the
  polars. We did not find the general statement, with all $M$, all $beta$ and the vertex
  condition, in the literature.
] <p2-rem-known-ops>

== Kinds of sections and generation by gluings <p2-sec-kinds>

#definition[
  A section $Sigma$ of $P$ is _of flip kind_ if one piece is a simplex and $m = 4$; it is
  _reducing_ if it is not of flip kind; and it is _proper_ if no piece is a simplex. A type
  is _section-irreducible_ if neither $P$ nor $P^*$ has a reducing section, and
  _section-prime_ if neither $P$ nor $P^*$ has a proper section.
] <p2-def-kinds>

The simplex is both. Both notions are invariant under polarity by definition, and a
section-irreducible type is section-prime, since a proper section is reducing.

#lemma[
  Let $Sigma$ be a section of $P$ with pieces $Q_1$, $Q_2$.
  + $lev(Q_k) <= lev(P)$, with equality if and only if the section is of flip kind and $Q_k$
    is the piece that is not a simplex. If the section is proper, both pieces have level at
    most $lev(P) - 2$.
  + If $Q_1$ is a simplex with the vertex $v$ outside $Sigma$, then $v$ is a simple vertex of
    $P$ whose neighbours are the vertices of $Sigma$, $Q_2 = conv(vert P without {v})$ is the
    result of the removal move of type I at $v$, and $m = 4 - q$. So the sections with a
    simplex piece are exactly the neighbour sets of the simple vertices; the section is of
    flip kind if and only if the move is a flip, and it is reducing with $m <= 3$ if and only
    if $q >= 1$.
  + A section with $m = 0$ is a splitting of a connected sum.
] <p2-lem-levels>

#proof[
  (1) By @p2-eq-level, $lev(P) - lev(Q_1) = lev(Q_2) + 4 - m >= 0$, with equality if and only if
  $lev(Q_2) = 0$ and $m = 4$. A polytope that is not a simplex has level at least $2$; so for
  a proper section $lev(P) - lev(Q_1) = lev(Q_2) + 4 - m >= 2$.

  (2) The vertex $v$ is the only vertex on side $1$. Near $vb(v)$ the polytopes $P$ and
  $Q_1$ coincide, so the neighbours of $v$ are the vertices of $Sigma$, and the facets of $P$
  through $v$ are the facets $G$ with $G inter Q_1$ one of the four facets of the simplex
  through $v$; different facets $G$ span different hyperplanes. So $phi(v) = 4$. The facet
  through $v$ that contains the triangle $tau$ is the tetrahedron $conv(tau union {v})$ if
  and only if it is not cut, that is, if and only if $tau$ is a $2$-face (@p2-prop-cut (3)); so
  $q = 4 - m$. The piece $Q_2$ has the vertices of $P$ other than $v$. Conversely the
  neighbours of a simple vertex are a section with a simplex piece by @p2-lem-inverse (2).

  (3) is @p2-prop-cut (4).
]

So a cut along a section of flip kind is a flip, and it does not lower the level. This is
why flip classes enter the next statement.

#definition[
  Let $Gen$ be the smallest class of combinatorial types of $4$-polytopes that contains the
  simplex and is closed under polarity and under the formal gluings with the vertex
  condition. A _derivation_ of a type is a finite rooted tree whose root is the type, in which
  every node without a child is a simplex and every other node is the polar of its one child or a
  formal gluing, with the vertex condition, of its two children; its _length_ is the number
  of nodes with a child.
] <p2-def-gen>

So $Gen$ is the class of the types that have a derivation.

#theorem(name: [generation by gluings])[
  + Every member of $Gen$ is elementary.
  + If one member of a flip class is in $Gen$, all are.
  + $Gen$ is the class of all elementary types if and only if every flip class of
    elementary types other than the simplex contains a type $P$ such that $P$ or $P^*$ has a
    reducing section.
] <p2-thm-generation>

#proof[
  (1) @p2-thm-gluing (2) and $g_2(P^*) = g_2(P)$.

  (2) Let $P'$ be obtained from $P$ by a flip. If the flip is of type I at $v$, then the
  neighbours of $v$ are a section of $P$ with the pieces $P'$ and a simplex
  (@p2-lem-inverse (2)), so $P$ is a gluing of $P'$ and a simplex with the vertex condition
  (@p2-thm-gluing (1)), and $P' in Gen$ implies $P in Gen$. If it is of type II, then $P'^*$ is
  obtained from $P^*$ by a flip of type I, so $P'^* in Gen$ implies $P^* in Gen$; and $Gen$
  is closed under polarity. So for a flip from $P$ to $P'$ of either type, $P' in Gen$
  implies $P in Gen$. By @p2-lem-inverse (1) there is also a flip from $P'$ to $P$, so
  $P in Gen$ implies $P' in Gen$.

  (3) "If": induction on the level. Let $cal(C)$ be a flip class of elementary types of level
  $lev > 0$, and $P in cal(C)$ a type such that $P$ or $P^*$ has a reducing section. Suppose
  that $P$ has one; otherwise pass to $P^*$, a member of the polar class and of the same
  level, and use that $Gen$ is closed under polarity. The pieces are elementary (@p2-prop-cut)
  and of level less than $lev$ (@p2-lem-levels (1)), so they are in $Gen$ by induction, and
  $P in Gen$ by @p2-thm-gluing (1); then all of $cal(C)$ is in $Gen$ by (2).

  "Only if": let $Gen$ contain all elementary types, let $cal(C)$ be a flip class other than
  that of the simplex, and $cal(C)^*$ the class of the polars. Among the members of
  $cal(C) union cal(C)^*$ choose one, $P$, with a derivation of smallest length. The root of
  this derivation is not a polarity, since otherwise $P^* in cal(C) union cal(C)^*$ would
  have a shorter derivation. So $P$ is a gluing, with the vertex condition, of two types with
  shorter derivations, and they are the pieces of a section $Sigma$ of $P$
  (@p2-thm-gluing (2)). This section is not of flip kind: otherwise the piece that is not a
  simplex is obtained from $P$ by a flip of type I (@p2-lem-levels (2)), so it is a member of
  $cal(C) union cal(C)^*$ with a shorter derivation. If $P in cal(C)$, this is the statement
  for $cal(C)$; if $P in cal(C)^*$, then $P^* in cal(C)$, and the polar $P$ of $P^*$ has a
  reducing section.
]

In fact $Gen$ is the class of all elementary types; that is, the simplex generates all elementary types of $4$-polytopes
under formal gluings with the vertex condition and polarity. This is proved in @p2-sec-reduction (@p2-cor-generation), with the decomposition theorem and with the
following proposition, which does not depend on it.

#proposition[
  Suppose that every elementary $4$-polytope is reduced to simplices by a sequence of steps of the following two kinds: a removal move; and the
  replacement of a polytope that is a connected sum along a simplex, or whose polar is one, by its two summands, respectively by the polars of the two summands of its polar. Then $Gen$ is the class of all
  elementary types. If $Gen$ is the class of all elementary types, then every elementary $4$-polytope other than the simplex has a section, or its polar has one.
] <p2-prop-implications>

#proof[
  Let a polytope $P$ that is not a simplex be reduced in this way. A reduction contains a
  step that is not a flip, since flips keep the level. The steps before the first such step
  stay in the flip class of $P$; let $P'$ be the member at which it is applied. If it is a
  removal move with $q >= 1$, then $P'$ (type I) or $P'^*$ (type II) has a section with a
  simplex piece and $m = 4 - q < 4$ (@p2-lem-levels (2)), which is reducing. If it is a
  splitting, $P'$ or $P'^*$ has a section with $m = 0$, which is reducing. So every flip class of elementary types other than the simplex contains
  a type $P$ such that $P$ or $P^*$ has a reducing section, and @p2-thm-generation (3) applies.

  Let $Gen$ contain all elementary types. Then every elementary type $P$ other than the simplex
  has a derivation; take one of smallest length. Its root is a gluing, and then $P$ has a
  section, or it is a polarity whose child $P^*$ has a gluing as root, since two polarities
  in a row could be removed, and then $P^*$ has a section.
]

So the existence of a section, in $P$ or $P^*$, is necessary for this; it is proved in @p2-cor-S. Because of flips it is not sufficient: seven census types are gluings only of a simplex and a polytope of
the same level as the result (@p2-comp-census-sections). A gluing of two polytopes that can be reduced by removal moves need not be reducible by the moves of its pieces, because
a removal move of a piece near the common tetrahedron is not a move of the gluing. So @p2-cor-generation does not directly imply @p2-thm-reduction; in the proof in @p2-sec-reduction moves near the common tetrahedron are avoided.

#computation(name: [`code/part-2/check_census.py` and `code/part-2/examples.py`])[
  Sections of the $6212$ census types other than the simplex and of their polars.
  + $6206$ types have a section, $6211$ have one in the polar, and every type has one in $P$
    or in $P^*$. The six types without a section are 7-12, 8-297, 9-2852, 9-8414, 9-20196,
    9-20409; the one type whose polar has none is 9-3, the pyramid over the cube.
  + Exactly seven types have only sections of flip kind, in $P$ and in $P^*$; these are the
    section-irreducible census types: the six types of (1) and 9-3. They are exactly the
    census types all of whose removal moves are flips.
  + Exactly $39$ types have only sections with a simplex piece, in $P$ and in $P^*$; these
    are the section-prime census types. The other $6173$ types have a proper section in $P$
    or $P^*$, and each of these has one with $m >= 1$; $716$ types are connected sums of two
    polytopes that are not simplices, in $P$ or $P^*$.
  + The level formula @p2-eq-level holds at every
    section, and both pieces have $g_2 = 0$.
] <p2-comp-census-sections>

Since every census type has a light element by counting, it is automatic in (1) that $P$ or $P^*$ has a section; now it is
also a case of @p2-cor-S. That the types without a section in (1) are pyramids is a case of @p2-thm-only-hyp. The numbers of
sections by $m$ and kind are in @p2-tab-sections-by-m; the polars have many more sections with
large $m$, as the census types have at most nine vertices but up to $17$ facets. The seven
types of (2) are pyramids and are described in @p2-sec-pyramids.

#figure(
  table(
    columns: 11,
    align: center,
    inset: 3.5pt,
    table.header(
      table.cell(rowspan: 2)[],
      table.cell(colspan: 2)[$m = 0$], table.cell(colspan: 2)[$m = 1$],
      table.cell(colspan: 2)[$m = 2$], table.cell(colspan: 2)[$m = 3$],
      table.cell(colspan: 2)[$m = 4$],
      [s], [p], [s], [p], [s], [p], [s], [p], [s], [p],
    ),
    [$P$], [$1337$], [$773$], [$5021$], [$2891$], [$7541$], [$4336$], [$4087$], [$2785$], [$326$], [$589$],
    [$P^*$], [$4$], [$0$], [$77$], [$21$], [$2956$], [$986$], [$33421$], [$19409$], [$14157$], [$55093$],
  ),
  caption: [Numbers of sections of the census types (row $P$) and of their polars (row
    $P^*$), by $m$; s: one piece is a simplex, p: proper. The sections with $m = 4$ and a
    simplex piece are those of flip kind.],
) <p2-tab-sections-by-m>

== Light elements under gluing <p2-sec-light>

Let $P = Gamma(Q_1, T_1, Q_2, T_2, beta, M)$ with the vertex condition. We write $T$ for the
common tetrahedron, $m_p$ for the number of triangles of $M$ through $p in vert T$, and
$phi_k (p)$ for the number of facets of $Q_k$ through $p$.

#lemma[
  + $phi_P (p) = phi_1(p) + phi_2(p) - 2 - m_p$ for $p in vert T$, and
    $phi_P (u) = phi_k (u)$ for a vertex $u$ of $Q_k$ outside $T$.
  + The tetrahedral facets of $P$ are the tetrahedral facets other than $T_k$ of $Q_1$ and
    $Q_2$ that are not one of the $G_k^tau$ with $tau in M$.
  + The simple vertices of $P$ are the simple vertices of $Q_1$, $Q_2$ outside $T$, and the
    $p in vert T$ with $phi_1(p) + phi_2(p) = 6 + m_p$; the latter needs $m_p = 2$ and $p$
    simple in both pieces, or $m_p = 3$ and ${phi_1(p), phi_2(p)} = {4, 5}$.
  + $v_4(P) + t_4(P) <= v_4(Q_1) + t_4(Q_1) + v_4(Q_2) + t_4(Q_2) - 2$.
] <p2-lem-light-gluing>

#proof[
  (1), (2) From the definition of $Gamma$: the facets through $p$ are those of $Q_1$ and
  $Q_2$ other than $T_k$, minus one for each united pair; $G_k^tau$ contains $p$ if and only
  if $p in tau$, because $G_k^tau inter T = tau$. A united facet has
  $f_0(G_1^tau) + f_0(G_2^tau) - 3 >= 5$ vertices. (3) We have $phi_k >= 4$ and $m_p <= 3$;
  the case $m_p = 3$ with $p$ simple in both pieces is excluded by the vertex condition.
  (4) By (3) a simple vertex of $P$ on $T$ is simple in $Q_1$ or in $Q_2$; the map that sends
  it to the same vertex in a piece where it is simple, and every other light element of $P$
  to itself, is injective into the light elements of the pieces other than $T_1$, $T_2$.
]

So a gluing creates no light elements, except that a vertex of $T$ may stay simple, and it
destroys the two facets $T_k$.

#definition[
  Let $T$ be a tetrahedral facet of $Q$. A light element of $Q$ is _near_ $T$ if it is $T$, a
  tetrahedral facet that shares a triangle with $T$, or a simple vertex of $T$; otherwise it
  is _far from_ $T$. Dually, near a simple vertex $v$ are $v$, the simple vertices adjacent
  to $v$ and the tetrahedral facets through $v$. The _defect_ $dfc(Q, T)$ is the number of
  light elements of $Q$ far from $T$.
] <p2-def-defect>

"Far" is a symmetric relation between light elements. In the simplex every light element has
exactly one far light element, the opposite one; so the simplex has defect $1$. A light
element of a polytope $P$ with a section $Sigma$ is _on side_ $k$ if it is a simple vertex on
side $k$, or a tetrahedral facet all of whose vertices lie in $Q_k$. A tetrahedral facet is
not cut, so it is on one side; a simple vertex in $Sigma$ is on neither.

#theorem[
  + Let $P$ have a section $Sigma$ with pieces $Q_1$, $Q_2$. Then the light elements of $Q_k$
    far from $conv Sigma$ are light elements of $P$, on side $k$. So $P$ has at least
    $dfc(Q_1, conv Sigma) + dfc(Q_2, conv Sigma)$ light elements, at least
    $dfc(Q_k, conv Sigma)$ of them on side $k$. Each of these light elements on side $1$ is
    far from every light element of $P$ on side $2$.
  + If $P$ is elementary, has a section, and has no simple vertex and no tetrahedral facet,
    then both pieces are elementary polytopes of defect $0$ with respect to $conv Sigma$, and
    no piece is a simplex.
  + Conversely, let $Q$ be an elementary polytope with a tetrahedral facet $T$ with
    $dfc(Q, T) = 0$ such that every vertex of $T$ lies in at least five facets of $Q$. Then
    the double $Gamma(Q, T, Q, T, "id", M)$, with $M$ the set of all four triangles, is an
    elementary $4$-polytope without simple vertex and without tetrahedral facet.
] <p2-thm-defect>

#proof[
  (1) A light element of $Q_k$ far from $conv Sigma$ is a simple vertex outside $Sigma$ or a
  tetrahedral facet that is not $conv Sigma$ and not one of the $G_k^tau$; by
  @p2-lem-light-gluing it is a light element of $P$. Let $X$ be such an element on side $1$ and
  $X'$ a light element of $P$ on side $2$. A vertex on side $1$ is not adjacent to a vertex
  on side $2$ (@p2-prop-cut (2)) and lies in no facet on side $2$, and a facet on side $1$
  contains no vertex on side $2$. If $X$ and $X'$ are tetrahedral facets, then
  $X inter X'$ lies in $Q_1 inter Q_2 = conv Sigma$; if it were a triangle $tau$, then $X$
  would be the facet of $Q_1$ other than $conv Sigma$ through $tau$, that is, $X = G_1^tau$,
  which is excluded.

  (2) follows from (1), since the simplex has defect $1$.

  (3) The vertex condition holds, as no vertex of $T$ is simple. By @p2-lem-light-gluing: the
  tetrahedral facets of $Q$ other than $T$ are among the $G^tau$, because the defect is $0$,
  and are united; for $p in vert T$, $phi_P (p) = 2 phi(p) - 5 >= 5$; and the vertices
  outside $T$ are not simple, because the defect is $0$. The double is elementary by
  @p2-thm-gluing.
]

The last sentence of (1) is false for arbitrary light elements on side $1$: in the bipyramid
over the tetrahedron (@p2-ex-bipyramid), for a triangle $tau$ of $Sigma$ the facets $G_1^tau$
and $G_2^tau$ are tetrahedra on different sides that share $tau$. In general the exception
is exactly this: two tetrahedral facets $G_1^tau$, $G_2^tau$ with $tau in.not M$.

A pair $(Q, T)$ of defect $0$ is an elementary polytope with a tetrahedral facet $T$ such that every other
tetrahedral facet shares a triangle with $T$ and every simple vertex lies in $T$. By @p2-cor-S and (2) an elementary $4$-polytope without light elements, or its polar, would be a gluing of two such pieces,
and by (3) one such pair in which no vertex of $T$ is simple would give an elementary $4$-polytope without light elements. In @p2-sec-light-exist we show that there is no pair of defect $0$ (@p2-thm-light-far). So the weak Steinitz statement holds, and (2) and (3) are statements about polytopes that do not
exist; we keep them because they show where the difficulty was.

#corollary[
  If $dfc(Q_1, T_1) >= k$ and $dfc(Q_2, T_2) >= k$, then every light element of the gluing
  $P$ that is not a vertex of $Sigma$ has at least $k$ far light elements, namely those of
  the other side that come from light elements of the other piece far from $T_1$,
  respectively $T_2$.
] <p2-cor-defect-propagation>

#proof[
  Let $X$ be a light element of $P$ on side $1$ and $X'$ a light element of $Q_2$ far from
  $T_2$. If $X$ is a simple vertex, or $X'$ is, the argument of @p2-thm-defect (1) applies. If
  both are tetrahedral facets and share a triangle $tau subset conv Sigma$, then
  $X' = G_2^tau$, which is excluded. (Here $X$ may be a facet $G_1^tau$ with
  $tau in.not M$.)
]

#remark[
  _A source of pairs of defect $0$._ Let $P_0$ be an elementary polytope with exactly one
  simple vertex $v$ and no tetrahedral facet. The flip at $v$ gives a polytope $Q$ with the
  new tetrahedral facet $T$ such that $dfc(Q, T) = 0$ and no vertex of $T$ is simple:
  $phi_Q (n_i) = phi_(P_0)(n_i) + 1 >= 6$, the other vertices keep their number of facets,
  and the tetrahedral facets of $Q$ are $T$ and facets $F_i without {v}$, which share a
  triangle with $T$. So two such polytopes glued "at their simple vertices" (the double of
  @p2-thm-defect (3), or the gluing of two different flipped polytopes with all four triangles
  merged) would be elementary without light elements. By @p2-thm-light-far (1) there is no such $P_0$, since two light elements far from each other are two light elements.
] <p2-rem-defect-source>

#remark[
  _How many light elements?_ We shall show with the decomposition theorem that every elementary $4$-polytope other than the simplex has at least four light elements, and for each of them at least two that are far from it (@p2-thm-four-light).
  An induction over gluings alone meets the following difficulty. To
  propagate "far from $X$" for a light element $X = p in Sigma$ that is simple in $P$ (the
  cases of @p2-lem-light-gluing (3)) one needs a light element of a piece far from $p$ that
  survives; applying the statement to $p$ in $Q_k$ in the case $m_p = 2$ leaves exactly one
  bad case, in which the only light element of $Q_k$ far from $p$ is the facet $G_k^tau$
  opposite to $p$ and $tau in M$.
] <p2-rem-far>

#computation(name: [`code/part-2/check_census.py`])[
  In every census type other than the simplex and in every polar of one, every light element has at least two far light elements. The minimal defect $2$ of a pair $(Q, T)$ is attained by exactly three types $Q$, 8-106 (the polar of 9-82), 9-2368
  and the self-polar type 9-547. The smallest number of light elements is $4$, attained only by 9-547 with
  $(f_0, f_3) = (9, 9)$, which has two simple vertices and two tetrahedral facets, against
  the bound $10 - lev = 2$ of @p2-thm-light. For random gluings see @p2-comp-light-count.
] <p2-comp-defect>
