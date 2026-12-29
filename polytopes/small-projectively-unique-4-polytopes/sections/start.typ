#import "../preamble.typ": *

= The start of the family <sec-start>

We cut $P$ five times and get a projectively unique polytope $X_0$ that has a zigzag corner.

== The polytope $X_0$

We define five linear forms $h_0, ..., h_4$ and points $vv(0), ..., vv(10), vb(w)$. Each form is zero at the four given vectors and positive at $vc(1)$. First let $vv(0)$ be the common point of the line $va(1) vB(1)$ and the plane $va(0) va(2) vc(2)$; both lie in the facet $R_0$. In the proof of @lem-X0 we show that all these points lie in $P$.

#figure(
  table(columns: 3, align: left, inset: (x: 7pt, y: 4pt), stroke: none, table.hline(stroke: 0.5pt),
    [form], [is zero at], [new points on it], table.hline(stroke: 0.3pt),
    $h_0$, $va(3), vB(3), vd(1), vv(0)$, $vv(1) in va(1) va(2), quad vv(2) in va(2) vB(2), quad vb(w) in va(2) vc(2), quad vv(3) in vB(1) vc(0)$,
    $h_1$, $va(0), va(2), vc(2), vv(3)$, [],
    $h_2$, $vc(4), vd(2), vv(2), vb(w)$, $vv(4) in va(3) vB(3), quad vv(5) in vB(3) vc(2), quad vv(6) in vB(3) vd(0)$,
    $h_3$, $va(4), vc(4), vv(4), vv(6)$, [],
    $h_4$, $vv(1), vv(3), vv(4), vv(5)$, $vv(7) in vb(w) vc(2), quad vv(8) in vb(w) vd(2), quad vv(9) in vb(w) vv(0), quad vv(10) in vb(w) vv(2)$,
    table.hline(stroke: 0.5pt)),
  kind: table,
  caption: [The five cuts. For example, $vv(1)$ is the point of the line $va(1) va(2)$ at which $h_0$ is zero. The points of $h_0$ on the edges $va(0) vB(1)$, $vB(1) vc(2)$, $va(2) vd(2)$, the point of $h_2$ on $vB(3) va(4)$, and $vb(w)$ are cut off again later, so they are not vertices of $X_0$.],
) <tab-cuts>

_What the cuts do._ The forms $h_0$ and $h_2$ remove the vertices $va(2), vB(1)$ and $vB(3)$ of $P$, and $h_4$ removes the point $vb(w)$ again. The form $h_1$ removes the points of $h_0$ on the edges $va(0) vB(1)$ and $vB(1) vc(2)$, and $h_3$ removes the point of $h_2$ on the edge $vB(3) va(4)$. In the end $h_2, h_3, h_4$ are three of the facets at the vertex $vv(4)$ of the corner (@tab-X0corner). The five cuts were found by a computer search; we do not know a more conceptual reason for them.

#lemma[
  Let $X_0$ be the set of all points of $P$ at which $h_0, ..., h_4$ are nonnegative. Then $X_0$ is a $4$-polytope with $29$ vertices and $29$ facets. The vertices are $vv(0), ..., vv(10)$ and the vertices of $P$ except $va(2), vB(1), vB(3)$. The facets and their vertices are those in @tab-X0. The $f$-vector is $(29, 103, 103, 29)$.
] <lem-X0>
#proof[
  _The new points lie in $P$._ The five vertices $va(1), vB(1), va(0), va(2), vc(2)$ lie on the facet $R_0$, so there is a relation
  $ mu_1 va(1) + mu_2 vB(1) = mu_3 va(0) + mu_4 va(2) + mu_5 vc(2) $
  with coefficients that are not all zero. We apply $S_0, T_0, R_1, S_5$. Each of them is positive at two of the five vertices and zero at the others:
  $ & S_0: mu_2 S_0(vB(1)) = mu_3 S_0(va(0)), quad & & T_0: mu_1 T_0(va(1)) = mu_4 T_0(va(2)), \
    & R_1: 0 = mu_3 R_1(va(0)) + mu_5 R_1(vc(2)), quad & & S_5: 0 = mu_4 S_5(va(2)) + mu_5 S_5(vc(2)). $
  So $mu_1, mu_2, mu_3, mu_4$ have the same sign, say positive, and $vv(0) = mu_1 va(1) + mu_2 vB(1)$ lies between $va(1)$ and $vB(1)$. Each other new point is the zero of a form $h_j$ on a line through two points in @tab-cuts. It lies between them, because $h_j$ is negative at one and positive at the other: the values
  $ h_0(va(2)), quad h_0(vB(1)), quad h_2(vB(3)), quad h_4(vb(w)) $ <eq-negative>
  are negative, and the other end is always a point of $X_0$. Here $h_0(vB(1)) < 0$ follows from $h_0(vv(0)) = 0 < h_0(va(1))$.

  _Incidences._ A point between two points of $P$ lies on exactly the old facets that contain both. This gives the left part of @tab-X0. The right part follows from the definitions, and from the fact that a form with two zeros on a line is zero on the whole line. For example, $h_0$ is zero at $va(3), vB(3)$, so at $vv(4)$; and $h_1$ is zero on the plane $va(0) va(2) vc(2)$, so at $vv(0)$ and $vb(w)$.

  _Signs._ The old forms are nonnegative on $P$. We have to know that $h_0, ..., h_4$ are positive at the points of $X_0$ that are not listed in @tab-X0. These are $5 dot 29 - 35 = 110$ numbers in $QQ(xi)$. We checked these signs and the three remaining ones in @eq-negative with exact arithmetic on a computer. The values are listed in @tab-form-values in the appendix.

  _Nothing is missing._ Let $C$ be the cone over the $29$ points. The $29$ forms are nonnegative on $C$. By @tab-X0 each of the points is the only one among them on all the facets that contain it, so it is a vertex of $C$. Each form has at least three of the points in common with another form, and it is zero at a further point where the other form is positive. So its zeros span a space of dimension $4$, and it is a facet of $C$. For each of the $29$ facets, with $v$ points, the sets with at least three points that it has in common with the others satisfy $sum (|A| - 2) = 2 v - 4$. For example, $h_3$ has $4$ points and has triangles in common with $R_2, R_3, S_3, h_2$. As in the proof of @prop-exists, these sets are all the $2$-faces, and $C$ has no other facets. So $C = X_0$. The facets have $206$ $2$-faces in total, so $f_2 = 103$, and $f_1 = 103$ by Euler's formula.
]

#figure(
  {
    set text(size: 8.8pt)
    let v = vv
    let l(..x) = x.pos().join(h(0.28em))
    table(columns: 6, align: left, inset: (x: 5pt, y: 3pt), stroke: none, table.hline(stroke: 0.5pt),
      [old facet], [new], [old facet], [new], [new facet], [all vertices], table.hline(stroke: 0.3pt),
      $T_0$, v(3), $R_1$, l(v(0), v(1), v(2)), $h_0$, l(va(3), vd(1), v(0), v(1), v(2), v(3), v(4), v(9), v(10)),
      $T_2$, l(v(5), v(7), v(8)), $R_2$, l(v(2), v(4)), $h_1$, l(va(0), vc(2), v(0), v(3), v(7), v(9)),
      $Q_1$, l(v(0), v(3)), $R_3$, l(v(4), v(6)), $h_2$, l(vc(4), vd(2), v(2), v(4), v(5), v(6), v(8), v(10)),
      $Q_2$, l(v(2), v(7), v(8), v(10)), $S_0$, l(v(1), v(2), v(7), v(10)), $h_3$, l(va(4), vc(4), v(4), v(6)),
      $Q_3$, l(v(4), v(5), v(6)), $S_1$, l(v(3), v(4), v(5), v(7)), $h_4$, l(v(1), v(3), v(4), v(5), v(7), v(8), v(9), v(10)),
      $R_0$, l(v(0), v(1), v(7), v(9)), $S_3$, l(v(5), v(6)), [], [],
      [], [], $S_5$, l(v(0), v(3)), [], [],
      table.hline(stroke: 0.5pt))
  },
  kind: table,
  caption: [The facets of $X_0$. An old facet has its vertices in $P$ (@tab-facets, with the indices shifted) without $va(2), vB(1), vB(3)$, and the new vertices given here. The other $11$ old facets have no new vertex.],
) <tab-X0>

== $X_0$ is projectively unique

#proposition[
  The polytope $X_0$ is projectively unique.
] <prop-X0>
#proof[
  Let $Y$ be a polytope with the face lattice of $X_0$. We use the same names for its vertices and facets. All statements below about zeros and signs can be read off from @tab-X0.

  _The lost vertices are still there._ The four points $vc(2), vv(7), vB(2), vv(2)$ lie on $Q_2$ and $S_0$, so the lines $vc(2) vv(7)$ and $vB(2) vv(2)$ lie in a space of dimension $3$ and have a common vector $va(2)$. In the same way we find $vB(1)$ and $vB(3)$:
  #block(breakable: false, width: 100%, align(center, { set par(justify: false); table(columns: 5, align: left, inset: (x: 7pt, y: 3.4pt), stroke: none, table.hline(stroke: 0.5pt),
    [vector], [lies on the lines], [in the facets], [so it lies on the facets], [form that is zero on the second line, positive on the first], table.hline(stroke: 0.3pt),
    $va(2)$, $vc(2) vv(7), thick vB(2) vv(2)$, $Q_2, S_0$, $T_2, Q_2, R_0, R_1, R_2, S_0, S_1$, $R_1$,
    $vB(1)$, $vc(0) vv(3), thick va(1) vv(0)$, $Q_1, S_5$, $T_0, Q_1, R_0, R_1, S_1, S_5$, $R_0$,
    $vB(3)$, $vc(2) vv(5), thick va(3) vv(4)$, $Q_3, S_1$, $T_2, Q_3, R_2, R_3, S_1, S_3$, $R_2$,
    table.hline(stroke: 0.5pt)) }))
  The form in the last column is zero at the new vector and positive at both points of the first line. So the two lines are different, and if we choose the signs of the vectors well, then after scaling
  $ va(2) = vv(7) - s vc(2), quad vB(1) = vv(3) - s' vc(0), quad vB(3) = vv(5) - s'' vc(2) quad "with" s, s', s'' > 0. $ <eq-lost>
  The three vectors lie on all facets $T_i, Q_i, R_i, S_i$ on which they lie in $P$.

  _@prop-config applies._ Condition (1) holds by @eq-planes, because two different facets have a space of dimension $3$ in common. For (2) take the forms $T_i, Q_i, S_i$ of $Y$. By @eq-lost a form that is zero at $vc(2)$ and positive at $vv(7)$ is positive at $va(2)$, and similarly for $vB(1)$ and $vB(3)$. With this we read off all signs in @tab-signs. The signs at the lost vertices are those of $Q_3, Q_5, S_3$ at $va(2)$, of $T_4, Q_3$ at $vB(1)$ and of $T_0, Q_5$ at $vB(3)$. These forms are zero at $vc(2)$, $vc(0)$, $vc(2)$ and positive at $vv(7)$, $vv(3)$, $vv(5)$, respectively.

  The vectors span $RR^5$, since the facet $R_4$ contains no $vv(j)$ and there is a vertex of $P$ outside of $R_4$. So by @prop-config there is a linear isomorphism that maps the vectors of $P$ to positive multiples of the vectors $va(i), vB(i), vc(i), vd(i)$ of $Y$. We apply its inverse to $Y$, scale the vectors, and assume that it is the identity.

  _The other vertices._ Now the $21$ vectors, and so the forms $T_i, Q_i, R_i, S_i$, are the same in $Y$ and in $X_0$. We go through @tab-cuts and see that $Y$ is given by the same construction. In $X_0$ the four vectors in each row of the table are linearly independent, so they determine the form up to a factor: the facets $S_1, R_0, R_2, R_3, S_1$ of $P$, in this order, contain three of them, but not $vv(0), vv(3), vb(w), vc(4), vv(1)$, respectively; and the three are different vertices of $P$ or of $X_0$.
  - Each of $vv(0), ..., vv(7)$ lies on an edge line of $P$, because in @tab-X0 it lies on all old facets through this edge: $vv(0), vv(1), vv(2), vv(3)$ on $va(1) vB(1)$, $va(1) va(2)$, $va(2) vB(2)$, $vB(1) vc(0)$, then $vv(4), vv(5), vv(6)$ on $va(3) vB(3)$, $vB(3) vc(2)$, $vB(3) vd(0)$, and $vv(7)$ on $va(2) vc(2)$.
  - $h_1$ contains $vc(2), vv(7)$, so $va(2)$; and $h_0$ contains $va(3), vv(4)$, so $vB(3)$. So $R_0 inter h_1$ is spanned by $va(0), va(2), vc(2)$. It contains $vv(0)$, as in the construction.
  - The form $h_0$ is positive at $vc(2)$. Let $vb(w)$ be the common point of $h_0$ and the line $va(2) vc(2)$. The line $vv(2) vv(10)$ is $Q_2 inter S_0 inter h_0$, so it contains $vb(w)$, and $h_2$ contains this line.
  - So $h_0, ..., h_4$ are zero at the vectors in @tab-cuts, and $vv(1), ..., vv(7)$ are the points given there. The last three points are the common zeros of $T_2, Q_2, h_2, h_4$, of $R_0, h_0, h_1, h_4$ and of $Q_2, S_0, h_0, h_2, h_4$. These are all the facets through $vv(8)$, $vv(9)$ and $vv(10)$, respectively, so they have only the multiples of this vertex in common.
  So all forms and points are determined one after the other, as in $X_0$. The form $T_3$ is positive at all $vv(j)$, so their signs are determined, too.
]

== The cuts are possible

#lemma[
  The polytope $X_0$ has a zigzag corner with number $0$ and the names in @tab-X0corner, and the first and the second cut are possible.
] <lem-start>

#figure(
  table(columns: 18, align: center + horizon, inset: (x: 3.4pt, y: 4.5pt),
    [name], $vb(u)$, $vb(f)_0$, $vb(f)_1$, $vb(y)_0$, $vb(y)_1$, $vb(k)_0$, $vb(k)_1$, $vb(l)_0$, $vb(l)_1$, $U_0$, $U_1$, $V_0$, $V_1$, $W_0$, $W_1$, $N_0$, $N_1$,
    [in $X_0$], $vv(4)$, $vv(5)$, $vv(6)$, $vc(2)$, $vc(4)$, $vv(8)$, $vd(0)$, $vv(7)$, $va(4)$, $h_2$, $Q_3$, $S_1$, $h_3$, $h_4$, $R_3$, $T_2$, $S_3$),
  kind: table,
  caption: [The zigzag corner of $X_0$.],
) <tab-X0corner>
#proof[
  Two vertices are joined by an edge if and only if no third vertex lies on all the facets that contain both. So by @tab-X0 the edges at $vv(5)$ and $vv(6)$ are
  #align(center, table(columns: 6, align: left, inset: (x: 6pt, y: 3pt), stroke: none,
    $vv(5) vv(4)$, $Q_3, S_1, h_2, h_4$, $vv(5) vc(2)$, $Q_3, S_1, S_3, T_2$, $vv(5) vv(6)$, $Q_3, S_3, h_2$,
    $vv(5) vc(4)$, $S_3, T_2, h_2$, $vv(5) vv(8)$, $T_2, h_2, h_4$, $vv(5) vv(7)$, $S_1, T_2, h_4$,
    $vv(6) vv(4)$, $Q_3, R_3, h_2, h_3$, $vv(6) vc(4)$, $S_3, h_2, h_3$, $vv(6) va(4)$, $R_3, S_3, h_3$,
    $vv(6) vd(0)$, $Q_3, R_3, S_3$, [], [], [], []))
  This is @tab-corner for $n = 0$. Moreover $vv(8)$ is not on $h_3$, and $vd(0)$ is not on $S_1$. The _first cut_ is possible by @lem-test with $L = Q_2$: this facet contains $vb(k)_0 = vv(8)$ and $vb(y)_0 = vc(2)$, but not $vb(f)_0 = vv(5)$ and not $vb(y)_1 = vc(4)$.

  _The second cut._ By @lem-H for $n = 1$ the form $N_3$ is zero at $vb(k)_1 = vd(0)$, $vb(l)_1 = va(4)$ and at $vb(y)_2$, and it is negative at $vb(f)_1 = vv(6)$. We have to show that it is positive at $vb(y)_1 = vc(4)$. The point $vv(6)$ is a positive combination of $vB(3)$ and $vd(0)$, so $N_3 (vB(3)) < 0$. The point $vb(y)_2$ on the edge $vv(5) vc(2)$ is a positive combination of $vB(3)$ and $vc(2)$, so $N_3 (vc(2)) > 0$.

  The five vertices $vc(2), va(4), vd(0), vB(3), vc(4)$ of $P$ lie on the facet $S_3$. So there is a relation
  $ lambda_1 vc(2) + lambda_2 va(4) = lambda_3 vd(0) + lambda_4 vB(3) + lambda_5 vc(4) $ <eq-second>
  with coefficients that are not all zero. We show that all of them have the same sign. We apply four facets of $P$; all other terms are zero by @tab-facets:
  $ T_2: lambda_2 T_2(va(4)) = lambda_3 T_2(vd(0)), quad Q_3: lambda_2 Q_3(va(4)) = lambda_5 Q_3(vc(4)), quad R_3: lambda_1 R_3(vc(2)) = lambda_5 R_3(vc(4)). $
  So $lambda_1, lambda_2, lambda_3, lambda_5$ have the same sign, say positive (if they were zero, then $lambda_4 vB(3) = 0$, so all would be zero). By @tab-values $T_2(va(4)) = T_0(va(2)) = xi$ and $T_2(vd(0)) = T_0(vd(1)) = (xi + 1)(2 xi + 3) > xi$, so $lambda_2 > lambda_3$. The fourth facet is $Q_5$. It is zero at $vc(2), vc(4)$, and it has the same value $2 xi^2 - xi - 2 > 0$ at $va(4)$ and $vd(0)$. So $lambda_4 Q_5(vB(3)) = (lambda_2 - lambda_3)(2 xi^2 - xi - 2) > 0$. Now we apply $N_3$ to @eq-second and get $lambda_5 N_3 (vc(4)) = lambda_1 N_3 (vc(2)) - lambda_4 N_3 (vB(3)) > 0$.
]

== The infinite family

By @prop-X0, @lem-start and @thm-forever there is an infinite sequence $X_0, X_1, X_2, ...$ of projectively unique $4$-polytopes, and $X_n$ has $29 + n$ vertices and $29 + n$ facets. This proves @thm-main.

#lemma[
  If $X$ is a projectively unique polytope, then so is the pyramid over $X$.
] <lem-pyramid>
#proof[
  For $d$-polytopes we use the definition of @sec-unique with cones in $RR^(d+1)$. A polytope with the face lattice of the pyramid is a pyramid over a facet $Y$ with the face lattice of $X$. A linear isomorphism from $X$ onto $Y$ extends to the vector spaces spanned by the two pyramids such that it maps the apex to the apex.
]

Different polytopes $X_n$ have different numbers of vertices, and so do the iterated pyramids over them. This gives infinitely many projectively unique $d$-polytopes for every $d >= 4$. For $d <= 3$ there are only finitely many, see the introduction. This proves @cor-dimensions.

#remark[
  The _natural guess_ for the dimension of the centered realization space $R0(X)$ of a $4$-polytope $X$ is $NG(X) = 4 (f_0 + f_3) - f_(03)$, where $f_(03)$ is the number of incidences between vertices and facets [RSZ20, Def. 3.2]. We have $NG(P) = 4 dot 45 - 156 = 24$ and $NG(X_0) = 4 dot 58 - 208 = 24$. A cut adds one vertex, one facet and $-6 + 4 + 4 + 6 = 8$ incidences, so $NG(X_n) = 24$ for all $n$. This is the dimension of the group of projective transformations of $RR^4$. The remark is not used in the proofs.
] <rem-natural-guess>
