#import "../preamble.typ": *

= The linking pairing <sec-pairing>

== Definition <sec-def>

Fix an orientation $o$ of $W$.

*The $1$-cycle of a stress of $P$.* For every admissible pair ${i, k}$ of vertices choose an
order $(i, k)$ and a _path_ $gamma_(i k) in C_1 (X_0; bb(Z))$ from $i$ to $k$: the edge
oriented from $i$ to $k$, or, for a chord of the $2$-face $G$, one of the two arcs of the
boundary of $G$ from $i$ to $k$. So $partial gamma_(i k) = [k] - [i]$. For $L in Sfull (P)$ put
$ z_L = sum_({i, k}) L_(i k) (vb(V)_i and vb(V)_k) dot gamma_(i k) in C_1 (X_0; Lambda^2 W) , $ <eq-zL>
the sum over the unordered admissible pairs ${i, k}$, each taken once. The summand does not
depend on the order chosen for the pair.

*The $2$-cocycle of a stress of $P^*$.* Let ${j, j'}$ be a pair of facets that contain a common
edge $e$. A _path_ from $F_j$ to $F_(j')$ is one of the two arcs
$F_j = F^0, F^1, ..., F^r = F_(j')$ in the cyclic sequence of the facets around $e$; consecutive
facets are adjacent, and we put $G^s = F^(s-1) inter F^s$. For an adjacent pair the arc with
$r = 1$ is called the _direct step_. For a path $pi$ put
$ nu(pi) = sum_(s = 1)^r [F^s : G^s] dot (G^s)^or in C^2 (X_0; bb(Z)) . $ <eq-nu>
For $M in Sfull (P^*)$, with a chosen order and a path $pi_(j j')$ for every admissible pair of
facets, put
$ c_M = sum_({j, j'}) M_(j j') (H_j and H_(j')) dot nu(pi_(j j')) in C^2 (X_0; Lambda^2 W^*) , $ <eq-cM>
the sum over the unordered admissible pairs ${j, j'}$ of facets, each taken once. Again the
summand does not depend on the order, because reversing a path changes the sign of $nu$ by
@lem-inc (2).

#definition[
  For $L in Sfull (P)$ and $M in Sfull (P^*)$,
  $ lk_o (L, M) = ip(Y, c_M) = sum_G ip(Y(G), c_M (G)) quad
    "for any" Y in C_2 (X_0; Lambda^2 W) "with" partial Y = z_L , $ <eq-lk>
  the sum over the $2$-faces $G$ of $P$.
] <def-lk>

In words: $z_L$ is a $1$-cycle of $partial P$ with coefficients in $Lambda^2 W$; $c_M$ is the
cochain dual to a $1$-cycle of $partial P^*$ with coefficients in $Lambda^2 W^*$, which runs
along the paths $pi_(j j')$ (@fig-cycles); and $lk_o (L, M)$ is the linking number of the two
cycles in the $3$-sphere, with the coefficients contracted by
$Lambda^2 W times Lambda^2 W^* -> bb(R)$. That $Y$ exists and that the number does not depend
on the choices is @thm-well below.

#figure(
  grid(columns: 2, column-gutter: 1.3cm, align: horizon,
    cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let R = 5
      let ga(s) = 90deg - 36deg - s * 72deg      // direction of G_(s+1)
      let fa(s) = 90deg - s * 72deg              // direction of F_(s+1)
      let pt(a, r) = (r * calc.cos(a), r * calc.sin(a))
      let F = range(R).map(s => pt(fa(s), 1.15))
      // the 2-faces crossed by the path
      line((0, 0), pt(ga(0), 1.75), stroke: 3.2pt + lblue)
      line((0, 0), pt(ga(1), 1.75), stroke: 3.2pt + lblue)
      for s in range(R) {
        line((0, 0), pt(ga(s), 1.75), stroke: 0.6pt)
        content(pt(ga(s), 2.02), text(size: 8pt, $G_#(calc.rem(s + 1, R) + 1)$))
      }
      line(..F, close: true, stroke: 0.6pt + gray)
      line(F.at(0), F.at(1), F.at(2), stroke: 1.5pt)
      line(F.at(0), F.at(2), stroke: (thickness: 0.7pt, dash: "dashed"))
      for s in range(R) {
        circle(F.at(s), radius: 0.06, fill: white, stroke: 0.6pt)
        content(pt(fa(s), 1.45), text(size: 8pt, $F_#(s + 1)$))
      }
      circle((0, 0), radius: 0.07, fill: black)
      content((-0.2, -0.17), text(size: 8.5pt, $e$))
      content((0, -2.5), text(size: 8.5pt)[(a)])
    }),
    cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let z = ((-1.5, -0.45), (0.1, -0.85), (1.5, -0.3), (0.9, 0.55), (-0.7, 0.6))
      let c = (0.25, -0.05)
      let low = (0.55, -1.55)
      // exit point of the segment c -> low from the disc (on the side z1 z2)
      let ex = (0.36, -0.6)
      line(ex, low, (2.3, -1.1), (2.25, 1.15), (0.05, 1.45), stroke: 1pt + gray.darken(25%))
      line(..z, close: true, fill: lblue, stroke: 1.3pt)
      line(c, ex, stroke: (paint: gray.darken(25%), thickness: 1pt, dash: "dashed"))
      line((0.05, 1.45), c, stroke: 1pt + gray.darken(25%))
      circle(c, radius: 0.05, fill: white, stroke: 0.6pt)
      for p in z { circle(p, radius: 0.05, fill: black) }
      content((-1.45, 0.25), text(size: 8.5pt, $z_L$))
      content((-0.45, -0.05), text(size: 8.5pt, $Y$))
      content((2.72, 0.1), text(size: 8.5pt, $z_M$))
      content((0.4, -2.5), text(size: 8.5pt)[(b)])
    }),
  ),
  caption: [(a) A section of $partial P$ transverse to an edge $e$ (the black point): the
    $2$-faces $G_1, ..., G_R$ through $e$ are the rays and the facets $F_1, ..., F_R$ the sectors
    between them (here $R = 5$). The facets are the vertices of the polygon $e^*$ of $P^*$
    (white), and the side $F_(s-1) F_s$ of $e^*$ crosses $G_s$. The chord $F_1 F_3$ of $e^*$
    (dashed) is a bar of $P^*$ that is not an edge; it is represented by a path around $e$,
    here $F_1, F_2, F_3$ (bold), which crosses $G_2$ and $G_3$ (blue). Its cochain is
    $nu(pi) = [F_2 : G_2] G_2^or + [F_3 : G_3] G_3^or$. (b) The pairing: the cycle $z_L$ of a
    stress of $P$ bounds a $2$-chain $Y$ (blue), and $lk(L, M)$ counts, with coefficients, how
    the $1$-cycle of a stress of $P^*$ (the cycle $z_M$ of @sec-symmetry, whose dual cochain is
    $c_M$) passes through $Y$.],
) <fig-cycles>

== An example: the product of two triangles <sec-example>

#example[
  Let $vb(a)_0, vb(a)_1, vb(a)_2, vb(b)_0, vb(b)_1, vb(b)_2$ be the standard basis of
  $bb(R)^3 plus.o bb(R)^3$, with coordinates $x_0, x_1, x_2, y_0, y_1, y_2$, and
  $ W = { x_0 + x_1 + x_2 = y_0 + y_1 + y_2 } , quad vb(V)_(i j) = vb(a)_i + vb(b)_j quad (i, j in bb(Z) \/ 3) . $
  The nine vectors $vb(V)_(i j)$ span the extreme rays of a cone $C subset W$ over the product
  $P$ of two triangles. Its facet forms are the restrictions of the coordinates: $x_i$ for the
  facet $A_i = {(i', j) : i' != i}$ and $y_j$ for the facet $B_j = {(i, j') : j' != j}$, six
  triangular prisms. The $2$-faces are the nine squares $G_(i j) = A_(i-1) inter B_(j-1)$ with
  the vertices $(i, j), (i+1, j), (i+1, j+1), (i, j+1)$, and the six triangles
  $G'_j = B_(j+1) inter B_(j-1)$ with the vertices $(0, j), (1, j), (2, j)$ and
  $G''_i = A_(i+1) inter A_(i-1)$ with the vertices $(i, 0), (i, 1), (i, 2)$. So
  $f_0 + f_3 = 15$, $f_(0 3) = 36$ and $g_2 (P) = 1$ by @eq-intro-sym.

  _The stress of $P$._ Every pair of vertices is admissible: it is an edge (if the two vertices
  agree in one index) or a diagonal of one of the squares. The linear dependencies of the
  $vb(V)_(i j)$ are the vectors $(s_i t_j)_(i, j)$ with $sum_i s_i = sum_j t_j = 0$ and their sums, a
  space of dimension $4$; so $Sfull (P)$, the space of the symmetric matrices with rows in this
  space, has dimension $10$. For a square $G$ the space $Planar(G)$ is spanned by
  the matrix $(epsilon_p epsilon_q)_(p, q)$, where $epsilon$ is the dependency with the values
  $1, -1, 1, -1$ at the vertices of $G$ in cyclic order; this matrix has the same entry $1$ on
  both diagonals of $G$.
  So $dim S(P) = 10 - 9 = 1$. Let $J$ be the antisymmetric $3 times 3$ matrix with
  $J_(i, i+1) = 1$, and
  $ L^0_((i, j), (k, l)) = J_(i k) J_(j l) . $
  The rows of $J$ have sum $0$, so
  $sum_(k, l) J_(i k) J_(j l) (vb(a)_k + vb(b)_l) = vb(0)$, and $L^0 in Sfull (P)$. It
  vanishes on the edges and on the diagonal, and on the two diagonals of every square it has the
  values $+1$ (on ${(i, j), (i+1, j+1)}$) and $-1$ (on ${(i+1, j), (i, j+1)}$). So $L^0$ is not a
  sum of planar stresses, and its class spans $S(P)$ (@fig-example, left).

  _The stress of $P^*$._ The forms satisfy the one relation
  $x_0 + x_1 + x_2 - y_0 - y_1 - y_2 = 0$ on $W$. Every edge of $P$ lies in exactly three
  facets, and any two facets have a common $2$-face. So all $2$-faces of $P^*$ are triangles,
  all pairs of facets are edges of $P^*$, there are no planar stresses, and
  $S(P^*) = Sfull (P^*)$ is spanned by the following matrix (@fig-example, right):
  $ M^0 = vb(d) vb(d)^t , quad vb(d) = (1, 1, 1, -1, -1, -1) : quad
    M^0_(A_i A_(i')) = M^0_(B_j B_(j')) = 1 , quad M^0_(A_i B_j) = -1 . $

  _The cycle and a bounding chain._ For the chord from $(i, j)$ to $(i+1, j plus.minus 1)$ take
  the path through $(i+1, j)$. Write $e_(i j)$ for the edge oriented from $(i, j)$ to $(i+1, j)$
  and $e'_(i j)$ for the edge oriented from $(i, j)$ to $(i, j+1)$. Collecting the coefficients in
  @eq-zL gives
  $ z_(L^0) = sum_(i, j) vb(V)_(i j) and (vb(b)_(j+1) - vb(b)_(j-1)) dot e_(i j)
     + sum_(i, j) (vb(V)_(i-1, j) and vb(V)_(i, j+1) + vb(V)_(i-1, j+1) and vb(V)_(i j)) dot e'_(i j) . $
  Orient $G_(i j)$ by $((i, j), (i+1, j), (i+1, j+1))$, $G'_j$ by $((0, j), (1, j), (2, j))$ and
  $G''_i$ by $((i, 0), (i, 1), (i, 2))$. Then
  $partial G_(i j) = e_(i j) + e'_(i+1, j) - e_(i, j+1) - e'_(i j)$,
  $partial G'_j = sum_i e_(i j)$ and $partial G''_i = sum_j e'_(i j)$. A direct computation shows that
  $partial Y = z_(L^0)$ for the chain $Y$ with
  $ Y(G_(i j)) &= 1/3 vb(V)_(i j) and (vb(b)_j + vb(b)_(j+1) - 2 vb(b)_(j-1)) , quad
    Y(G'_j) = 2/3 (vb(b)_1 - vb(b)_0) and (vb(b)_2 - vb(b)_0) , \
    Y(G''_i) &= 2/3 (vb(a)_(i-1) - vb(a)_i) and (vb(V)_(i 0) + vb(V)_(i 1) + vb(V)_(i 2)) . $
  For example, the coefficient of $partial Y$ at $e_(i j)$ is
  $Y(G_(i j)) - Y(G_(i, j-1)) + Y(G'_j)$, which is
  $vb(V)_(i j) and (vb(b)_(j+1) - vb(b)_(j-1))$.

  _The cocycle._ All pairs of facets are adjacent, and we take the direct steps. Let $o$ be the
  orientation of $W$ for which the basis
  $(vb(V)_(0 0), vb(V)_(1 0), vb(V)_(2 0), vb(V)_(0 1), vb(V)_(0 2))$ is positive. By
  @eq-incidence, with $p = (i-1, j)$, $q = (i, j-1)$ for the first number,
  $ [B_(j-1) : G_(i j)] = -1 , quad [B_(j-1) : G'_j] = +1 , quad [A_(i-1) : G''_i] = +1 $
  for all $i, j$. So, by @eq-cM with the orders $(A_(i-1), B_(j-1))$, $(B_(j+1), B_(j-1))$ and
  $(A_(i+1), A_(i-1))$,
  $ c_(M^0) (G_(i j)) = x_(i-1) and y_(j-1) , quad c_(M^0) (G'_j) = y_(j+1) and y_(j-1) , quad
    c_(M^0) (G''_i) = x_(i+1) and x_(i-1) . $

  _The pairing._ The form $x_(i-1)$ vanishes on $vb(V)_(i j)$ and on the $vb(b)_j$, so
  $ip(Y(G_(i j)), c_(M^0) (G_(i j))) = 0$. The forms $x_(i+1)$ and $x_(i-1)$ vanish on
  $vb(V)_(i 0) + vb(V)_(i 1) + vb(V)_(i 2)$, so $ip(Y(G''_i), c_(M^0) (G''_i)) = 0$. Finally
  $(vb(b)_1 - vb(b)_0) and (vb(b)_2 - vb(b)_0) = vb(b)_0 and vb(b)_1 + vb(b)_1 and vb(b)_2 + vb(b)_2 and vb(b)_0$,
  and $ip(Y(G'_j), y_(j+1) and y_(j-1)) = 2/3$ for $j = 0, 1, 2$. Hence
  $ lk_o (L^0, M^0) = 3 dot 2/3 = 2 . $
  The exchange of the two factors, $vb(a)_i <-> vb(b)_i$, is a linear map of $W$ of determinant
  $+1$ that fixes $L^0$ and $M^0$. It maps the rule for the paths to the rule "the chord from
  $(i, j)$ to $(i plus.minus 1, j+1)$ runs through $(i, j+1)$", and $Y$ to a bounding chain for
  that rule, for which the three triangles $G''_i$ contribute $2/3$ each and the other $2$-faces
  contribute $0$. The result is the same, as @thm-well says.
] <ex-product>

#figure(
  grid(columns: 2, column-gutter: 1.6cm, align: horizon,
    cetz.canvas(length: 1.05cm, {
      import cetz.draw: *
      // the three triangles G'_j: the horizontal circles
      for j in range(4) { line((0, j), (3, j), stroke: 3.2pt + lblue) }
      for i in range(4) { line((i, 0), (i, 3), stroke: 0.5pt + gray) }
      for j in range(4) { line((0, j), (3, j), stroke: 0.5pt + gray) }
      for i in range(3) {
        for j in range(3) {
          line((i, j), (i + 1, j + 1), stroke: 0.8pt)
          line((i + 1, j), (i, j + 1), stroke: (thickness: 0.8pt, dash: "dashed"))
        }
      }
      // one path
      line((0, 1), (1, 1), (1, 2), stroke: 1.5pt, mark: (end: ">", fill: black, scale: 0.6))
      for i in range(4) { for j in range(4) { circle((i, j), radius: 0.055, fill: black) } }
      for i in range(4) {
        content((i, -0.3), text(size: 8pt, str(calc.rem(i, 3))))
        content((-0.3, i), text(size: 8pt, str(calc.rem(i, 3))))
      }
      content((3.35, -0.3), text(size: 8pt, $i$))
      content((-0.3, 3.35), text(size: 8pt, $j$))
    }),
    cetz.canvas(length: 1.05cm, {
      import cetz.draw: *
      let A = ((0, 0.2), (0, 2.8), (1.1, 1.5))
      let B = ((3.0, 0.5), (3.0, 2.5), (4.1, 1.5))
      for a in A { for b in B { line(a, b, stroke: 0.5pt + gray) } }
      line(..A, close: true, stroke: 0.9pt)
      line(..B, close: true, stroke: 0.9pt)
      for a in A { circle(a, radius: 0.055, fill: black) }
      for b in B { circle(b, radius: 0.055, fill: white, stroke: 0.6pt) }
      content((-0.3, 0.1), text(size: 8pt, $A_0$))
      content((-0.3, 2.9), text(size: 8pt, $A_1$))
      content((0.78, 1.5), text(size: 8pt, $A_2$))
      content((2.95, 0.2), text(size: 8pt, $B_0$))
      content((2.95, 2.8), text(size: 8pt, $B_1$))
      content((4.45, 1.5), text(size: 8pt, $B_2$))
    }),
  ),
  caption: [@ex-product. Left: the vertices $(i, j)$ of the product of two triangles, with both
    indices modulo $3$ (the left and right columns and the bottom and top rows are identified).
    The stress $L^0$ is $+1$ on the solid and $-1$ on the dashed diagonals of the nine squares
    and $0$ on the edges (gray). The bold path represents the chord from $(0, 1)$ to $(1, 2)$.
    For the chain $Y$ of the example only the three triangles $G'_j$, bounded by the horizontal
    circles (blue), contribute to the pairing. Right: the stress $M^0$ of the polar polytope,
    whose vertices are the six facets: $+1$ on the black edges, $-1$ on the gray edges.],
) <fig-example>

== The pairing is well defined <sec-well>

#theorem[
  Let $L in Sfull (P)$ and $M in Sfull (P^*)$.
  + $z_L$ is a cycle and $c_M$ is a cocycle. So $Y$ exists, and it is unique up to boundaries of
    $3$-chains.
  + $lk_o (L, M)$ does not depend on $Y$, on the paths $gamma_(i k)$, on the paths $pi_(j j')$,
    on the orders of the pairs, or on the orientations chosen for the edges and the $2$-faces.
  + $lk_o (L, M) = 0$ if $L in Planar(G)$ for a $2$-face $G$ of $P$, or $M in Planar(e^*)$ for
    an edge $e$ of $P$.
  + $lk_(-o) = -lk_o$.
  Hence $lk_o$ induces a bilinear map $S(P) times S(P^*) -> bb(R)$, and
  $lk(L, M) = (o |-> lk_o (L, M))$ is a bilinear map
  $ lk = lk_P : S(P) times S(P^*) -> orl(W) . $
] <thm-well>

#proof[
  (1) The coefficient of $partial z_L$ at the vertex $i$ is
  $sum_(k != i) L_(i k) vb(V)_k and vb(V)_i = -L_(i i) vb(V)_i and vb(V)_i = 0$. For a path
  $pi$ from $F_j$ to $F_(j')$ we have $delta nu(pi) = F_(j')^or - F_j^or$: by @lem-inc (2) the
  step from $F^(s-1)$ to $F^s$ contributes $[F^s : G^s]^2 = 1$ at $F^s$ and
  $[F^(s-1) : G^s] [F^s : G^s] = -1$ at $F^(s-1)$. So the value of $delta c_M$ at the facet
  $F_j$ is $sum_(j' != j) M_(j j') H_(j') and H_j = -M_(j j) H_j and H_j = 0$. The existence and
  the uniqueness of $Y$ follow from @lem-inc (1).

  We shall use the following fact:
  $ "for every" 2"-face" G , quad c_M (G) "vanishes on" Lambda^2 W_G . $ <eq-key>
  Indeed $c_M (G)$ is a combination of forms $H_j and H_(j')$ for pairs whose path crosses $G$,
  and then $F_j$ and $F_(j')$ both contain the edge $e subset G$ around which the path runs
  (@lem-ann).

  (2) _The chain $Y$._ $ip(partial Theta, c_M) = ip(Theta, delta c_M) = 0$ for a $3$-chain
  $Theta in C_3 (X_0; Lambda^2 W)$.

  _Paths in $P$._ The two arcs of the boundary of $G$ from $i$ to $k$ differ by
  $plus.minus partial G$. So $z_L$ changes by
  $plus.minus L_(i k) (vb(V)_i and vb(V)_k) dot partial G$, $Y$ by
  $plus.minus L_(i k) (vb(V)_i and vb(V)_k) dot G$, and $lk_o$ by
  $plus.minus L_(i k) ip(vb(V)_i and vb(V)_k, c_M (G)) = 0$ by @eq-key.

  _Paths in $P^*$._ Let $pi, pi'$ be the two arcs around $e$ from $F_j$ to $F_(j')$. Then $pi$
  followed by the reverse of $pi'$ passes once through all facets around $e$, and by
  @lem-inc (3)
  $ nu(pi) - nu(pi') = plus.minus sum_s [F_s : G_s] G_s^or = epsilon sum_s [G_s : e] G_s^or = epsilon dot delta(e^or)
    quad "with" epsilon = plus.minus 1 . $
  So $c_M$ changes by the coboundary of the $1$-cochain
  $epsilon M_(j j') (H_j and H_(j')) dot e^or$, and $lk_o$ by the value of this cochain on
  $partial Y = z_L$, which is $epsilon M_(j j') ip(z_L (e), H_j and H_(j'))$,
  where $z_L (e)$ is the coefficient of $z_L$ on $e$. This coefficient is a sum of multiples of
  $vb(V)_i and vb(V)_k$ with $i, k$ in a $2$-face through $e$, and
  $H_j and H_(j') in Lambda^2 (ann W_e)$ vanishes on it by @lem-ann. For an adjacent pair the
  direct step is an arc around every edge of $G = F_j inter F_(j')$, so all its paths give the
  same value.

  _Orientations of the edges and the $2$-faces._ Reversing the orientation of a cell $sigma$
  replaces the basis element $sigma$ by $-sigma$ and $sigma^or$ by $-sigma^or$. The chains
  $gamma_(i k)$ and the cochains $[F : G] dot G^or$, hence $z_L$, $c_M$, the equation
  $partial Y = z_L$ and the pairing $ip(Y, c_M)$, do not change.

  (3) _Planar stresses of $P$._ Let $L in Planar(G)$. Then $z_L$ is supported on the boundary
  circle of $G$ and has coefficients in $Lambda^2 W_G$. A $1$-cycle on a circle is a multiple of
  the fundamental cycle, so $z_L = y dot partial G$ with $y in Lambda^2 W_G$. Take
  $Y = y dot G$; then $lk_o (L, M) = ip(y, c_M (G)) = 0$ by @eq-key.

  _Planar stresses of $P^*$._ Let $M in Planar(e^*)$. All its pairs consist of facets through
  $e$, and by (2) we may take all their paths around $e$; so $c_M$ is supported on
  $G_1, ..., G_R$. The cocycle condition at
  $F_s$ is $[F_s : G_s] c_M (G_s) + [F_s : G_(s+1)] c_M (G_(s+1)) = 0$; with
  $partial partial = 0$ at the pair $(F_s, e)$ this gives that
  $beta = [G_s : e] dot c_M (G_s)$ does not depend on $s$. So $c_M = delta(beta dot e^or)$ with
  $beta in Lambda^2 (ann W_e)$, and $lk_o (L, M) = ip(z_L (e), beta) = 0$ by @lem-ann, as before.

  (4) Replacing $o$ by $-o$ changes the sign of $[F : G]$ for all facets $F$ and leaves the
  other incidence numbers unchanged. So $z_L$, the boundary map on $2$-chains and $Y$ are
  unchanged, and $nu(pi)$, hence $c_M$, changes sign.
]

== The triangulated form <sec-triform>

The proofs of @sec-perfect work in a triangulated complex. Let $T$ be a triangulation of the
$2$-faces of $P$. Let $cal(A) subset C_1 (X_T; Lambda^2 W)$ be the space of the chains whose
value on every bar $i k$ lies in $bb(R) dot vb(V)_i and vb(V)_k$. For $L in S_T (P)$ put
$ z_L^T = sum_("bars" i k) L_(i k) (vb(V)_i and vb(V)_k) dot [i -> k] in cal(A) , $
where $[i -> k]$ is the bar oriented from $i$ to $k$. The map $L |-> z_L^T$ is an isomorphism of
$S_T (P)$ onto $cal(A) inter Z_1 (X_T; Lambda^2 W)$: a chain
$sum ell_(i k) vb(V)_i and vb(V)_k [i -> k]$ of $cal(A)$ is a cycle if and only if
$sum_k ell_(i k) vb(V)_k in bb(R) vb(V)_i$ for all $i$, that is, if and only if $ell$ extends by
diagonal entries to a stress.

For an ordered admissible pair $b = (j, j')$ of facets, a path $pi$ around a common edge, and a
choice of a triangle $tau^s subset G^s$ for every step of the path, put
$ c_b = (H_j and H_(j')) dot sum_s [F^s : tau^s] dot (tau^s)^or in C^2 (X_T; Lambda^2 W^*) , quad
  c_M^T = sum_b M_(j j') c_b . $ <eq-cb>
The sum is over the unordered admissible pairs of facets, each taken once with a chosen order.
We say that the path _crosses_ the triangles $tau^s$. Every value $c_b (tau)$, $tau subset G$,
vanishes on $Lambda^2 W_G$ (@lem-ann), and
$delta c_b = (H_j and H_(j')) (F_(j')^or - F_j^or)$ as in the proof of @thm-well.

#lemma[
  For $L in S_T (P)$, $M in Sfull (P^*)$, any choice of paths and of crossing triangles, and any
  $Y in C_2 (X_T; Lambda^2 W)$ with $partial Y = z_L^T$:
  $ ip(Y, c_M^T) = lk_o (L, M) . $
] <lem-triform>

#proof[
  $delta c_M^T = 0$ as in @thm-well, so the left side does not depend on $Y$. Let
  $sd : C_* (X_0) -> C_* (X_T)$ be the subdivision map: a $2$-face $G$ goes to the sum of its
  triangles $tau$ with the signs $[F : tau] [F : G]$, which do not depend on the facet
  $F supset G$, and a boundary arc of a $2$-face goes to itself. For a diagonal $i k$ of $G$,
  $gamma_(i k) - [i -> k]$ is a closed curve in the triangulated disc $G$, hence the boundary of
  an integral $2$-chain of triangles of $G$. So $sd(z_L) - z_L^T = partial w$, where $w$ is
  supported on the triangles and $w(tau) in Lambda^2 W_G$ for $tau subset G$. If
  $partial Y_0 = z_L$ in $X_0$, then $Y = sd(Y_0) - w$ satisfies $partial Y = z_L^T$, and
  $ip(w, c_M^T) = 0$ because the values of $c_M^T$ on the triangles of $G$ vanish on
  $Lambda^2 W_G$. Finally $ip(sd(Y_0), c_M^T) = ip(Y_0, c_M)$, because the sum of the values of
  $c_M^T$ on the triangles of $G$, with the signs of $sd$, is $c_M (G)$.
]

In particular a path around $e$ may cross, in a $2$-face $G_s$, any triangle of $G_s$, and not
only the one that has $e$ as a side.

== Invariance <sec-inv>

#proposition[
  Let $g in "GL"(W)$, $lambda_i > 0$, $mu_j > 0$, and let $C' = g C$ be the cone with
  $vb(V)'_i = lambda_i g vb(V)_i$ and $H'_j = mu_j H_j compose g^(-1)$. Transport the stresses by
  $L'_(i k) = L_(i k) \/ (lambda_i lambda_k)$, $M'_(j j') = M_(j j') \/ (mu_j mu_(j'))$. Then,
  for the same orientation $o$ of $W$,
  $ lk_(C', o) (L', M') = sign(det g) dot lk_(C, o) (L, M) . $
  In particular:
  + $lk$ does not depend on the positive factors of the $vb(V)_i$ and $H_j$, and it is invariant
    under the linear maps of positive determinant.
  + Replacing $vb(V)$ by $-vb(V)$ and $H$ by $-H$ (the cone $-C$; this is $g = -"Id"$, of
    determinant $-1$ because $dim W$ is odd) changes the sign.
  + A linear symmetry $g$ of $C$ acts on $S(P)$ and on $S(P^*)$, and
    $lk(g L, g M) = sign(det g) dot lk(L, M)$.
] <prop-inv>

#proof[
  We have $z_(L') = (Lambda^2 g) z_L$ and $c_(M') = (Lambda^2 (g^(-1))^t) c_M$ if the incidence
  numbers of $C'$ are taken for the orientation $g_* o$, since the whole construction is
  transported by $g$ and the factors $lambda, mu$ cancel in $L_(i k) vb(V)_i and vb(V)_k$ and
  $M_(j j') H_j and H_(j')$. The pairing of $Lambda^2 W$ and $Lambda^2 W^*$ is preserved. Now
  $g_* o = sign(det g) dot o$, and the claim follows from @thm-well (4).
]

So the invariant statement is that $lk$ takes values in $orl(W)$, which for a given cone is the
orientation line of the sphere $partial P$. That the pairing is projectively natural has to be
read with this twist: every projective class of maps has a linear representative of determinant
$+1$, and the sign records whether the lift that maps $C$ to $C'$ (and not to $-C'$) preserves
$o$. The twist cannot be removed. Let $g$ be a linear symmetry of $C$ with $det g < 0$, and
let $S(P) != 0$. By (3), $lk_o (g L, g M) = - lk_o (L, M)$. So the real-valued pairing $lk_o$ is not
invariant under the symmetries of $C$, and no choice of an orientation for every cone makes it
compatible with all isomorphisms of cones. The product of two triangles (@ex-product) is an example,
with the exchange of $vb(a)_0$ and $vb(a)_1$ as $g$. Negative factors $lambda_i$ for single vertices do not map cones to
cones and have no meaning here.

== A cone formula <sec-cone>

In a Schlegel diagram of $P$ the chain $Y$ of @def-lk can be replaced by the cone over the
cycle of $L$ from a point, and $lk$ becomes a sum of intersection numbers of straight triangles
with polygonal paths. We state this with all conventions and prove it (@prop-cone). It is not used in any other proof.

*The chart.* Fix a facet $F_oo$ of $P$, with the form $H_oo$, and a vector $vb(e) in W$ with
$H_oo (vb(e)) < 0$ and $H_j (vb(e)) > 0$ for all other facets $F_j$ (for instance
$vb(e) = vb(x)_oo - epsilon vb(x)_0$ with $vb(x)_oo$ in the relative interior of the cone over
$F_oo$, where $H_j (vb(x)_oo) > 0$ for $F_j != F_oo$, $vb(x)_0$ in the interior of $C$, and
$epsilon > 0$ small). For $vb(x) in C$ the set
of the $t in bb(R)$ with $vb(x) + t vb(e) in C$ is an interval $[t_-, t_+]$, because
$H_j (vb(x) + t vb(e))$ increases with $t$ for $F_j != F_oo$ and decreases for $F_oo$; the
point $vb(x) + t_+ vb(e)$ lies in the cone over $F_oo$, and $vb(x) + t_- vb(e)$ is the only
point of the line that lies in the cone over a facet other than $F_oo$. The projection
$W -> W \/ bb(R) vb(e)$ is injective on $W_F$ for every facet $F$, since $vb(e) in.not W_F$. So
the image of $C$ is the image of the cone over $F_oo$, a pointed cone, and there is an affine
hyperplane $bb(E)$ of $W \/ bb(R) vb(e)$, of dimension $3$, that meets the image of every ray
of $C$ in one point. For a cell $sigma$ of $X_T$ let $|sigma| subset bb(E)$ be the
intersection of $bb(E)$ with the image of the cone over $sigma$: a point $|i|$ for a vertex
$i$, a segment for a bar, a triangle for a triangle of $T$, and a convex $3$-polytope for a
facet. By the statement on the lines, the projection is injective on the union of the cones over
the facets $F_j != F_oo$, and this union contains the cones over all $2$-faces. So the
polytopes $|F_j|$, $F_j != F_oo$, cover the polytope $cal(D) = |F_oo|$ and have disjoint
interiors, the interior of $|F_j|$ contains no point of a triangle $|tau|$, and two different
triangles $|tau|, |tau'|$ meet only in the image of a common side or vertex. This is the Schlegel diagram of $P$ at $F_oo$; the facet $F_oo$
itself is represented by the complement of $cal(D)$ in $bb(E)$.

*The orientation of the chart.* A basis $(vb(y)_1, vb(y)_2, vb(y)_3)$ of the space of
translations of $bb(E)$ is positive, $o_(bb(E)) (vb(y)_1, vb(y)_2, vb(y)_3) = +1$, if
$o(vb(y)'_1, vb(y)'_2, vb(y)'_3, vb(x)', -vb(e)) = +1$, where $vb(y)'_1, vb(y)'_2, vb(y)'_3 in W$
are lifts of the three vectors and $vb(x)' in W$ is a lift of a point of $bb(E)$; this does not
depend on the lifts or on the point. If the lifts are taken in $W_(F_oo)$, the condition says
that $(vb(y)'_1, vb(y)'_2, vb(y)'_3, vb(x)')$ is a positive basis for the orientation
$o_(F_oo)$ of @sec-complexes, because $-vb(e)$ and the $vb(V)_i$ with $i in.not F_oo$ lie on
the same side of $W_(F_oo)$. An ordered triple $(vb(x)_1, vb(x)_2, vb(x)_3)$ of affinely
independent points of $bb(E)$ is an _oriented triangle_; a point $vb(x)$ lies on its
_positive side_ if
$o_(bb(E)) (vb(x)_2 - vb(x)_1, vb(x)_3 - vb(x)_1, vb(x) - vb(x)_1) = +1$, and on its negative
side if this sign is $-1$. Let $tau$ be a triangle of $T$, oriented by
$(vb(V)_a, vb(V)_b, vb(V)_c)$, and $F$ a facet that contains it. Then
$ & "for" F != F_oo "the interior of" |F| "lies on the positive side of" (|a|, |b|, |c|) \
  & "if and only if" [F : tau] = +1 , $ <eq-cone-side>
and for $F = F_oo$ the same holds for the points outside $cal(D)$ near a point of the
relative interior of $|tau|$ in place of the interior of $|F|$. Indeed, let $p$ be a vertex of $F$ outside the $2$-face of $tau$, and take the vectors
$vb(V)$ as lifts, after a positive rescaling. Then
$ o_(bb(E)) (|b| - |a|, |c| - |a|, |p| - |a|)
  = o(vb(V)_b, vb(V)_c, vb(V)_p, vb(V)_a, -vb(e))
  = o(vb(V)_a, vb(V)_b, vb(V)_c, vb(V)_p, vb(e)) , $
and for $F != F_oo$ this is $[F : tau]$ by @eq-incidence, because $H_F (vb(e)) > 0$; the
convex polytope $|F|$ has $|tau|$ in its boundary and lies on the side of $|p|$. If
$F = F_oo$ and $F'$ is the other facet through $tau$, then $|tau|$ lies in a $2$-face of the
polytope $cal(D)$, the polytope $|F'| subset cal(D)$ lies on the side with the sign
$[F' : tau]$, and the points outside $cal(D)$ near a point of the relative interior of $|tau|$ lie on the
other side, which has
the sign $-[F' : tau] = [F_oo : tau]$ (@lem-inc (2)).

*Intersection numbers.* An oriented triangle $(vb(x)_1, vb(x)_2, vb(x)_3)$ in $bb(E)$ and an
oriented polygonal path $pi$ are _in general position_ if $pi$ meets the triangle in finitely
many points, none of them an end point of $pi$ or a point of the three sides of the triangle,
and if $pi$ passes at each of these points from one side of the plane of the triangle to the
other. Then $I((vb(x)_1, vb(x)_2, vb(x)_3), pi) in bb(Z)$ is the number of these points at
which $pi$ passes from the negative to the positive side, minus the number of the others. It
changes sign with the orientation of the triangle and with that of $pi$. Let
$vb(q), vb(x)_1, vb(x)_2, vb(x)_3$ be affinely independent and $pi$ a path from $vb(m)$ to
$vb(m)'$ in general position to the four faces of the tetrahedron
$vb(q) * (vb(x)_1, vb(x)_2, vb(x)_3)$ with these vertices. Then
$ & I((vb(x)_1, vb(x)_2, vb(x)_3), pi) - I((vb(q), vb(x)_1, vb(x)_2), pi) - I((vb(q), vb(x)_2, vb(x)_3), pi) - I((vb(q), vb(x)_3, vb(x)_1), pi) \
  & quad = o_(bb(E)) (vb(x)_1 - vb(q), vb(x)_2 - vb(q), vb(x)_3 - vb(q)) dot (bb(1)(vb(m)) - bb(1)(vb(m)')) , $ <eq-cone-tetra>
where $bb(1)$ is the function that is $1$ on the tetrahedron and $0$ outside. Indeed, if the
sign on the right is $+1$, then each of the triangles $(vb(x)_1, vb(x)_2, vb(x)_3)$,
$(vb(q), vb(x)_2, vb(x)_1)$, $(vb(q), vb(x)_3, vb(x)_2)$, $(vb(q), vb(x)_1, vb(x)_3)$ has the
fourth vertex on its negative side, so the left side is the number of the points at which
$pi$ leaves the tetrahedron minus the number of the points at which it enters; and both sides
change sign with $o_(bb(E))$.

*The data.* Let $T$ be a triangulation of the $2$-faces, $L in S_T (P)$ and
$M in Sfull (P^*)$. Choose a point $vb(q)$ in the interior of $cal(D)$, a point $vb(m)_j$ in
the interior of $|F_j|$ for every facet $F_j != F_oo$, and a point $vb(m)_oo in bb(E)$ outside
$cal(D)$. For every admissible pair ${j, j'}$ of facets choose an order, a path
$F_j = F^0, ..., F^r = F_(j')$ around a common edge, crossing triangles
$tau^s subset F^(s-1) inter F^s$ (any triangles of these $2$-faces), and a point $vb(g)^s$ in
the relative interior of $|tau^s|$. Let $|pi_(j j')|$ be the polygonal path from $vb(m)_j$ to
$vb(m)_(j')$ that runs, for every step from $F^(s-1)$ to $F^s$, from the chosen point of $F^(s-1)$
straight to $vb(g)^s$ and straight on to the chosen point of $F^s$; except that the segments
that begin or end at $vb(m)_oo$ are replaced by arbitrary polygonal paths between the same
points that meet $cal(D)$ only in the point $vb(g)^s$ at which they begin or end. By convexity, a segment from $vb(m)_j$ to a point $vb(g)$ of the boundary of
$|F_j|$ lies, except for $vb(g)$, in the interior of $|F_j|$. So $|pi_(j j')|$ meets the
triangles of the diagram exactly in the points $vb(g)^s$, each of which lies in the triangle
$|tau^s|$ only, and at $vb(g)^s$ it passes from
$|F^(s-1)|$ to $|F^s|$ (from or to the complement of $cal(D)$ if one of the two is $F_oo$).
We assume that the choices are in general position:
- $vb(q)$ lies in no plane of a $2$-face $|G|$;
- no point $vb(g)^s$ and no point $vb(m)_j$ with $F_j != F_oo$ lies in a plane through $vb(q)$ and a bar
  $|i k|$;
- no path $|pi_(j j')|$ meets a segment from $vb(q)$ to a vertex $|i|$.
The conditions hold for generic choices made in this order: $vb(q)$ outside finitely many
planes; then every $vb(g)^s$ outside the finitely many planes through $vb(q)$ and a bar, which
do not contain $|tau^s|$; then every $vb(m)_j$ with $F_j != F_oo$ outside these planes and outside the planes
through $vb(q)$, a vertex $|i|$ and a point $vb(g)^s$ (these are planes, because $vb(g)^s$ is
not on the line through $vb(q)$ and $|i|$). The paths outside $cal(D)$ are not restricted.
They imply that every path is in general
position to every triangle $|tau|$ and to every triangle $(vb(q), |i|, |k|)$ of a bar. Put
$ I(vb(q); i k; j j') = I((vb(q), |i|, |k|), |pi_(j j')|) . $
All these triangles lie in $cal(D)$, so the parts of the paths outside $cal(D)$ do not
contribute, and no cone passes through the part of the chart that represents $F_oo$.

#pagebreak(weak: true)
#proposition(name: "cone formula")[
  With these data and with the orientation $o_(bb(E))$ of the chart,
  $ lk_o (L, M) = sum_("bars" i k) sum_({j, j'}) L_(i k) M_(j j')
    ( H_j (vb(V)_i) H_(j') (vb(V)_k) - H_(j') (vb(V)_i) H_j (vb(V)_k) ) dot I(vb(q); i k; j j') , $ <eq-cone>
  the sums over the bars of $T$ and over the admissible pairs of facets, each taken once with
  an order. The sign is $+$. In particular the right side does not depend on $F_oo$, $vb(e)$,
  $bb(E)$, $vb(q)$, the points and the paths. Both sides change sign with $o$.
] <prop-cone>

#proof[
  Let $Y in C_2 (X_T; Lambda^2 W)$ with $partial Y = z_L^T$, and let $pi$ be one of the
  paths $|pi_(j j')|$. For a triangle $tau$ of $T$ oriented by $(vb(V)_a, vb(V)_b, vb(V)_c)$ we
  have $partial tau = [a -> b] + [b -> c] + [c -> a]$ by @eq-incidence, and @eq-cone-tetra for
  the tetrahedron $vb(q) * |tau|$ with the vertices $vb(q), |a|, |b|, |c|$ reads
  $ I(|tau|, pi) - sum_("bars" i k) [tau : i -> k] dot I((vb(q), |i|, |k|), pi)
    = o_(bb(E)) (vb(q) * |tau|) dot (bb(1)_tau (vb(m)) - bb(1)_tau (vb(m)')) , $
  where $|tau|$ stands for the oriented triangle $(|a|, |b|, |c|)$, $vb(m), vb(m)'$ are the end
  points of $pi$, $bb(1)_tau$ is the function $bb(1)$ of this tetrahedron, and
  $o_(bb(E)) (vb(q) * |tau|)$ is the sign in @eq-cone-tetra; the sum has the three terms of the
  sides of $tau$, and reversing a bar $i k$ changes the sign of both of its factors. Multiply by
  $Y(tau)$ and sum over $tau$. Since
  $sum_tau [tau : i -> k] Y(tau) = z_L^T (i k) = L_(i k) vb(V)_i and vb(V)_k$, this gives
  $ sum_tau Y(tau) dot I(|tau|, pi) - sum_("bars" i k) L_(i k) (vb(V)_i and vb(V)_k) dot I((vb(q), |i|, |k|), pi)
    = theta.alt(vb(m)) - theta.alt(vb(m)') $
  with $theta.alt = sum_tau o_(bb(E)) (vb(q) * |tau|) dot bb(1)_tau dot Y(tau)$, a function with
  values in $Lambda^2 W$ on the complement of the boundaries of the tetrahedra.
  For $pi = |pi_(j j')|$ the path meets the triangles $|tau|$ only in the points $vb(g)^s$, and
  by @eq-cone-side and @lem-inc (2) it passes there from the negative to the positive side of
  $|tau^s|$ if and only if $[F^s : tau^s] = +1$. So the first sum is
  $sum_s [F^s : tau^s] Y(tau^s)$, and its pairing with $H_j and H_(j')$ is $ip(Y, c_(j j'))$,
  where $c_(j j')$ is the cochain of @eq-cb for the pair $(j, j')$ and this path. Hence
  $ ip(Y, c_(j j')) - sum_("bars" i k) L_(i k) ip(vb(V)_i and vb(V)_k, H_j and H_(j')) dot I(vb(q); i k; j j')
    = ip(theta.alt(vb(m)_j) - theta.alt(vb(m)_(j')), H_j and H_(j')) . $
  Multiply by $M_(j j')$ and sum over the pairs. On the right the terms that contain
  $theta.alt(vb(m)_j)$ add up to
  $ip(theta.alt(vb(m)_j), H_j and sum_(j' != j) M_(j j') H_(j')) = - M_(j j) ip(theta.alt(vb(m)_j), H_j and H_j) = 0$
  for every $j$, as in the proof of @thm-well (1). On the left we get
  $ip(Y, c_M^T) = lk_o (L, M)$ by @lem-triform, minus the right side of @eq-cone.
]

The chain $sum_(i k) L_(i k) (vb(V)_i and vb(V)_k) dot (vb(q), |i|, |k|)$ is the cone over
$z_L^T$; its other sides cancel, because $z_L^T$ is a cycle. It is not a chain of $X_T$, and
the proof compares it with a cellular chain $Y$ through the tetrahedra $vb(q) * |tau|$. The program `cone_formula.py` (@sec-computations) evaluates the right side of @eq-cone.

== Remarks <sec-remarks>

#remark(name: [$lk$ as a map into a cokernel])[
  Let $cal(N) subset C^1 (X_T; Lambda^2 W^*)$ be the space of the $1$-cochains $u$ with
  $ip(vb(V)_i and vb(V)_k, u(i k)) = 0$ for every bar $i k$. Then
  $C^1 \/ cal(N) = bb(R)^"bars"$, and since the annihilator of $Z_1$ is $B^1$ and $B^1 = Z^1$
  (@lem-inc (1)),
  $ S_T (P)^* = (cal(A) inter Z_1)^* = C^1 \/ (Z^1 + cal(N)) tilde.equiv B^2 \/ delta cal(N) . $
  A cocycle $u in Z^1$ is the coboundary of a $0$-cochain $(u_i)_i$ with $u_i in Lambda^2 W^*$,
  unique up to a constant, and the map $Z^1 -> C^1 \/ cal(N) = bb(R)^"bars"$ sends $u$ to the vector with the entry $-(phi_k (vb(V)_i) + phi_i (vb(V)_k))$ at the bar $i k$, where
  $phi_i = iota_(vb(V)_i) u_i in ann vb(V)_i$; this is, up to the sign and the substitution
  $u |-> (phi_i)_i$, the transpose of
  $L |-> (sum_k L_(i k) vb(V)_k mod vb(V)_i)_i$, the rigidity map of $P$ in projective form. All
  choices in $c_M^T$ change it by elements of $delta cal(N)$ (proof of @lem-norm below). So, for a fixed
  $o$, $lk_o$ is the linear map
  $ Phi : S(P^*) -> S(P)^* , quad M |-> [c_M^T] in B^2 \/ delta cal(N) , $
  and @thm-perfect says that $B^2$ is the sum of the classes $c_M^T$ and $delta cal(N)$, with
  $M |-> c_M^T$ injective modulo $delta cal(N)$. By @thm-sym the injectivity of $Phi$ is the statement that the left kernel is $0$ for the polar polytope,
  so this form gives no shorter proof.
] <rem-coker>

#remark(name: "what is natural")[
  Two observations explain why the natural object is a pairing, and why it is not given by the obvious
  polynomial expression in the slack matrix.
  + _There is no natural isomorphism $S(P) -> S(P^*)$._ In the invariant form $S(P)$ is a
    subquotient of $plus.o.big bb(R) vb(V)_i times.o bb(R) vb(V)_k$ and $S(P^*)$ of
    $plus.o.big bb(R) H_j times.o bb(R) H_(j')$. The homothety $c dot "Id"$, $c > 0$, is an
    automorphism of $(W, C)$; it acts by $c^2$ on $S(P)$ and by $c^(-2)$ on $S(P^*)$. A linear
    map $Psi : S(P) -> S(P^*)$ that is natural for the automorphisms of $(W, C)$ satisfies
    $c^(-2) Psi = Psi c^2$, so $Psi = 0$. Maps that depend on an additional structure (a
    Euclidean structure, a centre of polarity) are not excluded. The natural object is a pairing.
  + _The obvious polynomial expression vanishes._ Let $S_(i j) = H_j (vb(V)_i)$ be the slack matrix, and
    let $L, M$ be the full matrices, with the diagonal entries. Write $vb(V)$ for the matrix with
    the rows $vb(V)_i$ and $H$ for the matrix with the rows $H_j$ in a basis of $W$ and the dual
    basis. Then $tr(L S M S^t) = tr((vb(V)^t L vb(V)) (H^t M H)) = 0$, because the rows of $L$
    are linear dependencies of the $vb(V)_i$. The pairing $lk$ is built instead from the
    antisymmetric contraction $H_j (vb(V)_i) H_(j') (vb(V)_k) - H_(j') (vb(V)_i) H_j (vb(V)_k)$,
    with integer weights of topological origin.
] <rem-natural>
