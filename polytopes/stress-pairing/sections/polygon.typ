#import "../preamble.typ": *

= The analogue for polygons <sec-polygon>

For a polygon the objects of degree $1$ take the place of the stresses: the linear dependencies
between the vertices and between the edges, in the cone form. They are $0$-cycles on the
boundary circle, with coefficients in the ambient space and in its dual, and their linking
number is the following pairing (@fig-polygon).

#proposition[
  Let $vb(V)_1, ..., vb(V)_t in bb(R)^3$ span the extreme rays of a pointed cone over a convex
  $t$-gon, in cyclic order, and let $H_i$ be the form of the edge $vb(V)_i vb(V)_(i+1)$
  (indices modulo $t$). Let $Dep(vb(V)) = { a in bb(R)^t : sum_i a_i vb(V)_i = vb(0) }$ and
  $Dep(H) = { b in bb(R)^t : sum_i b_i H_i = 0 }$, both of dimension $t - 3$. Put
  $vb(X)_i = sum_(k <= i) a_k vb(V)_k$ and
  $ ip(a, b) = sum_i b_i H_i (vb(X)_i) = sum_(k <= i) a_k H_i (vb(V)_k) b_i . $ <eq-polygon>
  This does not depend on the vertex at which the cyclic order is cut, changes sign with the
  cyclic order, and is a perfect pairing $Dep(vb(V)) times Dep(H) -> bb(R)$.
] <prop-polygon>

#proof[
  Moving the cut changes all $vb(X)_i$ by one vector $vb(c)$, and $sum_i b_i H_i (vb(c)) = 0$.
  If the cyclic order is reversed, $tilde(vb(V))_i = vb(V)_(-i)$, then
  $tilde(H)_i = H_(-i-1)$ and, because $sum_k a_k vb(V)_k = vb(0)$, the partial sums are
  $tilde(vb(X))_i = - vb(X)_(-i-1)$ up to one constant vector; so the sum changes sign.
  Let $ip(a, dot) = 0$ on $Dep(H)$. The orthogonal complement of $Dep(H)$ in $bb(R)^t$ is the
  image of $bb(R)^3 -> bb(R)^t$, $vb(c) |-> (H_i (vb(c)))_i$; so $H_i (vb(X)_i) = H_i (vb(c))$
  for one $vb(c)$ and all $i$. Put
  $vb(X)'_i = vb(X)_i - vb(c) in ker H_i = spn(vb(V)_i, vb(V)_(i+1))$. Since
  $vb(X)'_i = vb(X)'_(i-1) + a_i vb(V)_i$ and
  $vb(X)'_(i-1) in spn(vb(V)_(i-1), vb(V)_i)$, we get
  $vb(X)'_i in spn(vb(V)_(i-1), vb(V)_i) inter spn(vb(V)_i, vb(V)_(i+1)) = bb(R) vb(V)_i$,
  because three consecutive vertices are independent; the recursion is cyclic because
  $vb(X)_t = vb(X)_0 = vb(0)$. Write $vb(X)'_i = x_i vb(V)_i$; then
  $x_i vb(V)_i - x_(i-1) vb(V)_(i-1) = a_i vb(V)_i$ gives $x_(i-1) = 0$ for all $i$, hence
  $a = 0$. The two spaces have the same dimension.
]

#figure(
  grid(columns: 2, column-gutter: 1.8cm, align: horizon,
    cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let t = 5
      let P = range(t).map(i => (1.45 * calc.cos(90deg + 20deg - i * 72deg), 1.45 * calc.sin(90deg + 20deg - i * 72deg)))
      line(..P, close: true, stroke: 0.8pt)
      for i in range(t) {
        let p = P.at(i)
        let q = P.at(calc.rem(i + 1, t))
        circle(p, radius: 0.055, fill: black)
        content((p.at(0) * 1.2, p.at(1) * 1.2), text(size: 8pt, $vb(V)_#(i + 1)$))
        let m = ((p.at(0) + q.at(0)) / 2, (p.at(1) + q.at(1)) / 2)
        circle(m, radius: 0.05, fill: white, stroke: 0.6pt)
        content((m.at(0) * 1.27, m.at(1) * 1.27), text(size: 8pt, $H_#(i + 1)$))
      }
    }),
    cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let t = 5
      let r = 1.3
      let ang(i) = 90deg + 20deg - i * 72deg
      circle((0, 0), radius: r, stroke: 0.5pt + gray)
      // the arc from a_3 to a_4, on which the bounding 1-chain has the value X_3
      arc((r * calc.cos(ang(2)), r * calc.sin(ang(2))), start: ang(2), stop: ang(3),
        radius: r, stroke: 2.6pt + dblue)
      for i in range(t) {
        let a = ang(i)
        circle((r * calc.cos(a), r * calc.sin(a)), radius: 0.055, fill: black)
        content((1.28 * r * calc.cos(a), 1.28 * r * calc.sin(a)), text(size: 8pt, $a_#(i + 1)$))
        let b = a - 36deg
        circle((r * calc.cos(b), r * calc.sin(b)), radius: 0.05, fill: white, stroke: 0.6pt)
        content((1.28 * r * calc.cos(b), 1.28 * r * calc.sin(b)), text(size: 8pt, $b_#(i + 1)$))
      }
      let c = ang(0) + 18deg
      line((0.86 * r * calc.cos(c), 0.86 * r * calc.sin(c)), (1.14 * r * calc.cos(c), 1.14 * r * calc.sin(c)), stroke: 0.8pt)
      content((0.62 * r * calc.cos(ang(2) - 36deg), 0.62 * r * calc.sin(ang(2) - 36deg)), text(size: 8pt, $vb(X)_3$))
    }),
  ),
  caption: [The pairing for a pentagon. Left: the vertices $vb(V)_i$ and the forms $H_i$ of the
    edges. Right: a dependency $a$ of the $vb(V)_i$ and a dependency $b$ of the $H_i$ are
    $0$-cycles on the boundary circle, on the vertices (black) and on the edges (white). The
    partial sums $vb(X)_i$ are the values of a $1$-chain that bounds $a$, starting at the cut
    (the stroke between $b_5$ and $a_1$); the arc on which the value is $vb(X)_3$ is drawn in
    blue. The pairing evaluates $b$ on this chain.],
) <fig-polygon>

The proof has three steps: the bounding chain $vb(X)$ is normalized by subtracting a constant;
the chain becomes aligned with the faces ($vb(X)'_i in ker H_i$); and an aligned chain with
aligned boundary is $0$. @lem-bound, @prop-abs and @prop-aligned are the same three steps in
dimension $4$. Here $Dep(vb(V))$ and $Dep(H)$ are the spaces of degree $1$, of dimension
$g_1 = t - 3$.

The pairing @eq-polygon has a second description, in terms of conewise linear functions. For
$theta in bb(R)^t$ and an index $i$ let $h^theta_i$ be the linear form on $bb(R)^3$ with
$h^theta_i (vb(V)_j) = theta_j$ for $j = i - 1, i, i + 1$; so $(h^theta_i)_i$ describes the
conewise linear function on the boundary of the cone with the values $theta_j$ at the
$vb(V)_j$.

#proposition[
  For $theta in bb(R)^t$ the form $h^theta_(i+1) - h^theta_i$ is a multiple $b_i (theta) H_i$ of
  $H_i$, the vector $b(theta) = (b_i (theta))_i$ lies in $Dep(H)$, and
  $ ip(a, b(theta)) = - sum_i a_i theta_i quad "for all" a in Dep(vb(V)) . $ <eq-braden-polygon>
  The map $theta |-> b(theta)$ induces an isomorphism $bb(R)^t \/ (bb(R)^3)^* -> Dep(H)$, where a
  linear form $h$ is identified with the vector $(h(vb(V)_i))_i$.
] <prop-braden-polygon>

#proof[
  The forms $h^theta_(i+1)$ and $h^theta_i$ agree on $vb(V)_i$ and $vb(V)_(i+1)$, which
  span $ker H_i$. The sum $sum_i b_i (theta) H_i = sum_i (h^theta_(i+1) - h^theta_i)$ is $0$.
  With $vb(X)_0 = vb(X)_t = vb(0)$ and $h^theta_(t+1) = h^theta_1$, summation by parts gives
  $ ip(a, b(theta)) = sum_(i=1)^t (h^theta_(i+1) - h^theta_i)(vb(X)_i)
    = sum_(i=1)^t h^theta_i (vb(X)_(i-1) - vb(X)_i) = - sum_i a_i h^theta_i (vb(V)_i)
    = - sum_i a_i theta_i . $
  Finally $b(theta) = 0$ if and only if all $h^theta_i$ are equal, that is, if and only if
  $theta$ comes from a linear form; so the induced map is injective, and both spaces have dimension
  $t - 3$.
]

The space $bb(R)^t \/ (bb(R)^3)^*$ is the dual of $Dep(vb(V))$, and @eq-braden-polygon says
that the map $Dep(H) -> Dep(vb(V))^*$, $b |-> ip(dot, b)$, of the pairing is the negative of the
inverse of $[theta] |-> b(theta)$. This gives a second proof that the pairing is perfect.
@prop-braden-polygon is a statement of linear algebra about the polygon. It suggests a comparison with
the exact sequence (22) of [Bra06] in degree $1$, but we do not carry it out here.
