#import "notation.typ": *

= The toric $g_2$ and Kalai's framework <p1-sec-g2>

For a polytope $Q$ of any dimension let $g_1(Q) = f_0(Q) - dim Q - 1$. So $g_1(Q) >= 0$, with
equality iff $Q$ is a simplex. For a $d$-polytope, $d >= 3$, let

$ g_2(cal(P)) = f_1 + f_(0 2) - 3 f_2 - d f_0 + binom(d+1, 2), $ <p1-eq-elem-g2>

and put $g_2(Q) = 0$ if $dim Q <= 2$.

#definition(name: "[Kal87, p. 145]")[
  A $d$-polytope, $d >= 3$, is _elementary_ if $g_2 = 0$.
] <p1-def-elem>

The numbers $1, g_1, g_2$ are the first
coefficients of the toric $g$-polynomial $g(cal(P), t)$ of Stanley [Sta87], which is defined
recursively from the face lattice and has degree at most $d \/ 2$; for the formula
@p1-eq-elem-g2 see [Bra06, (6)], [Kal94, §4.3]. We use only $g_1$ and $g_2$. For a $3$-polytope $f_(0 2) = 2 f_1$, and Euler's relation gives
$g_2 = 3(f_1 - f_2 - f_0 + 2) = 0$. For a simplicial polytope $f_(0 2) = 3 f_2$, so
$g_2 = f_1 - d f_0 + binom(d+1, 2)$; this is non-negative by Barnette's lower bound theorem
[Bar73]. Kalai proved $g_2(cal(P)) >= 0$ for all polytopes [Kal87, Thm 1.4]; see @p1-thm-rigid
below.

*Dimension $4$.* In a $4$-polytope the vertex figure of a vertex $v$ is a $3$-polytope, whose
vertices, edges and faces correspond to the edges, $2$-faces and facets through $v$. Summing
Euler's relation over all $v$ gives $2 f_1 - f_(0 2) + f_(0 3) = 2 f_0$. Together with
$f_0 - f_1 + f_2 - f_3 = 0$ this turns @p1-eq-elem-g2 into

$ g_2(cal(P)) = f_(0 3) - 3 (f_0 + f_3) + 10. $ <p1-eq-elem-g2four>

In particular $g_2(cal(P)) = g_2(cal(P)^*)$ for $d = 4$. Comparing with the natural guess
$NG(cal(P)) = 4 (f_0 + f_3) - f_(0 3)$ of @p1-eq-ng we get

$ NG(cal(P)) + g_2(cal(P)) = f_0 + f_3 + 10. $ <p1-eq-elem-ngg2>

Both summands are counts of the type "unknowns minus equations": $NG$ for the incidence
equations, and $g_2$, by @p1-thm-rigid below, for a bar framework on the vertices of $P$, which
has $g_2$ more bars than the $4 f_0 - 10$ that a rigid framework needs. Since $g_2 >= 0$, the
natural guess of a $4$-polytope is at most $f_0 + f_3 + 10$, with equality exactly for the
elementary polytopes.

#example[
  The $d$-simplex is elementary. Let $d >= 4$. Stacking a facet of a $d$-polytope that is a simplex adds one vertex, $d$ edges and some triangular $2$-faces, and no $2$-face disappears; a triangle contributes $3 - 3 = 0$ to $f_(0 2) - 3 f_2$. So $g_2$ does not change, and all stacked polytopes are elementary. A pyramid over a
  $3$-polytope with $f$-vector $(n, e, m)$ has $n + 1$ vertices, $m + 1$ facets and
  $f_(0 3) = n + 2e + m$, so $g_2 = 2(e - n - m + 2) = 0$: all pyramids over $3$-polytopes are elementary. The
  _hypersimplex_ $Delta(r, 2) = conv{vb(e)_a + vb(e)_b : 1 <= a < b <= r} subset bb(R)^r$ is an
  $(r-1)$-polytope. Two of its vertices are adjacent iff the two pairs share an element, and all
  its $2$-faces are triangles; $f_0 = binom(r, 2)$
  and $f_1 = (r-2) binom(r, 2)$, so for $d = r - 1$ we get
  $g_2 = f_1 - d f_0 + binom(d+1, 2) = 0$: the hypersimplices $Delta(r, 2)$, $r >= 5$, are
  elementary polytopes that are neither simple nor simplicial. The $4$-cube
  ($f_0 + f_3 = 24$, $f_(0 3) = 64$) and the bipyramid over the triangular prism
  ($f_0 + f_3 = 18$, $f_(0 3) = 4 dot 4 + 6 dot 5 = 46$) have $g_2 = 2$.
] <p1-ex-elem>

== Kalai's framework <p1-sec-elem-framework>

*Setting.* Throughout this section $P subset bb(R)^d$ is a $d$-polytope, $d >= 3$, with
vertices $vb(w)_i$ and facets $F_j$, $vb(V)_i = (vb(w)_i, 1) in bb(R)^(d+1)$, and $H_j$ is a linear form
on $bb(R)^(d+1)$ with $H_j (vb(V)_i) = 0$ for $i in F_j$ and $H_j (vb(V)_i) > 0$ for $i in.not F_j$, as
in @p1-sec-rs. The form $H_j$ is determined by $P$ up to a positive factor, and its kernel
$U_j$ is spanned by the $vb(V)_i$ with $i in F_j$. By @p1-lem-inv-pre the space $Omega(P)$ of the
solutions $omega$ of @p1-eq-hom-pre does not depend on the factors, up to isomorphism, and
$c(P) = dim Omega(P)$. We call the two parts of @p1-eq-hom-pre the _vertex conditions_ and the
_facet conditions_; the facet condition says that the column
$omega_(dot j) = (omega_(i j))_(i in F_j)$ is a linear dependency of the vectors $vb(V)_i$,
$i in F_j$.

Fix a triangulation of every $2$-face of $P$ without new vertices. The _bars_ of $P$ are the
edges of $P$ and the diagonals of these triangulations. A $2$-face with $t$ vertices has
$t - 3$ diagonals, so there are $f_1 + f_(0 2) - 3 f_2$ bars.

#definition(name: "Kalai [Kal87, §4]")[
  _Kalai's framework_ of $P$ is the graph on the vertices of $P$ whose edges are the bars. A
  _self-stress_ of it is a symmetric $f_0 times f_0$ matrix $L = (L_(i k))$ with $L_(i k) = 0$
  unless $i = k$ or $i k$ is a bar, and
  $ sum_k L_(i k) vb(V)_k = 0 quad "for every vertex" i. $ <p1-eq-elem-selfstress>
  We write $S(P)$ for the space of self-stresses.
]

The last coordinate of @p1-eq-elem-selfstress says $L_(i i) = - sum_(k != i) L_(i k)$, and the other
coordinates then say $sum_(k != i) L_(i k) (vb(w)_k - vb(w)_i) = 0$: if the bar $i k$ carries the
tension $L_(i k)$, the forces at every vertex are in equilibrium. So $S(P)$ is the space of
self-stresses of a bar framework in the usual sense, and a self-stress is determined by
its coefficients on the bars.

We recall the notions of rigidity theory that we use. Consider a framework on $N$ points
$vb(w)_1, ..., vb(w)_N$ that affinely span $bb(R)^d$. An _infinitesimal motion_ of it is a family
of velocities $vb(u)_i in bb(R)^d$ with $(vb(u)_i - vb(u)_k) dot (vb(w)_i - vb(w)_k) = 0$ for every bar
$i k$: to first order no bar changes its length. These are linear equations in
$(vb(u)_1, ..., vb(u)_N) in bb(R)^(d N)$, one for every bar, and their matrix is the _rigidity
matrix_. The velocity fields $vb(u)_i = M vb(w)_i + vb(t)$ of the rigid motions, with $M$
skew-symmetric and $vb(t) in bb(R)^d$, are infinitesimal motions and form a space of dimension
$binom(d+1, 2)$. The framework is _infinitesimally rigid_ if there are no others, that is, if
the rigidity matrix has rank $d N - binom(d+1, 2)$. The row of the bar $i k$ has the entries
$vb(w)_i - vb(w)_k$ at $i$ and $vb(w)_k - vb(w)_i$ at $k$, so the self-stresses are the linear
dependencies of the rows. Hence the self-stresses of an infinitesimally rigid framework form
a space of dimension $("number of bars") - d N + binom(d+1, 2)$. For example, Kalai's
framework of a $3$-dimensional cube has $12 + 6 = 18 = 3 dot 8 - 6$ bars, and that of a
triangular prism $9 + 3 = 12 = 3 dot 6 - 6$ (@p1-fig-elem-kalai); by the next theorem they are
infinitesimally rigid, so they have no self-stress. Kalai's framework of the bipyramid over
the triangular prism consists of the $21$ edges and the diagonals of the three quadrilateral
$2$-faces; these are $24 = 4 dot 8 - 10 + 2$ bars, so, again by the next theorem, its
self-stresses form a space of dimension $2 = g_2$ (@p1-ex-elem).

#figure(
  grid(columns: 2, column-gutter: 2.2cm, align: bottom,
    cetz.canvas(length: 1.5cm, {
      import cetz.draw: *
      let P(x, y, z) = (x + 0.42 * y, z + 0.3 * y)
      let c = ((0,0,0),(1,0,0),(1,1,0),(0,1,0),(0,0,1),(1,0,1),(1,1,1),(0,1,1))
      let e = ((0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4),(1,5),(2,6),(3,7))
      let dg = ((0,5),(1,6),(2,7),(3,4),(4,6),(0,2))
      let back = ((2,3),(3,0),(3,7),(2,7),(3,4),(0,2))
      for (a, b) in dg {
        line(P(..c.at(a)), P(..c.at(b)), stroke: (paint: acc, thickness: 0.8pt, dash: if (a, b) in back { "dashed" } else { none }))
      }
      for (a, b) in e {
        line(P(..c.at(a)), P(..c.at(b)), stroke: (thickness: 0.8pt, dash: if (a, b) in back { "dashed" } else { none }))
      }
      for v in c { vtx(P(..v)) }
      content((0.7, -0.35), text(size: 8pt)[(a)])
    }),
    cetz.canvas(length: 1.5cm, {
      import cetz.draw: *
      let P(x, y, z) = (x + 0.42 * y, z + 0.3 * y)
      let c = ((0,0,0),(1.4,0,0),(0.4,1,0),(0,0,1),(1.4,0,1),(0.4,1,1))
      let e = ((0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5))
      let dg = ((0,4),(1,5),(2,3))
      let back = ((1,2),(2,0),(2,5),(1,5),(2,3))
      for (a, b) in dg {
        line(P(..c.at(a)), P(..c.at(b)), stroke: (paint: acc, thickness: 0.8pt, dash: if (a, b) in back { "dashed" } else { none }))
      }
      for (a, b) in e {
        line(P(..c.at(a)), P(..c.at(b)), stroke: (thickness: 0.8pt, dash: if (a, b) in back { "dashed" } else { none }))
      }
      for v in c { vtx(P(..v)) }
      content((0.8, -0.35), text(size: 8pt)[(b)])
    }),
  ),
  caption: [Kalai's framework of a cube (a) and of a triangular prism (b): the edges (black)
    and one diagonal of every quadrilateral face (red); dashed bars are behind. A $3$-polytope
    with $n$ vertices has $3n - 6$ bars for every choice of the diagonals, and no self-stress.
    In a $4$-polytope the number of bars is $4n - 10 + g_2$.],
) <p1-fig-elem-kalai>

#known("Theorem", "Whiteley [Whi84]; see [Kal87, §4, Theorem W] and [Kal94, §4.3]")[
  Let $P$ be a $d$-polytope, $d >= 3$. For every triangulation of the $2$-faces without new
  vertices, Kalai's framework of $P$ is infinitesimally rigid. Hence
  $dim S(P) = g_2(cal(P))$.
] <p1-thm-rigid>

We quote the theorem in the form of [Kal87, §4, Theorem W]; [SWZ09, Thm 2.3] states it in the same form with the reference [Whi84, Thm 8.6 with Thm 2.9]. The last statement follows, because there are $f_1 + f_(0 2) - 3 f_2 = d f_0 - binom(d+1, 2) + g_2$ bars.
For $d = 3$ this is the theorem of Dehn [Deh16] (for simplicial polytopes) and Alexandrov
[Ale05, Ch. 10]: the framework of a $3$-polytope with triangulated faces has $3 f_0 - 6$
bars and no self-stress.

If both ends of a bar lie in a face $F$ of $P$, then the bar lies in $F$: the smallest face
containing the two ends is the bar itself, or the $2$-face of which it is a diagonal. So the
bars with both ends in $F$ form Kalai's framework of $F$ for the induced triangulation, and
a self-stress of $F$, extended by zero, is a self-stress of $P$. We write $S(F) subset S(P)$.

The second input from the literature is used in this part only for $d >= 5$. Recall the quotient
$P \/ F$ of a face $F$ from @p1-sec-faces.

#known("Theorem", "Braden [Bra06, Thm 1.2]")[
  For every polytope $P$ and every face $F$ of $P$,
  $g(cal(P), t) >= g(cal(F), t) dot g(cal(P) \/ cal(F), t)$ coefficientwise. In degree $2$:
  $ g_2(cal(P)) >= g_2(cal(F)) + g_1(cal(F)) g_1(cal(P) \/ cal(F)) + g_2(cal(P) \/ cal(F)). $
] <p1-thm-mono>

We use it only in degree $2$. It was conjectured by Kalai, who sketched a proof of the
inequality in degree $2$ with stresses [Kal94, Thm 4.1]. For rational polytopes the theorem is due to Braden and MacPherson [BM99], and
Braden notes that their argument carries over to arbitrary polytopes [Bra06].
The following consequences are due to Kalai.

#lemma(name: "Kalai [Kal87, p. 145]; [Kal94, Thm 4.3]")[
  Let $P$ be an elementary $d$-polytope, $d >= 4$. Then
  + every facet of $P$ is elementary;
  + every vertex figure of $P$ is elementary;
  + every $2$-face of $P$ with at least four vertices lies in exactly $d - 2$ facets.
  For $d = 4$, (1)–(3) hold for every $4$-polytope.
] <p1-lem-elem-kalai>

#proof[
  (1) $S(F) subset S(P) = 0$ and @p1-thm-rigid for $F$ (or, if $d = 4$, $g_2(cal(F)) = 0$ for the
  $3$-polytope $F$, as computed above). (2) @p1-thm-mono for a vertex $F = p$, where $g(cal(F), t) = 1$. (3) Let $G$ be a
  $2$-face with $t >= 4$ vertices. Then $g_1(G) = t - 3 >= 1$, so @p1-thm-mono gives
  $g_1(P \/ G) = 0$: the $(d-3)$-polytope $P \/ G$ is a simplex and has $d - 2$ facets. These
  correspond to the facets of $P$ that contain $G$. For $d = 4$: facets and vertex figures
  are $3$-polytopes, and a $2$-face lies in exactly two facets.
]

We also use the following standard fact.

#lemma[
  Let $G$ be a face of $P$ and $W$ the span of the $vb(V)_i$, $i in G$. The forms $H_j$ of the
  facets $F_j supset.eq G$ span the space of all linear forms that vanish on $W$, which has
  dimension $d - dim G$. In particular, if $G$ lies in exactly $d - dim G$ facets, their
  forms are linearly independent.
] <p1-lem-elem-normal>

#proof[
  Let $Y$ be the common kernel of these $H_j$, so $W subset.eq Y$. Let $vb(x)$ be a positive
  combination of all $vb(V)_i$, $i in G$. Then $H_j (vb(x)) > 0$ for every facet $F_j$ that does not
  contain $G$. For $vb(y) in Y$ and small $epsilon > 0$ the point $vb(x) + epsilon vb(y)$ therefore
  satisfies $H_j >= 0$ for all $j$, so it lies in the cone spanned by all $vb(V)_i$, and it lies
  in all facets of this cone that contain $G$. The intersection of these facets is the cone
  over $G$ [Zie95, Thm 2.7], so $vb(x) + epsilon vb(y) in W$ and $vb(y) in W$. Hence $Y = W$, and the
  forms span the annihilator of $W$.
]
