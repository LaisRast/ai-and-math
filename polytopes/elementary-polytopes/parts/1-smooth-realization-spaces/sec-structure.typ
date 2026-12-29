#import "notation.typ": *

= Connected sums and removal moves <p1-sec-elem-structure>

In this section $d = 4$. The two operations are used in all later parts.

*Connected sums.* A $4$-polytope $P$ is a _connected sum along a simplex_ if it has four
vertices whose four triangles are $2$-faces of $P$ but which do not span a facet. Let $T$
be the tetrahedron spanned by these vertices and $E$ its hyperplane. The _summands_ are
the two polytopes $Q_1, Q_2$ into which $E$ cuts $P$ (@p1-fig-elem-sum).

#figure(
  grid(columns: 2, column-gutter: 1.8cm, align: bottom,
    ..(true, false).map(whole => cetz.canvas(length: 1.15cm, {
      import cetz.draw: *
      let pr(p) = (p.at(0) + 0.3 * p.at(1), p.at(2) + 0.33 * p.at(1))
      let ang = (-65deg, 55deg, 175deg)
      let lift = if whole { 0 } else { 0.75 }
      let A(r) = pr((calc.cos(ang.at(r)), calc.sin(ang.at(r)), 0))
      let B(r, up) = pr((calc.cos(ang.at(r)), calc.sin(ang.at(r)), 1 + up))
      let C(r) = pr((0.5 * calc.cos(ang.at(r)), 0.5 * calc.sin(ang.at(r)), 1.9 + lift))
      let hid = (dash: "dashed", thickness: 0.6pt)
      let ed = 0.8pt
      let tf = acc.lighten(75%)
      for up in if whole { (0,) } else { (0, lift) } {
        line(B(0, up), B(1, up), B(2, up), close: true, fill: tf, stroke: none)
      }
      line(A(1), A(2), stroke: hid)
      line(A(0), A(1), stroke: ed)
      line(A(0), A(2), stroke: ed)
      for r in range(3) { line(A(r), B(r, 0), stroke: ed) }
      for r in range(3) { line(B(r, lift), C(r), stroke: ed) }
      line(C(0), C(1), C(2), close: true, stroke: ed)
      for up in if whole { (0,) } else { (0, lift) } {
        line(B(0, up), B(1, up), stroke: 0.9pt + acc)
        line(B(0, up), B(2, up), stroke: 0.9pt + acc)
        line(B(1, up), B(2, up), stroke: if whole or up > 0 { (paint: acc, dash: "dashed", thickness: 0.7pt) } else { 0.9pt + acc })
      }
      for r in range(3) { vtx(A(r), r: 0.045) }
      for up in if whole { (0,) } else { (0, lift) } {
        for r in range(3) { vtx(B(r, up), r: 0.045) }
      }
      for r in range(3) { vtx(C(r), r: 0.045) }
      let mid = pr((0, 0, 1))
      if whole {
        content(mid, text(size: 8pt, fill: acc)[$T$])
        content(pr((0.5, -0.9, -0.45)), text(size: 8pt)[(a) $P$])
      } else {
        content(mid, text(size: 8pt, fill: acc)[$T$])
        content((mid.at(0), mid.at(1) + lift), text(size: 8pt, fill: acc)[$T$])
        content(pr((1.35, 0, 0.5)), text(size: 8pt)[$Q_1$], anchor: "west")
        content(pr((1.05, 0, 1.8 + lift)), text(size: 8pt)[$Q_2$], anchor: "west")
        content(pr((0.5, -0.9, -0.45)), text(size: 8pt)[(b) $Q_1$ and $Q_2$])
      }
    }))
  ),
  caption: [A connected sum along a simplex, drawn one dimension lower. (a) The triangle $T$
    spanned by three vertices whose three edges are edges of $P$ is not a face, and its plane
    $E$ meets $P$ in $T$. (b) $E$ cuts $P$ into the summands $Q_1$ and $Q_2$, here a triangular
    prism and a frustum, which have $T$ as a common facet.],
) <p1-fig-elem-sum>

#proposition[
  Let $P$ be a connected sum along a simplex with summands $Q_1, Q_2$. Then
  $P inter E = T$, the facets of $Q_1$ and $Q_2$ are $T$ and the facets of $P$ on the
  respective side of $E$, and
  $g_2(cal(P)) = g_2(cal(Q)_1) + g_2(cal(Q)_2)$, $c(P) = c(Q_1) + c(Q_2)$.
] <p1-prop-elem-sum>

#proof[
  The four vertices are affinely independent, since four different triangular $2$-faces do
  not lie in one plane; so $T$ is a tetrahedron. Each triangle of $T$ is a face of $P$ that
  lies in $E$, hence a facet of the $3$-polytope $P inter E$. So $P inter E$ lies in the four
  half-spaces of $E$ that are bounded by the planes of these triangles and contain $T$; their
  intersection is $T$, so $P inter E = T$. The relative interior of $T$ lies in the interior of $P$: otherwise $T$ would lie in
  a facet with hyperplane $E$, and this facet would be $P inter E = T$. A facet $F$ of $P$
  meets $E$ in the face $F inter T$ of $T$, which is not $T$ and is a face of $P$; so $F$ lies
  on one side of $E$ (otherwise $F inter E$ would contain a relative interior point of $F$, and
  the face $F inter T$ of $P$ would contain $F$).
  This gives the facets of $Q_1$ and $Q_2$. Hence $f_0$, $f_3$ and $f_(0 3)$ of $P$ are the
  sums for $Q_1$ and $Q_2$ minus $4$, $2$ and $8$; so $g_2$ is additive by @p1-eq-elem-g2four, and
  $NG(cal(P)) = NG(cal(Q)_1) + NG(cal(Q)_2) - 16$. Let $M(Q)$ be the space of first-order
  motions $dot(vb(w))$ of the vertices of a polytope $Q$ for which the vertices of every facet stay
  on a common hyperplane to first order. It does not change under translation of $Q$, and for
  $Q$ with $vb(0)$ in its interior it is the projection of $ker J$ to the coordinates $dot(vb(w))$,
  which is injective; so
  $dim M(Q) = NG(cal(Q)) + c(Q)$. A tetrahedron imposes no condition. So $M(P)$ is the fibre
  product of $M(Q_1)$ and $M(Q_2)$ over the space $(bb(R)^4)^4$ of motions of the vertices of
  $T$. Both $M(Q_i)$ contain the affine vector fields, which map onto $(bb(R)^4)^4$; hence
  $dim M(P) = dim M(Q_1) + dim M(Q_2) - 16$. With the formula for $NG$ above this gives
  $c(P) = c(Q_1) + c(Q_2)$.
]

So @p1-conj-Y and @p1-q-two reduce to polytopes such that neither they nor their polars are
connected sums along a simplex.

*Removing a simple vertex.* The next operation preserves both $g_2$ and the stresses.

#theorem[
  Let $vb(v)$ be a simple vertex of a $4$-polytope $P$ that is not a simplex, and let $q$ be the
  number of tetrahedra among the four facets through $vb(v)$. Then $Q = conv("vert" P without {vb(v)})$
  is a $4$-polytope (@p1-fig-elem-move) whose facets are: the tetrahedron $T$ spanned by the four neighbours of
  $vb(v)$; the facets of $P$ that do not contain $vb(v)$; and $conv(F without {vb(v)})$ for the $4 - q$
  facets $F$ through $vb(v)$ that are not tetrahedra. Moreover $g_2(cal(Q)) = g_2(cal(P))$,
  $f_0 + f_3$ drops by $q$, and restriction of the matrices is an isomorphism
  $Omega(P) -> Omega(Q)$.
] <p1-thm-elem-move>

#proof[
  Let $vb(p)_1, ..., vb(p)_4$ be the neighbours of $vb(v)$; they are affinely independent. Let $E_T$ be
  the hyperplane of $T$, and $E_T^+$ the closed half-space that contains $vb(v)$. Since $P$ lies in
  the cone with apex $vb(v)$ spanned by the $vb(p)_i - vb(v)$, we have $P inter E_T^+ = conv(vb(v), T)$. So
  $vb(v)$ is the only vertex of $P$ outside the other closed half-space $E_T^-$, the edges of
  $P$ that leave $E_T^-$ are the edges $vb(v) vb(p)_i$, and they meet $E_T$ in the points $vb(p)_i$. Hence
  $P inter E_T^-$ has the vertex set $"vert" P without {vb(v)}$ and equals $Q$. Since $P$ is not
  a simplex, it has a vertex that is not in $E_T$, so $Q$ is $4$-dimensional and
  $T = P inter E_T$ is a facet of $Q$. A facet $F$ through $vb(v)$ is cut
  by $E_T^-$ in a $3$-polytope unless its vertices are $vb(v)$ and three of the $vb(p)_i$. Counting:
  $f_0$ changes by $-1$, $f_3$ by $1 - q$, and $f_(0 3)$ by $4 - (4 - q) - 4 q = -3q$, so
  $g_2$ does not change by @p1-eq-elem-g2four. Let $omega in Omega(P)$. Its row at $vb(v)$ vanishes, since
  the four forms $H_j$ at a simple vertex are independent (@p1-lem-elem-normal), and its columns at tetrahedra
  vanish. The remaining entries satisfy the conditions @p1-eq-hom-pre for $Q$, with zero column
  at $T$: the facets $conv(F without {vb(v)})$ have the forms of $F$. Conversely a stress of $Q$
  vanishes on $T$ and extends by zero to a stress of $P$.
]

#figure(
  grid(columns: 2, column-gutter: 1.6cm, align: bottom,
    ..(true, false).map(full => cetz.canvas(length: 1.7cm, {
      import cetz.draw: *
      let pr(x, y, z) = (x + 0.45 * y, z + 0.3 * y)
      let C = ((0,0,0),(1,0,0),(0,1,0),(1,1,0),(0,0,1),(1,0,1),(0,1,1),(1,1,1))
      let E = ((0,1),(0,2),(1,3),(2,3),(4,5),(4,6),(5,7),(6,7),(0,4),(1,5),(2,6),(3,7))
      let hidden = (0, 2)   // edges at the vertex (0,1,0) behind
      let v = 5             // the simple vertex (1,0,1)
      let nb = (4, 7, 1)    // its neighbours
      let P(i) = pr(..C.at(i))
      if not full {
        line(P(4), P(7), P(1), close: true, fill: acc.lighten(75%), stroke: 0.9pt + acc)
      }
      for e in E {
        let (a, b) = e
        if not full and (a == v or b == v) { continue }
        let st = if a == 2 or b == 2 { (dash: "dashed", thickness: 0.6pt) } else { 0.8pt }
        if full and (a == v or b == v) { st = 1.1pt + acc }
        line(P(a), P(b), stroke: st)
      }
      for i in range(8) {
        if not full and i == v { continue }
        vtx(P(i), r: 0.045, fill: if full and i == v { acc } else { black })
      }
      if full { content(P(v), text(size: 8pt, fill: acc)[$vb(v)$], anchor: "north-west", padding: 0.1) }
      else { content(pr(0.75, 0.4, 0.62), text(size: 8pt, fill: acc)[$T$]) }
      content(pr(0.5, 0, -0.35), text(size: 8pt)[#if full [(a) $P$] else [(b) $Q$]])
    }))
  ),
  caption: [The removal of a simple vertex, drawn one dimension lower. (a) A cube $P$ and a
    vertex $vb(v)$ that lies in exactly three facets. (b) $Q = conv("vert" P without {vb(v)})$: the
    neighbours of $vb(v)$ span a new facet $T$, a simplex; the three facets through $vb(v)$ lose $vb(v)$.
    In @p1-thm-elem-move a facet through $vb(v)$ that is itself a simplex disappears instead; here
    there is none.],
) <p1-fig-elem-move>

By polarity there is a second operation: if $F$ is a simplex facet of $P$, apply
@p1-thm-elem-move to the corresponding simple vertex of the polar $P^*$ and pass to the polar
again, with respect to an interior point of the new polytope. It also preserves $g_2$, by @p1-eq-elem-g2four, and $c$ (@p1-lem-inv-pre). We call both
operations _removal moves_. In dimension $3$ the analogous moves remove a vertex of degree
$3$ or a triangular face, as in the proof of Steinitz' theorem [Zie95, Lect. 4].

If a $4$-polytope can be reduced to $4$-simplices by removal moves and by splitting connected sums, then
it is elementary, and @p1-prop-elem-sum and @p1-thm-elem-move prove $c = 0$ at all its realizations without the stress map.

The two operations apply to all $4$-polytopes, not only to elementary ones; they preserve $g_2$ and $c$, respectively add
them. In Part VII we use them to reduce the $4$-polytopes with $g_2 = 1$ and at most nine vertices or at most nine facets to a single class of four polytopes, all of whose realizations are unobstructed. So in this range the answer to @p1-q-two is yes (@p7-cor-one-census).

#remark(name: [the structure of the elementary polytopes])[
  In Part II we show that the elementary $4$-polytopes are exactly the
  polytopes obtained by certain gluings from simplices, pyramids over $3$-polytopes and copies of the
  hypersimplex $Delta(5, 2)$; that removal
  moves alone reduce every elementary $4$-polytope to the simplex, a $4$-dimensional analogue of Steinitz'
  reduction (@p2-thm-reduction); and that every elementary $4$-polytope is flag-peelable (@p2-thm-peelable) and has rational
  realizations (@p2-thm-rational). The proofs cut a polytope along _sections_: four vertices of which every three lie in a
  common facet and the four in none. They use @p1-thm-rigid. In Part IV the description by gluings is extended to
  every dimension $d >= 4$. The building blocks are the simplex, iterated pyramids over $3$-polytopes, and iterated pyramids over the
  hypersimplices $Delta(m, 2)$, $5 <= m <= d + 1$ (@p4-thm-classification, @p4-thm-decomposition). One step of that proof uses @p1-thm-elem: the incidence equations at a realization of an elementary polytope are linearly
  independent, so a facet can be bent along a section of it. Nothing in Part I depends on these results.
] <p1-rem-structure>
