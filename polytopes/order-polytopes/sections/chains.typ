#import "../preamble.typ": *

= Attaching chains <sec-ord-series>

Projective uniqueness survives when chains are attached to the extremal elements of a cycle
poset. In the notation of @sec-ord-subdiv this is subdividing the edges at $hat(0)$ and
$hat(1)$.

#corollary[
  Let $Z$ be a cycle poset, $k >= 2$. Attach a chain with $p_i >= 0$ new elements below $z_i$ for
  every even $i$ and above $z_i$ for every odd $i$, with no relations other than those that follow
  by transitivity. The order polytope of the resulting poset is projectively unique.
] <cor-ord-chains>

#proof[
  The poset is obtained from $Z$ by subdividing edges at $hat(0)$ and $hat(1)$ repeatedly
  (@fig-ord-chains (a)). In each step the diagram consists of the $vb(epsilon)_e$ and the vectors
  $vb(epsilon)_(i-1) + vb(epsilon)_i$, with multiplicities, and the vector that is repeated is some
  $vb(epsilon)_(i-1) + vb(epsilon)_i$. So the statement follows from @lem-ord-series and
  @lem-ord-connected, starting from $Z$, which is Gale-rigid by the proof of @thm-ord.
]

#figure(
  grid(columns: 2, column-gutter: 1.4cm, align: bottom,
    cetz.canvas(length: 0.7cm, {
      import cetz.draw: *
      let P = (
        "h0": (1.5, 0), "y1": (0, 1), "y2": (0, 2), "z0": (0, 3), "z2": (3, 3),
        "z1": (0, 4.6), "z3": (3, 4.6), "x": (3, 5.6), "h1": (1.5, 6.6),
      )
      let ep(..i) = i.pos().map(j => $vb(epsilon)_#j$).join($+$)
      // (edge, label, position parameter, anchor)
      let E = (
        ("h0", "y1", ep(3, 0), 0.5, "north-east"), ("y1", "y2", ep(3, 0), 0.5, "east"),
        ("y2", "z0", ep(3, 0), 0.5, "east"), ("h0", "z2", ep(1, 2), 0.5, "north-west"),
        ("z0", "z1", ep(0), 0.5, "east"), ("z2", "z3", ep(2), 0.5, "west"),
        ("z2", "z1", ep(1), 0.22, "north-east"), ("z0", "z3", ep(3), 0.22, "north-west"),
        ("z1", "h1", ep(0, 1), 0.5, "south-east"), ("z3", "x", ep(2, 3), 0.5, "west"),
        ("x", "h1", ep(2, 3), 0.5, "south-west"),
      )
      for (a, b, lab, t, an) in E {
        let p = P.at(a)
        let q = P.at(b)
        line(p, q, stroke: 0.8pt)
        content((p.at(0) + t * (q.at(0) - p.at(0)), p.at(1) + t * (q.at(1) - p.at(1))),
          text(size: 7pt, fill: accent, lab), anchor: an, padding: 0.1)
      }
      for k in ("y1", "y2", "x") { circle(P.at(k), radius: 0.06, fill: gray, stroke: 0.5pt) }
      for k in ("h0", "h1") { circle(P.at(k), radius: 0.06, fill: white, stroke: 0.6pt) }
      content(P.h0, text(size: 8pt, $hat(0)$), anchor: "north", padding: 0.2)
      content(P.h1, text(size: 8pt, $hat(1)$), anchor: "south", padding: 0.12)
      vtx(P.z0, name: $z_0$, anchor: "east")
      vtx(P.z2, name: $z_2$, anchor: "west")
      vtx(P.z1, name: $z_1$, anchor: "east")
      vtx(P.z3, name: $z_3$, anchor: "west")
      content((1.5, -1.1), text(size: 8pt)[(a)])
    }),
    cetz.canvas(length: 0.8cm, {
      import cetz.draw: *
      let P = ("h0": (0.8, 0), "0": (0, 1), "1": (1.6, 1), "3": (0, 3), "2": (1.6, 3), "h1": (0.8, 4))
      let draw-hat(P, dx, sub) = {
        let s(k) = (P.at(k).at(0) + dx, P.at(k).at(1))
        for (a, b) in (("h0", "0"), ("h0", "1"), ("0", "3"), ("1", "2"), ("3", "h1"), ("2", "h1")) {
          line(s(a), s(b), stroke: 0.8pt)
        }
        if sub {
          let zz = (0.8 + dx, 2)
          line(s("0"), zz, s("2"), stroke: 0.8pt)
          vtx(zz, name: $z$, anchor: "west", fill: accent, r: 0.08)
        } else {
          line(s("0"), s("2"), stroke: 1.8pt + accent)
        }
        for k in ("h0", "h1") { circle(s(k), radius: 0.06, fill: white, stroke: 0.6pt) }
        content(s("h0"), text(size: 8pt, $hat(0)$), anchor: "north", padding: 0.2)
        content(s("h1"), text(size: 8pt, $hat(1)$), anchor: "south", padding: 0.12)
        for k in ("0", "1", "2", "3") {
          let col = if sub and k in ("1", "3") { accent } else { black }
          vtx(s(k), name: $#k$, anchor: if k in ("0", "3") { "east" } else { "west" }, fill: col, r: if col == accent { 0.08 } else { 0.06 })
        }
      }
      draw-hat(P, 0, false)
      line((2.35, 2), (3.25, 2), mark: (end: ">", fill: black), stroke: 0.7pt)
      draw-hat(P, 4, true)
      content((2.8, -1.1), text(size: 8pt)[(b)])
    }),
  ),
  caption: [(a) The diagram $hat(Pi)$ of the poset of @cor-ord-chains obtained from the crown
    $Z(1,1,1,1)$ with $p_0 = 2$, $p_3 = 1$ and $p_1 = p_2 = 0$; each edge carries the vector of its facet in a facet Gale
    diagram, by @lem-ord-diagram and @lem-ord-series. (b) Left, the diagram $hat(Pi)$ of the poset with
    the cover relations $0 cov 2$, $0 cov 3$, $1 cov 2$; subdividing the edge $0 cov 2$ (red) by $z$
    gives the poset on the right, with the antichain ${z, 1, 3}$ (red).],
) <fig-ord-chains>

Subdividing an edge does not preserve projective uniqueness in general; this is shown by [BGT22, Example 5.3], as follows. The poset with the
cover relations $0 cov 2$, $0 cov 3$, $1 cov 2$ is ranked and has width $2$, so its order
polytope is graphic [BGT22, Thm 5.4] and therefore projectively unique, also with labels
(@sec-slack); subdividing $0 cov 2$ by a new element $z$
gives a poset with five elements and the antichain ${z, 1, 3}$ (@fig-ord-chains (b)), whose order polytope is
not projectively unique by @prop-ord-census (i). A certificate for this poset alone is computed by
`code/subdivide.py`. The opposite direction holds.

#proposition[
  If $Pi$ arises from a poset $Pi'$ by subdividing an edge of the Hasse diagram of
  $hat(Pi')$ and $OO(Pi)$ is projectively unique, then $OO(Pi')$ is projectively unique.
] <prop-ord-converse>

#proof[
  Let $gamma = (x cov y)$ be the edge and $gamma_1 = (x cov z)$, $gamma_2 = (z cov y)$ the new edges. Let
  $P' subset bb(R)^(d')$ be a realization of the labelled type of $OO(Pi')$, and let $h$ be an affine
  function that is non-negative on $P'$ and vanishes exactly on the facet of $gamma$. Put
  $ W(P') = {(vb(y), s) in bb(R)^(d') times bb(R) : vb(y) in P', thick 0 <= s <= h(vb(y))} . $
  This is a polytope of dimension $d' + 1$. Its vertices are $(vb(v), 0)$ for all vertices $vb(v)$ of $P'$, and
  $(vb(v), h(vb(v)))$ for the vertices $vb(v)$ that miss the facet of $gamma$; its facets are
  ${s = h}$, ${s = 0}$, and one facet over every facet of $P'$ other than that of $gamma$. If $vb(v)$
  lies on the facet of $gamma$, then $(vb(v), 0)$ misses the facets over those that $vb(v)$ misses. If
  $vb(v)$ misses the facet of $gamma$, then $(vb(v), 0)$ misses ${s = h}$ and $(vb(v), h(vb(v)))$ misses
  ${s = 0}$, and both miss the facets over the other facets that $vb(v)$ misses. With the labels
  $gamma_1$ for ${s = h}$ and $gamma_2$ for ${s = 0}$ these are the cofacets of $OO(Pi)$ described in the
  first paragraph of the proof of @lem-ord-series. So $W(P')$ is a realization of the labelled
  type of $OO(Pi)$, and its facet with the label $gamma_2$ is $P' times {0}$, with the vertex labels
  of $P'$.

  Now let $P'_1, P'_2$ be two realizations of the type of $OO(Pi')$. Since $OO(Pi)$ is projectively
  unique, there is a projective transformation, admissible for $W(P'_1)$, that maps every vertex
  of $W(P'_1)$ to the vertex of $W(P'_2)$ with the same label. It maps the facet with the label
  $gamma_2$ to the facet with the label $gamma_2$, hence the hyperplane $s = 0$ to itself, and its
  restriction to this hyperplane is a projective transformation that is admissible for $P'_1$
  and maps every vertex of $P'_1$ to the corresponding vertex of $P'_2$.
]

The proof uses the labels, but the proposition holds for the unlabelled notion of [BGT22] as well,
since the two notions agree for order polytopes (@sec-ord-def).
A computation agrees with the proposition: all edges of all posets $Pi'$ with at most $6$
elements were subdivided, and a poset whose order polytope is not projectively unique never gave
a projectively unique one (`code/subdivide.py`).

