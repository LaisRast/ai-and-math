#import "../preamble.typ": *

= Cycle posets <sec-ord-main>

#definition[
  Let $k >= 2$ and let $ell = (ell_0, ..., ell_(2k-1))$ be positive integers, indexed by
  $bb(Z) \/ 2k$. The _cycle poset_ $Z(ell)$ has elements $z_i$, $i in bb(Z) \/ 2k$, and for
  every $e in bb(Z) \/ 2k$ a chain with $ell_e$ cover relations between $z_e$ and $z_(e+1)$,
  called the _run_ $e$, which ascends from the end with even index; there are no other
  relations. So the $z_i$ with $i$ even are the minimal elements, the $z_i$ with $i$ odd are the
  maximal elements, $z_i$ lies on the runs $i - 1$ and $i$, the Hasse diagram is a cycle, and
  $Z(ell)$ has $d = sum_e ell_e$ elements (@fig-ord-posets).
]

A directed path in the cycle stays inside one run, since the $z_i$ are minimal or maximal; so
the order relations of $Z(ell)$ are those inside the runs. Since $k >= 2$, two different runs do
not have the same pair of ends, so every edge of the cycle is a cover relation, also in a run of
length one. Conversely, if the Hasse diagram of a poset is a cycle, then going around the cycle
the local minima and maxima alternate, and they are the minimal and maximal elements; so a
poset whose Hasse diagram is a cycle with $k >= 2$ minimal elements is a cycle poset $Z(ell)$. The poset $Z(1, ..., 1)$ is the _crown poset_ with $2k$ elements.

#figure(
  grid(columns: 3, column-gutter: 0.9cm, align: bottom,
    cetz.canvas(length: 0.85cm, {
      import cetz.draw: *
      let P = ("0": (1, 0), "1": (0, 1), "3": (1, 1), "2": (2, 1), "4": (0, 2), "5": (2, 2))
      for e in ("01", "02", "14", "25", "34", "35") { line(P.at(e.at(0)), P.at(e.at(1)), stroke: 0.8pt) }
      for (k, p) in P {
        let an = if p.at(1) == 2 { "south" } else if p.at(1) == 0 { "north" } else { "east" }
        let col = if k in ("1", "2", "3") { accent } else { black }
        vtx(p, name: $#k$, anchor: an, fill: col)
      }
      content((1, -1.0), text(size: 8pt)[(a) $Pi_0 = Z(2,1,1,2)$])
    }),
    cetz.canvas(length: 0.85cm, {
      import cetz.draw: *
      let ls = (2, 1, 3, 1, 2, 2)
      let z(i) = (1.15 * i, if calc.even(i) { 0 } else { 2 })
      for e in range(6) {
        let p = z(e)
        let q = z(e + 1)
        line(p, q, stroke: 0.8pt)
        let l = ls.at(e)
        for s in range(1, l) {
          let t = s / l
          circle((p.at(0) + t * (q.at(0) - p.at(0)), p.at(1) + t * (q.at(1) - p.at(1))), radius: 0.05, fill: gray, stroke: 0.5pt)
        }
        content(((p.at(0) + q.at(0)) / 2 + 0.28, 1.0 + (if calc.even(e) { -0.25 } else { 0.25 })), text(size: 7pt, fill: accent)[$#e$])
      }
      for i in range(6) {
        vtx(z(i), name: $z_#i$, anchor: if calc.even(i) { "north" } else { "south" })
      }
      circle(z(6), radius: 0.06, fill: white, stroke: 0.6pt)
      content(z(6), text(size: 8pt)[$z_0$], anchor: "north", padding: 0.12)
      content((3.45, -1.0), text(size: 8pt)[(b) $Z(2,1,3,1,2,2)$])
    }),
    cetz.canvas(length: 0.85cm, {
      import cetz.draw: *
      let P = ("0": (0, 0), "1": (1, 0), "2": (2, 0), "3": (0, 2), "4": (1, 2), "5": (2, 2))
      for e in ("03", "04", "13", "15", "24", "25") { line(P.at(e.at(0)), P.at(e.at(1)), stroke: 0.8pt) }
      for (k, p) in P {
        let col = if p.at(1) == 0 { accent } else { black }
        vtx(p, name: $#k$, anchor: if p.at(1) == 2 { "south" } else { "north" }, fill: col)
      }
      content((1, -1.0), text(size: 8pt)[(c) the crown $Z(1,1,1,1,1,1)$])
    }),
  ),
  caption: [Hasse diagrams of cycle posets; an antichain of size $3$ is marked in red in (a) and
    (c). (a) The poset $Pi_0$, with $z_0 = 0$, $z_1 = 4$, $z_2 = 3$, $z_3 = 5$. (b) A cycle poset
    with $k = 3$, drawn unrolled: the white point on the right is $z_0$ again. The red numbers
    are the indices of the runs; the gray points are the elements inside the runs. (c) The crown
    poset with six elements.],
) <fig-ord-posets>

The proof of @thm-ord is in @sec-ord-proof. A cycle poset has the antichain ${z_0, z_2, ..., z_(2k-2)}$ of
size $k$. For $k = 2$ it has an antichain of size $3$ if two runs with a common end, say the runs
$e - 1$ and $e$, both have length at least $2$: take one element inside each of them and the
element $z_(e+2)$, which does not lie on these runs.

#v(0.4em)
#proof(title: [Proof of @cor-ord-bgt])[
  In $Z(d-4, 1, 1, 2)$ with $d >= 6$ the runs $3$ and $0$ end in $z_0$ and
  have lengths $2$ and $d - 4 >= 2$; so the element inside the run $3$, an element inside the run
  $0$, and $z_2$ form an antichain. The poset is the union of three chains: the run $0$, the run
  $2$, and the element inside the run $3$; so its width is at most $3$, hence $3$. Its order
  polytope is projectively unique by @thm-ord, in the sense of @sec-faces and hence in the sense
  of [BGT22, Def. 2.2], where labels are ignored; so [BGT22, Conj. 5.8] fails for this poset. The crown with $2k$ elements has the antichain of its $k$ minimal elements,
  which gives a face that is a $k$-cube (@sec-ord-def).
]

The first example is $Pi_0 = Z(2,1,1,2)$, the poset on ${0, ..., 5}$ with the cover relations
$ 0 cov 1, quad 1 cov 4, quad 3 cov 4, quad 3 cov 5, quad 0 cov 2, quad 2 cov 5 $
and the antichain ${1, 2, 3}$ (@fig-ord-posets (a)). By @prop-ord-census below, six elements is
the smallest size of a counterexample, and $Pi_0$, its dual and the crown with six elements are
the only counterexamples of this size.

*Idea, on the example $Pi_0$.* The polytope $OO(Pi_0)$ has dimension $6$ and $10$ facets: six cover
relations and four facets of the extremal elements $z_0, ..., z_3$. Like every polytope with $m = d + 4$
facets, it is described by a configuration of $m = 10$ vectors in $bb(R)^(m-d-1) = bb(R)^3$, a
Gale diagram of its facets (@sec-ord-gale). For $OO(Pi_0)$ this configuration is as follows. Let $vb(epsilon)_0, ..., vb(epsilon)_3$
be four vectors that span $bb(R)^3$ and add up to $vb(0)$. The cover relations of the run $e$ get the
vector $vb(epsilon)_e$ (twice for $e = 0$ and $e = 3$), and the facet of $z_i$ gets
$vb(epsilon)_(i-1) + vb(epsilon)_i$. In the projective plane these are six points (@fig-ord-gale): the
four points $[vb(epsilon)_e]$, which are in general position, and the two points
$vb(m) = [vb(epsilon)_0 + vb(epsilon)_3] = [vb(epsilon)_1 + vb(epsilon)_2]$ and
$vb(m)' = [vb(epsilon)_0 + vb(epsilon)_1] = [vb(epsilon)_2 + vb(epsilon)_3]$, in which opposite sides of the
quadrilateral $[vb(epsilon)_0] [vb(epsilon)_1] [vb(epsilon)_2] [vb(epsilon)_3]$ meet. The $15$ vertices of
$OO(Pi_0)$ tell us which sets of these vectors have a positive linear dependency, and these sets
are the same in every realization. Each of the four vertices with an empty set $S$ in the sense of @lem-ord-cofacets gives a set of four vectors $vb(epsilon)_0, ..., vb(epsilon)_3$
(one cover from each run); so in every realization these four are a projective frame, and we
can move one of them to a standard position. Nine vertices give collinear triples on the four sides, and
two vertices say that the vectors of $z_0, z_2$ and of $z_1, z_3$ are opposite. So the point
of $z_0$ lies on the side $[vb(epsilon)_1] [vb(epsilon)_2]$, the point of $z_2$ lies on the side
$[vb(epsilon)_3] [vb(epsilon)_0]$, and they coincide: both are $vb(m)$. Finally the second cover relation of
the run $0$ lies on the lines through $vb(m)'$ and $[vb(epsilon)_1]$ and through $vb(m)$ and $[vb(epsilon)_3]$,
which meet in $[vb(epsilon)_0]$; likewise for the run $3$. So the configuration is determined up to a projective map, and
the positivity of the dependencies shows that it is determined up to a linear map and positive factors, which means
that the polytope is determined up to a projective transformation. The general proof follows the
first two steps for the crowns, with $bb(R)^(2k-1)$ in place of $bb(R)^3$; the third step, for
a second cover relation in a run, is replaced by a general lemma on subdividing a cover
relation (@lem-ord-series).

#figure(
  cetz.canvas(length: 0.8cm, {
    import cetz.draw: *
    let m = (0, 0)
    let e1 = (2, 0)
    let e2 = (5, 0)
    let e0 = (2, 2)
    let e3 = (25 / 8, 25 / 8)
    let mp = (2, 5)
    let ext(a, b, t) = (a.at(0) + t * (b.at(0) - a.at(0)), a.at(1) + t * (b.at(1) - a.at(1)))
    line(ext(e2, m, 1.12), ext(m, e2, 1.12), stroke: 0.7pt + gray)
    line(ext(e3, m, 1.2), ext(m, e3, 1.3), stroke: 0.7pt + gray)
    line(ext(mp, e1, 1.12), ext(e1, mp, 1.12), stroke: 0.7pt + gray)
    line(ext(mp, e2, 1.12), ext(e2, mp, 1.12), stroke: 0.7pt + gray)
    line(e0, e1, e2, e3, close: true, stroke: 1pt)
    vtx(e0, name: [$vb(epsilon)_0$ ($times 2$)], anchor: "east")
    vtx(e1, name: $vb(epsilon)_1$, anchor: "north-west")
    vtx(e2, name: $vb(epsilon)_2$, anchor: "north-east")
    vtx(e3, name: [$vb(epsilon)_3$ ($times 2$)], anchor: "west")
    vtx(m, name: [$vb(m)$: $thick z_0, z_2$], anchor: "north-west", fill: accent)
    vtx(mp, name: [$vb(m)'$: $thick z_1, z_3$], anchor: "west", fill: accent)
  }),
  caption: [The facet Gale diagram of $OO(Pi_0)$, drawn in the projective plane. The black points
    are the vectors $vb(epsilon)_e$ of the cover relations of the four runs; they form a quadrilateral.
    The red points carry the facets of the extremal elements: $z_0$ and $z_2$ give opposite vectors
    $plus.minus (vb(epsilon)_1 + vb(epsilon)_2)$, hence the same point $vb(m)$, where the sides
    $vb(epsilon)_1 vb(epsilon)_2$ and $vb(epsilon)_3 vb(epsilon)_0$ meet; likewise $z_1, z_3$ and $vb(m)'$. Every
    realization of $OO(Pi_0)$ has this diagram.],
) <fig-ord-gale>

