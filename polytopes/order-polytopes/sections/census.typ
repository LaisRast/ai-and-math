#import "../preamble.typ": *

= Posets with at most seven elements <sec-ord-census>

The following census is computed, in exact arithmetic. It shows that the smallest counterexamples
to [BGT22, Conj. 5.8] are cycle posets, and that there are others.

#proposition(name: "computed")[
  (i) Every poset of width at least $3$ with at most $5$ elements has an order polytope that is
  not projectively unique. So [BGT22, Conj. 5.8] holds for posets with at most $5$ elements.

  (ii) Of the $243$ posets of width at least $3$ with $6$ elements, exactly three have a
  projectively unique order polytope: $Pi_0$, its dual, and the crown.

  (iii) Of the $1820$ posets of width at least $3$ with $7$ elements, exactly $25$ have a
  projectively unique order polytope. All $25$ have width $3$.
] <prop-ord-census>

_How this was computed._ _Enumeration._ There are $1, 2, 5, 16, 63, 318, 2045$ posets with $1, ..., 7$ elements,
and $0, 0, 1, 6, 37, 243, 1820$ of them have width at least $3$
(`code/enumerate_posets.py`).

_Certificates of non-uniqueness._ For a poset that is claimed not to be projectively unique
there is a certificate: a rational matrix of facet forms $H_j$ whose cone, computed from scratch, has
the labelled face lattice of $OO(Pi)$, and whose slack matrix has a $2 times 2$ submatrix with four
non-zero entries and non-zero determinant. The slack matrix of $OO(Pi)$ itself has entries $0$
and $1$, so the slack matrix of every projective image of $OO(Pi)$, with any labelling, is a $0\/1$
matrix with rows and columns multiplied by positive numbers, and all such determinants vanish.
Hence a certificate proves that $OO(Pi)$ is not projectively unique, also in the unlabelled sense
of [BGT22]. Certificates were found for all posets of width at least $3$ other than the $3$ and
the $25$ of the proposition by perturbing a single facet
inequality of $OO(Pi)$ (`code/census.py`), with one exception: for the poset
${0, 1} < {2, 3, 4} < {5, 6}$, the ordinal sum of antichains of sizes $2, 3, 2$, this search found
nothing, and a certificate was constructed in another way (`code/certificate_2_3_2.py`).

_Uniqueness._ For
$Pi_0$, its dual and the crown, projective uniqueness is @thm-ord. Of the $25$ posets with $7$
elements, $6$ are obtained from these three by adding a minimum or a maximum, so their order
polytopes are pyramids over projectively unique polytopes: if a minimum $z$ is added to $Pi$, then all
vertices except $vb(1)_(Pi union {z})$ lie on the facet $t_z = 0$, which is $OO(Pi)$. Pyramids over projectively
unique polytopes are projectively unique, because a projective transformation between the bases extends to
one between the pyramids that maps apex to apex. The larger poset is also Gale-rigid if $Pi$ is: the number
$m - d - 1$ is the same, the cofacet of the apex consists of one facet only, whose Gale vector is therefore $vb(0)$,
and the other cofacets are those of $OO(Pi)$. Of the others, $12$ are covered by @thm-ord and
@cor-ord-chains. For all $19$ posets that are not pyramids, projective uniqueness was in addition
established by solving equations for the facet Gale diagram exactly (`code/unique_slack.py`).
So for $7$ of the $25$ posets projective uniqueness rests on this computation alone.

_The equations for the Gale diagram._ The Gale vectors of the facets of a cofacet of size $m - d$ are normalised to
$vb(e)_1, ..., vb(e)_(m-d-1), -(1, ..., 1)$; the remaining Gale vectors are added one at a time
as negative combinations, with new positive parameters, of the vectors of a cofacet in which
they are the only new element, where one coefficient is $1$ after rescaling the new vector. Such
a cofacet of size $m - d$ and such an order of the remaining facets exist for all $19$ posets.
The remaining cofacets give equations: for a cofacet with at most $m - d - 1$ elements all
minors of its size vanish, since a positive circuit is linearly dependent (@lem-ord-gale (i)).
A Gröbner basis shows that the ideal of these equations,
saturated by the product of the parameters, is the maximal ideal of one rational point in the
polynomial ring over $bb(Q)$ in the parameters, at
which the vectors are positive multiples of a facet Gale diagram of $OO(Pi)$. So the facet
Gale diagram of every realization has this form, and @lem-ord-gale (ii) applies.
Since only the positive circuits were used, these posets are Gale-rigid.

_Independent checks._ Parts (i) and (ii) were computed twice with
independent programs (`code/census.py` and `code/independent/`; the second one uses different
certificates, from first-order arguments, products, and Gale vectors); part (iii)
was computed with one program only.

Up to duality the $25$ posets form $14$ classes, listed in @tab-ord-classes: $3$ classes of pyramids,
$7$ classes covered by @thm-ord and @cor-ord-chains ($3$ of them are cycle posets), $2$ classes that arise by
subdividing an edge of a poset of width $2$ with $6$ elements, and the classes of the two posets
$ X_1: quad & 0 cov 3, thick 0 cov 4, thick 1 cov 3, thick 1 cov 5, thick 2 cov 4, thick 2 cov 5, thick 3 cov 6, thick 4 cov 6, \
  X_2: quad & 0 cov 2, thick 0 cov 3, thick 0 cov 4, thick 1 cov 2, thick 1 cov 3, thick 2 cov 5, thick 3 cov 6, thick 4 cov 5, thick 4 cov 6. $
$X_1$ is the crown with one element added above two of its three maximal elements. The Hasse
diagrams of $X_1$ and $X_2$ (@fig-ord-x12) are not cycles with chains attached, and neither poset arises from a
smaller one by subdividing an edge. We have no proof of projective uniqueness for $X_1$ and
$X_2$ other than the computation.

#figure(
  grid(columns: 2, column-gutter: 1.6cm, align: bottom,
    cetz.canvas(length: 0.85cm, {
      import cetz.draw: *
      let P = ("0": (0, 0), "1": (1, 0), "2": (2, 0), "3": (0, 1.5), "4": (1, 1.5), "5": (2, 1.5), "6": (0.5, 3))
      for (a, b) in ((0, 3), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5), (3, 6), (4, 6)) {
        line(P.at(str(a)), P.at(str(b)), stroke: 0.8pt)
      }
      for (k, p) in P {
        let an = if k == "6" { "south" } else if p.at(1) == 0 { "north" } else if k == "5" { "west" } else if k == "4" { "south-west" } else { "east" }
        vtx(p, name: $#k$, anchor: an)
      }
      content((1, -1.0), text(size: 8pt)[(a) $X_1$])
    }),
    cetz.canvas(length: 0.85cm, {
      import cetz.draw: *
      let P = ("1": (-0.5, 0), "0": (1, 0), "2": (0, 1.5), "4": (1, 1.5), "3": (2, 1.5), "5": (0.5, 3), "6": (1.5, 3))
      for (a, b) in ((0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (2, 5), (3, 6), (4, 5), (4, 6)) {
        line(P.at(str(a)), P.at(str(b)), stroke: 0.8pt)
      }
      for (k, p) in P {
        let an = if p.at(1) == 3 { "south" } else if p.at(1) == 0 { "north" } else if k == "3" { "west" } else if k == "4" { "north-east" } else { "east" }
        vtx(p, name: $#k$, anchor: an)
      }
      content((0.75, -1.0), text(size: 8pt)[(b) $X_2$])
    }),
  ),
  caption: [Hasse diagrams of the posets $X_1$ and $X_2$ with $7$ elements, whose order polytopes
    are projectively unique by the computation of @prop-ord-census. In (a) the elements
    $0, ..., 5$ form the crown of @fig-ord-posets (c).],
) <fig-ord-x12>

#figure(
  table(
    columns: 3, align: (left, center, left), stroke: 0.4pt, inset: 4.5pt,
    table.header([poset (up to duality)], [number], [projectively unique by]),
    [$Pi_0$ with a minimum added], [$2$], [pyramid, @thm-ord],
    [$Pi_0$ with a maximum added], [$2$], [pyramid, @thm-ord],
    [crown with six elements, with a minimum added], [$2$], [pyramid, @thm-ord],
    [$Z(3,2,1,1)$], [$2$], [@thm-ord],
    [$Z(2,2,2,1)$], [$1$], [@thm-ord],
    [$Z(2,1,1,1,1,1)$], [$1$], [@thm-ord],
    [$Pi_0$ with an element added below $z_0$], [$2$], [@cor-ord-chains],
    [$Pi_0$ with an element added below $z_2$], [$2$], [@cor-ord-chains],
    [$Pi_0$ with an element added above $z_1$], [$2$], [@cor-ord-chains],
    [crown with six elements, with an element added below $z_0$], [$2$], [@cor-ord-chains],
    [$0 cov 2, 0 cov 3, 1 cov 2, 1 cov 5, 2 cov 4, 3 cov 4, 3 cov 6, 5 cov 6$], [$1$], [computation],
    [$0 cov 2, 0 cov 3, 1 cov 2, 1 cov 4, 2 cov 6, 3 cov 4, 3 cov 5, 5 cov 6$], [$2$], [computation],
    [$X_1$], [$2$], [computation],
    [$X_2$], [$2$], [computation],
  ),
  caption: [The $25$ posets with $7$ elements and width at least $3$ whose order polytopes are projectively
    unique. The second column is $1$ if the poset is isomorphic to its dual, and $2$ if not. The third
    column names the reason for projective uniqueness.],
  kind: table,
) <tab-ord-classes>

#question[
  Which posets of width at least $3$ with a projectively unique order polytope do not arise from
  smaller posets by subdividing an edge as in @sec-ord-subdiv, by adding a minimum
  or a maximum, or by the join, the ordinal sum or the partial ordinal sum of [BGT22, Def. 4.1, 4.7], which preserve
  projective uniqueness [BGT22, Prop. 5.1]? With at most $7$ elements these are the crown with six elements, $X_1$, $X_2$
  and the duals of $X_1$, $X_2$ (computed with `code/unique_slack.py`).
] <q-ord-irred>
