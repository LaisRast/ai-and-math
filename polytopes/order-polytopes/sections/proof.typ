#import "../preamble.typ": *

= Proof of @thm-ord <sec-ord-proof>

We show that cycle posets are Gale-rigid: first the crowns, from the cofacets of their
vertices, and then all cycle posets, which arise from crowns by subdividing cover relations
(@lem-ord-series). We describe the facet Gale diagram and the cofacets for all cycle posets,
since @sec-ord-ng uses them. Let $Z = Z(ell)$. By @eq-ord-facets the polytope $OO(Z)$ has
$m = d + 2k$ facets: one for each cover relation and one for each $z_i$. Let
$ V = bb(R)^(2k) \/ bb(R)(1, ..., 1), $
a vector space of dimension $2k - 1 = m - d - 1$, and let $vb(epsilon)_e in V$ be the image of the
$e$-th unit vector. So $sum_e vb(epsilon)_e = vb(0)$, and this is the only linear dependency of the
$vb(epsilon)_e$ up to a factor.

We write $vb(g)(c)$ and $vb(g)(z_i)$ for the Gale vectors of the facet of a cover relation $c$ and
of the facet of the extremal element $z_i$.

#lemma(name: "Gale diagram")[
  A facet Gale diagram of $OO(Z)$ is given by $vb(g)(c) = vb(epsilon)_e$ for every cover relation $c$ of
  the run $e$, and $vb(g)(z_i) = vb(epsilon)_(i-1) + vb(epsilon)_i$ for the facet of $z_i$.
] <lem-ord-diagram>

#proof[
  The forms $H_j$, written as vectors in $bb(R)^Z times bb(R)$, are $(vb(e)_y - vb(e)_x, 0)$ for $x cov y$, $(vb(e)_(z_i), 0)$ for
  $i$ even and $(-vb(e)_(z_i), 1)$ for $i$ odd. Consider a linear dependency. The coordinate of an
  element inside a run shows that the two cover relations at this element have the same
  coefficient; so the coefficient is constant on the run $e$, say $lambda_e$. The coordinate of
  $z_i$ shows that the coefficient of the facet of $z_i$ is $lambda_(i-1) + lambda_i$, for $i$ even
  and for $i$ odd. The last coordinate gives
  $sum_(i "odd") (lambda_(i-1) + lambda_i) = sum_e lambda_e = 0$. Conversely every
  $vb(lambda) in bb(R)^(2k)$ with $sum_e lambda_e = 0$ gives a dependency. These $vb(lambda)$ are the linear
  forms on $V$, and the coefficients are their values at $vb(epsilon)_e$ and at
  $vb(epsilon)_(i-1) + vb(epsilon)_i$.
]

#lemma(name: "cofacets")[
  The cofacets of the vertices of $OO(Z)$ are exactly the sets
  $ S union {"one cover relation of each run that contains no element of" S}, $ <eq-ord-cofacets>
  where $S$ is a set of elements $z_i$, no two of them adjacent on the cycle ($S = emptyset$ is
  allowed), and the elements of $S$ stand for their facets.
] <lem-ord-cofacets>

#proof[
  Let $U$ be a filter. A run is a chain from a minimal to a maximal element, so $U$ contains
  nothing of it, or all of it, or an upper part; in the last case exactly one cover relation
  $x cov y$ of the run has $x in.not U$, $y in U$, and we say that the run is _cut_ there
  (@fig-ord-cofacet). By
  @sec-ord-def the cofacet of $vb(1)_U$ consists of the cut cover relations, the minimal
  elements in $U$ and the maximal elements not in $U$; let $S$ be the set of these elements. A run
  that lies in $U$ has its minimal end in $S$ and its maximal end not in $S$; a run disjoint from
  $U$ has its maximal end in $S$ and its minimal end not in $S$; a run that is cut has no end in
  $S$. So no two elements of $S$ are adjacent, and exactly the runs without an element of $S$ are
  cut, each once. Conversely, given $S$ and the cuts, put into $U$ the runs through a minimal
  element of $S$ and the upper parts of the cut runs. This is consistent at every $z_i$: if $z_i$
  is in $S$, then its neighbours are not, and both runs at $z_i$ lie in $U$ or both are disjoint
  from $U$; if $z_i$ is not in $S$, then each of its two runs is cut or has its other end in $S$, and in
  both cases $z_i in U$ iff $z_i$ is maximal. So we get a filter, because all order relations are
  inside the runs, and its cofacet is the given set.
]

#figure(
  cetz.canvas(length: 0.85cm, {
    import cetz.draw: *
    let ls = (2, 1, 3, 1, 2, 2)
    let z(i) = (1.15 * i, if calc.even(i) { 0 } else { 2 })
    // the filter U: z_0, z_1, z_5, the inner points of the runs 0 and 5, the upper inner point of run 4
    let inU = ((0, 1), (4, 1), (5, 1))
    let zin = (0, 1, 5, 6)
    let cut = ((1, 0), (4, 0)) // (run, index of the cut cover relation from the lower end)
    for e in range(6) {
      let p = z(e)
      let q = z(e + 1)
      let l = ls.at(e)
      // lower end first
      let (lo, hi) = if calc.even(e) { (p, q) } else { (q, p) }
      let pt(s) = (lo.at(0) + s / l * (hi.at(0) - lo.at(0)), lo.at(1) + s / l * (hi.at(1) - lo.at(1)))
      for s in range(l) {
        let isc = cut.contains((e, s))
        line(pt(s), pt(s + 1), stroke: if isc { 1.8pt + accent } else { 0.8pt })
      }
      for s in range(1, l) {
        circle(pt(s), radius: 0.06, fill: if inU.contains((e, s)) { black } else { white }, stroke: 0.6pt)
      }
      content(((p.at(0) + q.at(0)) / 2 + 0.28, 1.0 + (if calc.even(e) { -0.25 } else { 0.25 })), text(size: 7pt, fill: gray.darken(30%))[$#e$])
    }
    for i in (0, 3) {
      circle(z(i), radius: 0.17, stroke: 0.9pt + accent)
    }
    circle(z(6), radius: 0.17, stroke: 0.9pt + accent)
    for i in range(7) {
      let nm = if i == 6 { $z_0$ } else { $z_#i$ }
      vtx(z(i), fill: if zin.contains(i) { black } else { white })
      content(z(i), text(size: 8pt, nm), anchor: if calc.even(i) { "north" } else { "south" },
        padding: if (0, 3, 6).contains(i) { 0.22 } else { 0.12 })
    }
  }),
  caption: [A filter $U$ of the poset $Z(2,1,3,1,2,2)$ of @fig-ord-posets (b), drawn as there; the
    gray numbers are the indices of the runs. The elements of $U$ are black. Here
    $S = {z_0, z_3}$ (circled), the runs $0$, $5$ lie in $U$, the runs $2$, $3$ are disjoint from
    $U$, and the runs $1$, $4$ are cut at the red cover relations; these two cover relations and the
    facets of $z_0$, $z_3$ form the cofacet of $vb(1)_U$.],
) <fig-ord-cofacet>

For $Pi_0$ the sets @eq-ord-cofacets are: $4$ sets of size $4$ with $S = emptyset$; the $9$ sets
with $abs(S) = 1$, of size $3$; and ${z_0, z_2}$, ${z_1, z_3}$. This gives the $15$ vertices of
$OO(Pi_0)$. In general the number of vertices is $sum_S product_e ell_e$, where the product is over
the runs that contain no element of $S$.

For a cycle poset the facet Gale diagram of @lem-ord-diagram satisfies the hypothesis of
@lem-ord-series at every facet, also after vectors have been repeated:

#lemma(name: "connectedness")[
  Let $k >= 2$, and let $vb(g)$ be a family of vectors in $V$ that consists of the vectors $vb(epsilon)_e$,
  $e in bb(Z) \/ 2k$, and $vb(epsilon)_(i-1) + vb(epsilon)_i$, $i in bb(Z) \/ 2k$, each of them at least
  once. Delete one vector of the family. Then the remaining vectors are non-zero, they span $V$,
  and any two of them can be joined by a sequence of minimal linearly dependent subsets in which
  consecutive subsets intersect.
] <lem-ord-connected>

#proof[
  Any $2k - 1$ of the vectors $vb(epsilon)_e$ form a basis of $V$, and $2k - 1 >= 3$; so all vectors
  of the family are non-zero, and after the deletion at least $2k - 1$ different $vb(epsilon)_e$
  remain, which span. Equal vectors form a minimal dependent set of size $2$, so it suffices to
  join the different vectors that remain. Suppose first that all $vb(epsilon)_e$ remain. They form a
  minimal dependent set, and a vector $vb(epsilon)_(i-1) + vb(epsilon)_i$ forms one with $vb(epsilon)_(i-1)$
  and $vb(epsilon)_i$. Now suppose that $vb(epsilon)_e$ does not remain. For $j != e, e + 1$ the set
  ${vb(epsilon)_(j-1), vb(epsilon)_j, vb(epsilon)_(j-1) + vb(epsilon)_j}$ remains and is minimal dependent; for
  $j = e + 2, ..., e - 1$ the pairs ${j - 1, j}$ chain together all indices other than $e$. For
  $i = e$ and $i = e + 1$ the vector $vb(epsilon)_(i-1) + vb(epsilon)_i = -sum_(f != i-1, i) vb(epsilon)_f$
  forms a minimal dependent set with the $2k - 2 >= 2$ vectors $vb(epsilon)_f$, $f != i - 1, i$, none
  of which is $vb(epsilon)_e$.
]

#proof(title: [Proof of @thm-ord])[
  _The crown._ Let first $Z$ be the crown with $2k$ elements. Every run $e$ has one cover
  relation $c_e$, and $m = 4k$. Let $vb(g)'$ be a spanning family of $m$ vectors in a real vector
  space of dimension $2k - 1$, indexed by the facets of $OO(Z)$, in which all sets
  @eq-ord-cofacets are positive circuits. We show that $vb(g)'$ equals the diagram $vb(g)$ of
  @lem-ord-diagram up to a linear isomorphism and positive factors.

  _(a) The frame._ The set ${c_e : e in bb(Z) \/ 2k}$ is of the form @eq-ord-cofacets with
  $S = emptyset$. It is a positive circuit with $2k$ elements, so it has rank $2k - 1$. After
  multiplying the vectors $vb(g)'(c_e)$ by the positive coefficients of the dependency they add up to
  $vb(0)$, and a linear isomorphism onto $V$ takes $vb(g)'(c_e)$ to $vb(epsilon)_e$ for all $e$. We replace $vb(g)'$ by its image under these
  rescalings and this isomorphism, which have the same positive circuits.

  _(b) The extremal elements._ Fix $i$. The set @eq-ord-cofacets for $S = {z_i}$ gives
  $ vb(g)'(z_i) = - sum_(e != i-1, i) a_e vb(epsilon)_e quad "with all" a_e > 0, $
  and the $a_e$ are unique, since the $2k - 2$ vectors $vb(epsilon)_e$ in the sum are linearly
  independent. Let $j in.not {i-1, i, i+1}$. Then $z_j$ is not adjacent to $z_i$, and the set
  @eq-ord-cofacets for $S = {z_i, z_j}$ gives a relation
  $ vb(g)'(z_i) + alpha thin vb(g)'(z_j) + sum_(e in.not {i-1, i, j-1, j}) beta_e vb(epsilon)_e = vb(0), quad alpha > 0, beta_e > 0. $
  Write all three terms in the $vb(epsilon)_e$. The resulting coefficient vector in $bb(R)^(2k)$ is a
  multiple of $(1, ..., 1)$. By the first part of (b) applied to $z_j$, the vector $vb(g)'(z_j)$ has no
  component at $vb(epsilon)_(j-1)$ and $vb(epsilon)_j$, and neither has the sum; so the coordinates $j - 1$
  and $j$ of the coefficient vector are $-a_(j-1)$ and $-a_j$; note that $j - 1, j in.not {i - 1, i}$. Hence $a_(j-1) = a_j$ for
  $j = i + 2, ..., i - 2$. The pairs ${j - 1, j}$ for these $j$ are
  ${i+1, i+2}, ..., {i-3, i-2}$; they chain together all runs other than $i - 1$ and $i$. (For
  $k = 2$ there is only $j = i + 2$, and the pair consists of the two other runs.) So all $a_e$
  are equal to some $a > 0$, and
  $ vb(g)'(z_i) = -a sum_(e != i-1, i) vb(epsilon)_e = a (vb(epsilon)_(i-1) + vb(epsilon)_i). $

  By (a) and (b) the crown is Gale-rigid.

  _(c) Subdividing._ Every cycle poset $Z(ell)$ arises from the crown with the same $k$ by
  subdividing cover relations, $ell_e - 1$ times in the run $e$, and every poset on the way is
  a cycle poset. By @lem-ord-diagram the facet Gale diagram of each of them consists of the
  vectors $vb(epsilon)_e$ and $vb(epsilon)_(i-1) + vb(epsilon)_i$, each at least once, so by
  @lem-ord-connected the hypothesis of @lem-ord-series holds for every edge. By induction on
  the number of elements all cycle posets are Gale-rigid, and their order polytopes are
  projectively unique by @prop-ord-rigid.
]

#remark[
  (1) For the crown the proof uses only vertices with $abs(S) <= 2$.

  (2) For $k = 1$, a poset whose Hasse diagram is a cycle consists of two chains between a minimum
  and a maximum, each with at least one further element. It has width $2$, and its order polytope is a
  two-fold pyramid over a product of two simplices. It is Gale-rigid, hence projectively unique:
  there are $m = d + 2$ facets, and as in @lem-ord-diagram a facet Gale diagram in $bb(R)^1$ is given
  by $1$ for the cover relations of one chain, $-1$ for those of the other and $0$ for the two extremal
  facets. The cofacets are the two sets that consist of one extremal facet, and all pairs of cover
  relations from different chains. If these sets are positive circuits of a family of numbers, then the
  numbers of the extremal facets are $0$, and those of two cover relations from different chains
  are non-zero and have opposite signs. So the family is the diagram above up to a factor $plus.minus 1$
  and positive factors.
]
