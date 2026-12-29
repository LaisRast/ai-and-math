#import "../preamble.typ": *

= Gale diagrams of the facets <sec-ord-gale>

== Facet Gale diagrams and Gale-rigidity <sec-ord-rigid>

Gale diagrams describe a polytope with few vertices by a configuration of vectors in a
low-dimensional space [Grü03, §5.4], [Zie95, Lect. 6]. We use them for the facets, that is, for
the polar polytope. The order polytope has the origin as a vertex, so its polar is defined only
after a translation; we avoid the translation and work with the forms of the facets.

Let $P subset bb(R)^d$ be a $d$-polytope with facets $F_1, ..., F_m$ and facet forms $H_j$ as in
@sec-faces. The $H_j$ span the dual space of $bb(R)^(d+1)$, so their linear dependencies
$vb(lambda) in bb(R)^m$, $sum_j lambda_j H_j = 0$, form a space of dimension $r = m - d - 1$.

#definition[
  A _facet Gale diagram_ of $P$ is a family $vb(g)_1, ..., vb(g)_m in bb(R)^r$ such that the linear
  dependencies of $H_1, ..., H_m$ are exactly the vectors $(phi(vb(g)_1), ..., phi(vb(g)_m))$ for linear
  forms $phi$ on $bb(R)^r$. The _cofacet_ of a vertex $vb(w)$ of $P$ is the set of all $j$ with
  $vb(w) in.not F_j$. A _positive circuit_ of a family of vectors is a minimal non-empty set of
  indices $S$ such that the vectors with index in $S$ have a linear dependency with positive
  coefficients.
]

A facet Gale diagram spans $bb(R)^r$, it is unique up to a linear isomorphism, and rescaling
$H_j$ by a positive factor rescales $vb(g)_j$ by the inverse factor. The linear dependencies of the
$vb(g)_j$ are exactly the vectors $(H_j (vb(u)))_j$, $vb(u) in bb(R)^(d+1)$. If the origin is in the
interior of $P$, a facet Gale diagram is a Gale diagram of the polar polytope in the sense of
[Zie95, Def. 6.17]. A set $S$ is a positive circuit iff the vectors with index in $S$ have a linear
dependency with positive coefficients and no other dependency up to a factor: from a second
dependency one gets, by subtracting a multiple, a non-negative dependency with smaller support.
The following lemma is the polar form of two classical facts on Gale diagrams
[Zie95, Lect. 6]; we include the short proof.

#lemma[
  Let $vb(g)$ be a facet Gale diagram of $P$.

  (i) The cofacet of every vertex of $P$ is a positive circuit of $vb(g)$.

  (ii) Let $P'$ be combinatorially equivalent to $P$, with facets $F'_j$ corresponding to $F_j$,
  and let $vb(g)'$ be a facet Gale diagram of $P'$. If there are a linear isomorphism $L$ and numbers
  $rho_j > 0$ with $vb(g)'_j = rho_j L vb(g)_j$ for all $j$, then there is a projective transformation,
  admissible for $P$, that maps $P$ onto $P'$ and $F_j$ onto $F'_j$ for all $j$.
] <lem-ord-gale>

#proof[
  (i) Let $vb(w)$ be a vertex. The dependency $(H_j (vb(w), 1))_j$ of the $vb(g)_j$ is non-negative, and
  its support is the cofacet of $vb(w)$. A dependency supported in the cofacet is $(H_j (vb(u)))_j$
  with $H_j (vb(u)) = 0$ for all facets through $vb(w)$. The forms $H_j$ of these facets have rank
  $d$, because $vb(w)$ is a vertex; so $vb(u)$ is a multiple of $(vb(w), 1)$.

  (ii) Let $B$ and $B'$ be the $m times (d+1)$ matrices whose rows are the coefficient vectors
  of the forms $H_j$ of $P$ and $H'_j$ of $P'$, and $Lambda = diag(rho_1, ..., rho_m)$. The dependencies of the
  $H'_j$ are the vectors $(phi(vb(g)'_j))_j = (rho_j thin phi(L vb(g)_j))_j$, so the left kernel of $B'$ is
  $Lambda$ times the left kernel of $B$. Hence the left kernel of $Lambda B'$ contains that of $B$, and
  both matrices have rank $d + 1$; so they have the same column space, and $Lambda B' = B A$ with
  $A in "GL"_(d+1)(bb(R))$. Let $C = {vb(u) : B vb(u) >= vb(0)}$ be the cone over $P times {1}$ and $C'$ the
  cone over $P' times {1}$. Since $Lambda$ is positive, $C' = {vb(u) : B A vb(u) >= vb(0)} = A^(-1) C$. The last
  coordinate is positive on $C' without {vb(0)}$; so the linear map $A^(-1)$ induces a projective
  transformation that is admissible for $P$ and maps $P$ onto $P'$. It maps the face of $C$ on
  which $H_j$ vanishes to the face of $C'$ on which $H'_j$ vanishes, hence also every vertex of
  $P$ to the corresponding vertex of $P'$.
]

Positivity of the factors $rho_j$ is needed in (ii): a negative factor would reverse an inequality.

#definition[
  A poset $Pi$ with $d$ elements, whose order polytope has $m$ facets, is _Gale-rigid_ if every
  spanning family of vectors $vb(g)'_1, ..., vb(g)'_m$ in $bb(R)^(m-d-1)$ in which the cofacets of all
  vertices of $OO(Pi)$ are positive circuits is of the form $vb(g)'_j = rho_j L vb(g)_j$, where $vb(g)$ is a
  facet Gale diagram of $OO(Pi)$, $L$ is a linear isomorphism and $rho_j > 0$.
]

#proposition[
  If $Pi$ is Gale-rigid, then $OO(Pi)$ is projectively unique in the sense of @sec-faces.
] <prop-ord-rigid>

#proof[
  Let $P'$ be a realization of the labelled type of $OO(Pi)$. The facet Gale diagram of $P'$ is spanning, and by @lem-ord-gale (i) the cofacets of its vertices are
positive circuits in it; so by Gale-rigidity it has the form $rho_j L vb(g)_j$, and @lem-ord-gale (ii) gives
an admissible projective transformation that maps every vertex of $OO(Pi)$ to the
corresponding vertex of $P'$. For two realizations $P$, $P'$, compose such a map onto $P'$ with
the inverse of one onto $P$; the composite is admissible for $P$, since it maps the cone over
$P times {1}$ onto the cone over $P' times {1}$.
]

All posets for which we prove projective uniqueness in this text without a computer are
Gale-rigid, and so are the $25$ posets with $7$ elements of @prop-ord-census (see @sec-ord-census). We do not
know whether this is necessary.

#question[
  Is every poset with a projectively unique order polytope Gale-rigid? We do not know this even
  for posets of width $2$.
] <q-ord-rigid>

== Subdividing a cover relation <sec-ord-subdiv>

For a poset $Pi$ let $hat(Pi) = Pi union {hat(0), hat(1)}$, with a new minimum $hat(0)$ and a
new maximum $hat(1)$. By @eq-ord-facets the facets of $OO(Pi)$ correspond to the edges of the
Hasse diagram of $hat(Pi)$: with $t_(hat(0)) = 0$ and $t_(hat(1)) = 1$, the facet of the edge
$x cov y$ is $t_x <= t_y$, and the vertex $vb(1)_U$ _misses_ it (does not lie on it) iff $x in.not U union {hat(1)}$ and
$y in U union {hat(1)}$. _Subdividing_ the edge $x cov y$ means adding a new element $z$ with
$x < z < y$ and the relations that follow by transitivity; if $x = hat(0)$, this puts a new
minimal element below $y$, and if $y = hat(1)$, a new maximal element above $x$.

In the terminology of [BGT22, Def. 4.4] this is _splitting_ a cover relation or an extremal
element, and the order polytope of the new poset is the _facet wedge_ of $OO(Pi)$ at the facet of
the edge [BGT22, Prop. 4.6]. McMullen proved that the dual operation, the vertex split, preserves
projective uniqueness if the polytope is not a vertex sum of two polytopes at the vertex that is
split; we quote this theorem of [Mc76] from [BGT22, Thm 2.6 (3)]. The next lemma is a statement of this kind for
Gale-rigidity, with a condition on the facet Gale diagram; we have not compared this condition with
the one of McMullen. We use it in @sec-ord-proof to pass from crowns to all cycle posets, and in
@sec-ord-series to attach chains.

#lemma(name: "series extension")[
  Let $Pi$ be Gale-rigid with facet Gale diagram $vb(g)$, and let $gamma$ be an edge of the Hasse diagram
  of $hat(Pi)$ such that the vectors $vb(g)_j$, $j != gamma$, are non-zero, span, and any two of them can
  be joined by a sequence of minimal linearly dependent subsets of ${vb(g)_j : j != gamma}$ in which
  consecutive subsets intersect. Then the poset $Pi_gamma$ obtained by subdividing $gamma$ is Gale-rigid,
  and its facet Gale diagram is $vb(g)$ with the vector $vb(g)_gamma$ repeated. In particular $OO(Pi_gamma)$ is
  projectively unique.
] <lem-ord-series>

#proof[
  Let $gamma = (x cov y)$, and let $gamma_1 = (x cov z)$, $gamma_2 = (z cov y)$ be the new edges. A filter of
  $Pi_gamma$ is a filter $U$ of $Pi$ together with a decision about $z$. If $U$ does not miss $gamma$, the
  decision is forced, and the cofacet is that of $U$. If $U$ misses $gamma$, both decisions are
  possible, and the cofacet is that of $U$ with $gamma$ replaced by $gamma_1$ (if $z$ is in the filter) or
  by $gamma_2$ (if not). The number $m - d - 1$ is the same for $Pi$ and $Pi_gamma$.

  Let $vb(g)'$ be a spanning family in which these cofacets are positive circuits. Delete $vb(g)'_(gamma_2)$.
  The rest still spans, because $gamma_2$ lies in a positive circuit (some filter misses $gamma$: the
  filter generated by $y$, or $emptyset$ if $y = hat(1)$), and with $gamma_1$ in the role of $gamma$ all
  cofacets of $OO(Pi)$ are positive circuits in it. Since $Pi$ is Gale-rigid, $vb(g)'_j = rho_j L_1 vb(g)_j$
  for $j != gamma$ and $vb(g)'_(gamma_1) = rho_gamma L_1 vb(g)_gamma$. In the same way $vb(g)'_j = rho'_j L_2 vb(g)_j$ for $j != gamma$ and
  $vb(g)'_(gamma_2) = rho'_gamma L_2 vb(g)_gamma$. So every $vb(g)_j$ with $j != gamma$ is an eigenvector of $L_2^(-1) L_1$ with
  the positive eigenvalue $rho'_j \/ rho_j$. Vectors of a minimal linearly dependent set have the same
  eigenvalue, because the dependency is unique. By the hypothesis all eigenvalues are equal to
  one number $theta > 0$, and $L_1 = theta L_2$ since the $vb(g)_j$ span. Hence
  $vb(g)'_(gamma_2) = (rho'_gamma \/ theta) thin L_1 vb(g)_gamma$, and $vb(g)'$ is $vb(g)$ with $vb(g)_gamma$ repeated, up to $L_1$ and
  positive factors. The facet Gale diagram of $OO(Pi_gamma)$ is itself such a family $vb(g)'$, by
  @lem-ord-gale (i).
]
