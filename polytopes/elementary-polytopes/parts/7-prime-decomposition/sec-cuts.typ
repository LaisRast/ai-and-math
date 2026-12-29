#import "notation.typ": *
#import "fig-cut.typ": fig-cut
#let aff = math.op("aff")

== Cuts by a tetrahedron <p7-sec-cuts>

A connected sum is cut along a tetrahedron whose four triangles are $2$-faces. Dropping the
condition on the triangles gives a property of flip classes and a partial answer to
@p7-q-unique. We identify a face with its set of vertices where this is convenient, as in
@p1-thm-elem-move, and use that $g_2 >= 0$ for every $4$-polytope, by a theorem of Kalai
[Kal87] (@p1-thm-rigid).

Sections, their pieces $Q_1$, $Q_2$ and the number $m$ of their triangles that are not $2$-faces were
defined in @p2-sec-cuts-known for all $4$-polytopes. By @p2-prop-cut, for a section of $cal(P)$ with the pieces $cal(Q)_1$, $cal(Q)_2$,
$ g_2(cal(P)) = g_2(cal(Q)_1) + g_2(cal(Q)_2), quad
  (f_0 + f_3)(cal(P)) = (f_0 + f_3)(cal(Q)_1) + (f_0 + f_3)(cal(Q)_2) - 6 - m , $ <p7-eq-cut>
and the sections with $m = 0$ are the splittings of $cal(P)$ as a connected sum.

We call a section _essential_ if both pieces have $g_2 >= 1$. Then no piece is a simplex,
and by @p7-eq-cut a type with $g_2 <= 1$ has no essential section.

#proposition[
  + If $cal(P)'$ is obtained from $cal(P)$ by a removal move of type I or II, with any $q$,
    then $cal(P)'$ has an essential section if and only if $cal(P)$ has one.
  + The polar type $cal(P)^*$ has an essential section if and only if $cal(P)$ has one.
  + Let $cal(P)$ or $cal(P)^*$ be a connected sum along a tetrahedron, and let $cal(Q)_1$,
    $cal(Q)_2$ be the two types by which a reducing step replaces $cal(P)$. If both have
    $g_2 >= 1$, then $cal(P)$ has an essential section. If $g_2(cal(Q)_2) = 0$, then $cal(P)$
    has an essential section if and only if $cal(Q)_1$ has one.
  + Either all members of a flip class have an essential section or none has one. If $cal(P)$
    reduces to the prime classes $frak(C)_1, ..., frak(C)_r$, then $cal(P)$ has an essential
    section if and only if $r >= 2$, or $r = 1$ and the members of $frak(C)_1$ have essential
    sections.
] <p7-prop-cut-invariant>

#proof[
  _Moves of type_ I. Let $v$, $F_i$, $n_i$, $P'$ and $T = {n_1, ..., n_4}$ be as in
  @p1-thm-elem-move. The facets of $P'$ other than $T$ lie in facets of $P$, and the vertex $v$ of $P$
  does not lie in $P'$; so the affine function of the facet $T$ of $P'$ is negative at $v$.

  (a) _The set $T$ is a section of $P$ with the pieces $P'$ and $conv(T union {v})$, a
  simplex._ This is @p2-lem-inverse (2).

  (b) _The sections of $P'$ are the sections $Sigma != T$ of $P$ with $v in.not Sigma$, and
  the pieces at $Sigma$ of $P$ and of $P'$ have the same two values of $g_2$._ Let $Sigma$ be
  such a section of $P$. A triple of $Sigma$ lies in a facet $G$ of $P$, and $G without {v}$
  lies in a facet of $P'$, namely in $T$ if $G$ is a tetrahedron through $v$. The facets of
  $P'$ are $T$ and subsets of facets of $P$, so none contains $Sigma$. Conversely let $Sigma$
  be a section of $P'$. A triple of $Sigma$ lies in a facet of $P'$ other than $T$, since a
  triangle of $T$ lies in a second facet, and so in a facet of $P$. A facet $G$ of $P$ that
  contains $Sigma$ would give a facet of $P'$ that contains $G without {v}$. And
  $Sigma != T$, a facet of $P'$. Now let $Q_1$ be the piece of $P$ at $Sigma$ that contains
  $v$, and $Q_2$ the other. By @p2-prop-cut (2) the facets of $Q_1$ through $v$ are the four
  $F_i inter Q_1$, so $v$ is simple in $Q_1$. If $Q_1$ were a simplex, the vertices of
  $Sigma$ would be the neighbours of $v$ in $Q_1$, hence in $P$, and $Sigma = T$. So
  @p1-thm-elem-move applies: the convex hull $Q'_1$ of the vertices of $Q_1$ other than $v$ has
  $g_2(cal(Q)'_1) = g_2(cal(Q)_1)$. By @p2-prop-cut (2) the pieces of $P'$ at $Sigma$ are
  $Q'_1$ and $Q_2$.

  (c) _If $P$ has an essential section $Sigma$ with $v in Sigma$, it has one that does not
  contain $v$._ Let $Sigma = {v, u_1, u_2, u_3}$. The triple $Sigma without {u_i}$ lies in a
  facet through $v$, and a facet that contains two of these triples contains $Sigma$; so we
  may number the facets through $v$ such that $Sigma without {u_i} subset F_i$ for $i <= 3$.
  Let $v$ be the origin, $vb(d)_i$ the position of $n_i$ and $vb(r)_i$ that of $u_i$, and
  $phi$ a linear form with the kernel $aff Sigma$. The cone of $P$ at $v$ is spanned by the
  linearly independent vectors $vb(d)_1, ..., vb(d)_4$, and $F_i$ spans its facet without
  $vb(d)_i$. As $u_i$ lies in the two facets $F_j$ with $j <= 3$, $j != i$, we have
  $vb(r)_i = alpha_i vb(d)_i + beta_i vb(d)_4$ with $alpha_i, beta_i >= 0$.
  We claim that $phi(vb(d)_4) != 0$. Otherwise $n_4 in P inter aff Sigma = conv Sigma$, so
  $n_4 = u_i$ for some $i$. For $j <= 3$, $j != i$ we have $alpha_j > 0$: otherwise $u_j$ would
  lie on the ray from $v$ through $n_4$, which meets $P$ in the edge from $v$ to $n_4$, and
  $u_j$ is neither $v$ nor $n_4 = u_i$. So $0 = phi(vb(r)_j) = alpha_j phi(vb(d)_j)$ gives
  $n_j in Sigma$, and $n_j = u_j$, because the other vertices of $Sigma$ lie in $F_j$. Then
  $Sigma$ consists of $v$ and the three $n_l$ with $l != i$, which lie in $F_i$; a
  contradiction. So let $phi(vb(d)_4) > 0$, and let $Q_1$ be the piece with $phi >= 0$. From
  $0 = phi(vb(r)_i) = alpha_i phi(vb(d)_i) + beta_i phi(vb(d)_4)$ we get $alpha_i > 0$, since
  otherwise $beta_i = 0$ and $u_i = v$. Hence
  $ sum_(i <= 4) xi_i vb(d)_i = sum_(i <= 3) (xi_i \/ alpha_i) vb(r)_i + eta vb(d)_4
    quad "with" quad eta = xi_4 - sum_(i <= 3) xi_i beta_i \/ alpha_i , $
  and $phi$ has the value $eta phi(vb(d)_4)$ on this vector. So the cone of $Q_1$ at $v$,
  the part with $phi >= 0$ of the cone of $P$, is spanned by the linearly independent vectors
  $vb(r)_1, vb(r)_2, vb(r)_3, vb(d)_4$: the vertex $v$ is simple in $Q_1$, with the neighbours
  $u_1, u_2, u_3$ along edges of $conv Sigma$ and $n_4$ along an edge of $P$. As $Q_1$ is not
  a simplex, @p1-thm-elem-move applies: the convex hull $Q'_1$ of the other vertices of $Q_1$ has the
  facet $Sigma_1 = {n_4, u_1, u_2, u_3}$ and $g_2(cal(Q)'_1) = g_2(cal(Q)_1)$, and the affine
  function $phi_1$ of this facet is negative at $v$.
  The set $Sigma_1$ is a section of $P$: the triple ${u_1, u_2, u_3}$ lies in a facet since
  $Sigma$ is a section, $Sigma_1 without {u_i} subset F_i$ for $i <= 3$, and the affine
  function of a facet of $P$ that contains $Sigma_1$ would be non-negative on $Q'_1$, hence a
  positive multiple of $phi_1$, which is negative at $v$. By @p2-prop-cut (1) the hyperplane
  $aff Sigma_1$ meets $Q_2$ in a subset of
  $conv Sigma_1 inter {phi <= 0} = conv {u_1, u_2, u_3}$, which lies in $aff Sigma$ and so
  contains no interior point of $Q_2$. Hence $phi_1 <= 0$ on $Q_2$, because $phi_1 (v) < 0$.
  So the vertices of $P$ with $phi_1 >= 0$ are the vertices of $Q_1$ other than $v$, and by
  @p2-prop-cut (2) one piece of $P$ at $Sigma_1$ is $Q'_1$. By @p7-eq-cut for $Sigma$ and for
  $Sigma_1$ the other piece has $g_2 = g_2(cal(P)) - g_2(cal(Q)_1) = g_2(cal(Q)_2)$.

  By (a), (b) and (c), $P$ has an essential section if and only if $P'$ has one.

  _Polarity._ We identify a vertex of $P^*$ with the corresponding facet of $P$, and a facet
  of $P^*$ with a vertex of $P$. Let $Sigma^* = {G_1, ..., G_4}$ be a section of $cal(P)^*$
  whose pieces $Q_1$, $Q_2$ in a realization $P^*$ are not simplices. Choose the origin in
  the interior of $Q_1$ and let $P subset N$ be the polar polytopes of $P^* supset Q_1$. By
  @p2-prop-cut (2) the vertices of $N$ are vertices of $P$ and one vertex $v$, which corresponds
  to the facet $conv Sigma^*$ of $Q_1$; the facets of $N$ that do not contain $v$ are facets
  of $P$, and the four facets through $v$ lie in the hyperplanes of the $G_i$. So $v$
  is simple in $N$, and $N$ is not a simplex. Let
  $n_i$ be the neighbour of $v$ in $N$ outside the hyperplane of $G_i$, and
  $Lambda = {n_1, ..., n_4}$. By @p1-thm-elem-move and (a) for $N$ and $v$, the convex hull $N'$ of
  the vertices of $N$ other than $v$ is $N inter {psi >= 0}$ for the affine function
  $psi$ of its facet $Lambda$, and $g_2(cal(N)') = g_2(cal(N)) = g_2(cal(Q)_1)$. The triple
  $Lambda without {n_i}$ lies in $G_i$. Suppose that $Lambda$ lies in a facet $G$ of $P$.
  The facets $n_i inter Q_1$ of $Q_1$ are the four neighbours of its facet $conv Sigma^*$,
  and the vertex $G$ of $P^*$ lies in the four facets $n_i$. If $G = G_i$, then $n_i$ contains
  $Sigma^*$. If $G$ is on side $1$, the hyperplanes of $conv Sigma^*$ and of its
  four neighbours bound the simplex on $Sigma^*$ and $G$, and $Q_1$ is this simplex. If $G$
  is on side $2$, the four $n_i$ are cut facets of $P^*$, the $n_i inter Q_2$ are
  the neighbours of $conv Sigma^*$ in $Q_2$ by @p2-prop-cut (3), and $Q_2$ is a simplex. All three cases are
  impossible, so $Lambda$ is a section of $P$. As
  $P inter {psi >= 0} subset N inter {psi >= 0} = N' subset P$, one of its pieces is $N'$,
  with $g_2 = g_2(cal(Q)_1)$, and the other has $g_2 = g_2(cal(Q)_2)$ by @p7-eq-cut. So an
  essential section of $cal(P)^*$ gives one of $cal(P)$, and conversely. A move of type II
  is a move of type I on the polar type, followed by polarity; so (1) for moves of type II
  follows from (2) and from (1) for moves of type I.

  _Sums._ By (2) we may assume that $P$ itself is a connected sum of $Q_1$ and $Q_2$, along a
  section $Sigma_0$ with $m = 0$. If both summands have $g_2 >= 1$, then $Sigma_0$ is
  essential. Let $g_2(cal(Q)_2) = 0$, so that $Sigma_0$ is not essential. By @p2-prop-cut (3) no facet of $P$ has vertices on both
  sides of $aff Sigma_0$. Let $Sigma != Sigma_0$ be a section of $P$. Any two of its vertices
  lie in a common facet, so $Sigma$ consists of vertices of one summand $Q_k$; let $Q_j$ be
  the other. Then $Sigma$ is a section of $Q_k$: a triple of $Sigma$ lies in a facet $G$ of
  $P$, and $G inter Q_k$ is a facet of $Q_k$ or lies in its facet $conv Sigma_0$; and the
  facets of $Q_k$ are $Sigma_0$ and facets of $P$. Conversely a section $Sigma$ of $Q_1$ is a
  section of $P$. A triple of $Sigma$ lies in a facet of $Q_1$; this is a facet of $P$, or it
  is $conv Sigma_0$, and then the triple is a triangle of $Sigma_0$, a $2$-face of $P$. A
  facet $G$ of $P$ that contains $Sigma$ would give the facet $G inter Q_1$ of $Q_1$, or a
  subset $G inter Q_1$ of its facet $conv Sigma_0$, that contains $Sigma$. And
  $Sigma != Sigma_0$, a facet of $Q_1$. Now let $Sigma != Sigma_0$ again be a section of $P$,
  of vertices of $Q_k$, and let $phi$ be an affine function with the zero set $aff Sigma$. By @p2-prop-cut (1),
  $Q_j inter aff Sigma subset conv Sigma inter conv Sigma_0$, which has dimension at most $2$: if
  $aff Sigma = aff Sigma_0$, then $conv Sigma = conv Sigma_0$ by @p2-prop-cut (1), and
  $Sigma = Sigma_0$. So we may assume $phi >= 0$ on $Q_j$. Then
  $P inter {phi <= 0} = Q_k inter {phi <= 0}$, because $Q_j inter {phi <= 0}$ lies in
  $conv Sigma subset Q_k$. So one piece of $P$ at $Sigma$ is a piece of $Q_k$, and by @p7-eq-cut
  the other has the value of $g_2$ of the other piece of $Q_k$ plus $g_2(cal(Q)_j)$. For
  $k = 2$ both pieces of $Q_2$ have $g_2 = 0$, and $Sigma$ is not essential. For $k = 1$ the
  pieces of $P$ and of $Q_1$ at $Sigma$ have the same two values of $g_2$. So an essential
  section of $P$ is one of $Q_1$; and an essential section of $Q_1$ is a section
  $Sigma != Sigma_0$ of $P$ with $k = 1$, hence essential in $P$.

  (4) Flips are removal moves. The second statement is shown by induction on the number of
  reducing steps. If there is none, then $cal(P)$ is a simplex, which has no section, or a
  member of $frak(C)_1$. If the first step is a removal move, use (1). Let it be a splitting
  into $cal(Q)_1$ and $cal(Q)_2$. The classes of $cal(P)$ are those of $cal(Q)_1$ and of
  $cal(Q)_2$, and their values of $g_2$ add up to $g_2(cal(Q)_1)$ and to $g_2(cal(Q)_2)$ by
  @p7-lem-additive. If both numbers are positive, then $cal(P)$ has an essential section by (3),
  and each $cal(Q)_k$ contributes a class. If $g_2(cal(Q)_2) = 0$, then $cal(Q)_2$ contributes
  no class, since every prime class has $g_2 >= 1$, and the statement follows from (3) and the statement for
  $cal(Q)_1$.
]

Sections are not compatible with polarity in a direct way: the proof of (2) transports only
the pair of values of $g_2$ of the pieces, and only if no piece is a simplex. For example the
polytope 8-672 of [Fir20], a member of $frak(C)_8$, has one section and its polar has nine
(`code/part-7/independent_sections.py`).

#proposition[
  The members of the $19$ classes
  $frak(C)_8$, $frak(C)_(11)$, $frak(C)_(15)$, $frak(C)_(21)$, $frak(C)_(26)$, $frak(C)_(29)$,
  $frak(C)_(30)$, $frak(C)_(36)$, $frak(C)_(37)$, $frak(C)_(38)$, $frak(C)_(40)$,
  $frak(C)_(41)$, $frak(C)_(42)$, $frak(C)_(43)$, $frak(C)_(45)$, $frak(C)_(46)$,
  $frak(C)_(47)$, $frak(C)_(48)$, $frak(C)_(49)$
  of @p7-tab-classes have essential sections, and the members of the other $30$ classes have
  none. So every member of these $19$ prime classes is cut by the hyperplane of four of its
  vertices into two $4$-polytopes with $g_2 = 1$, with $m >= 1$.
] <p7-prop-cut-classes>

This is a computation at one member of each class, which suffices by @p7-prop-cut-invariant (4)
(`code/part-7/gsec.py`, `code/part-7/gsec_reps.py`; repeated with independent code,
`code/part-7/independent_sections.py`); and $m >= 1$ by @p2-prop-cut (4), since the classes are prime.
For the $34$ classes with at most $2000$ members the property was also computed at every
member (`code/part-7/gsec_classes.py`), and for all types of @p7-thm-two it agrees with their reduction
(`code/part-7/gsec_census.py`).

#corollary[
  Let $cal(P)$ be a type that reduces to one of these $30$ classes. Then every family of prime classes to which
  $cal(P)$ reduces consists of one class; it has $g_2 = 2$, and its members have no essential
  section. In particular $cal(P)$
  reduces neither to two prime classes with $g_2 = 1$ nor to one of the $19$ classes of
  @p7-prop-cut-classes.
] <p7-cor-cut-unique>

Indeed $cal(P)$ has no essential section by @p7-prop-cut-invariant (4), which then excludes these
outcomes; and $g_2(cal(P)) = 2$ by @p7-lem-additive. This is a partial answer to @p7-q-unique. It
applies to $43012$ of the $44211$ types of @p7-thm-two, those that reduce to one of the $30$
classes. It does not show that the class is the same for every choice of the
reducing steps. For the $127$ types
that reduce to two members of $DD$ and the $1072$ types that reduce to one of the $19$
classes it excludes only the $30$ classes: we have no proof that such a type cannot reduce to
two classes with $g_2 = 1$ by one sequence of reducing steps and to one of the $19$ classes by
another.

#example[
  The member of $frak(C)_8$ with $f = (8, 24, 28, 12)$, the polytope 8-672 of [Fir20] in
  @p7-fig-flipgraph, has exactly one section. It has $m = 4$ and two vertices on each side, and
  both pieces are simplicial with six vertices and nine facets; so both are the cyclic
  polytope $C_4(6) = (Delta_2 times Delta_2)^*$, a member of $DD$ (@p7-prop-D). So this polytope
  is the union of two copies of $C_4(6)$ along a tetrahedron, and each of the four triangles
  of the tetrahedron lies with its relative interior in the relative interior of a facet with
  five vertices; this facet is a bipyramid over the triangle, the union of one tetrahedral
  facet of each copy (@p2-prop-cut (3)). In @p7-eq-cut this reads
  $20 = 15 + 15 - 6 - 4$; a connected sum of two members of $DD$ has $f_0 + f_3 = 24$. We
  verified the cut with the coordinates of [Fir20] in exact arithmetic
  (`code/part-7/independent_cut_c8.py`). The members of $frak(C)_(11)$, $frak(C)_(15)$ and
  $frak(C)_(21)$ at which @p7-prop-cut-classes was computed, with
  $(f_0, f_3) = (8, 13)$, $(8, 14)$, $(8, 15)$, have one section each and are cut in the same
  way into two copies of $C_4(6)$, with $m = 3, 2, 1$.
  @p7-fig-cut shows the two kinds of cut one dimension lower.
] <p7-ex-cut>

#fig-cut() <p7-fig-cut>

So a prime type can be decomposable under cuts by hyperplanes through vertices. By @p2-prop-cut-c (4)
not only $g_2$ but also $c$ is additive for these cuts, for every $m$: if $Q_1$, $Q_2$ are the pieces of $P$ at a section, then
$ c(P) = c(Q_1) + c(Q_2) . $ <p7-eq-cut-c>
We computed both sides of @p7-eq-cut-c in exact arithmetic at the realizations of [Fir20] and
their polars for all $889$ sections with $m >= 1$ of the $126$ types of @p7-thm-obstructed and of
8-672 and of their polars ($879$ sections with $c(P) = 1$ and $10$ with $c(P) = 0$); they
agree in every case (`code/part-7/cut_corank.py`). Only two of these sections are essential, one of
8-672 and one of its polar; in all others one piece has $g_2 = 0$ and $c = 0$.

#corollary[
  + Let $Sigma$ be a section of a type $cal(P)$ with the pieces $cal(Q)_1$, $cal(Q)_2$. If
    $cal(Q)_1$ and $cal(Q)_2$ are unobstructed at every realization, then so is $cal(P)$.
  + Let $cal(P)$ be a member of one of the $19$ classes of @p7-prop-cut-classes that has at most
    $11$ vertices, and let $Sigma$ be an essential section of $cal(P)$. Then both pieces have
    $g_2 = 1$ and at most nine vertices, and $cal(P)$ is unobstructed at every realization by
    (1) and @p7-cor-one-census.
  + Each of the $19$ classes has a member with at most $11$ vertices. So (2), together with
    @p7-thm-intro-flip, proves again that every member of these $19$ classes is unobstructed at
    every realization, which is part of @p7-thm-everywhere (2).
] <p7-cor-cut-c>

#proof[
  (1) By @p2-prop-cut (2) a realization $P$ of $cal(P)$ is cut at $Sigma$ into realizations of
  $cal(Q)_1$ and $cal(Q)_2$; now use @p7-eq-cut-c. (2) The pieces have $g_2 >= 1$, so both
  have $g_2 = 1$ by @p7-eq-cut, because $g_2(cal(P)) = 2$. Neither piece is a simplex, so each
  has at least six vertices, four of them in $Sigma$; hence there are at least two vertices
  on each side, and each piece has at most $f_0(cal(P)) - 2 <= 9$ vertices. (3) The smallest
  numbers of vertices of the members are listed in @p7-tab-classes; they are $8$, $9$ or $10$
  for $18$ of the classes and $11$ for $frak(C)_(49)$. For each of the $19$ classes the
  computation behind @p7-prop-cut-classes finds an essential section at a member with this
  smallest number of vertices (`code/part-7/gsec_reps.py`), so (2) applies to it without @p7-prop-cut-invariant, and by @p7-thm-intro-flip the values of $c$ that occur at the realizations
  are the same for all members of a flip class.
]

The statement of (3) is contained in @p7-thm-everywhere; the proof is different. It uses no peeling order: besides @p7-eq-cut-c, @p7-thm-intro-flip, @p7-lem-additive and @p7-prop-D
it uses the reduction of the types with $g_2 = 1$ and at most nine vertices to $DD$
(@p7-thm-one-census), the computation of the essential sections (@p7-prop-cut-classes) and the
enumeration of the classes, which are computations with face lattices only. For
$frak(C)_8$, $frak(C)_(11)$, $frak(C)_(15)$ and $frak(C)_(21)$ not even @p7-thm-one-census is
needed: by @p7-ex-cut each of them has a member that is cut into two copies of $C_4(6)$, which is
unobstructed at every realization by @p7-prop-D; for example every realization of 8-672 has
$c = 0 + 0$. The argument passes through one member with few vertices and @p7-thm-intro-flip,
because we do not know that the pieces of a member with more than $11$ vertices have at
most nine vertices or at most nine facets, and for the other types with $g_2 = 1$ we do not
know that $c = 0$ in general (@p7-conj-one would give it). For the $29$ classes other than $EE$ whose members have no
essential section we have no proof of this kind.

If one piece is a simplex, @p7-eq-cut-c says that the other piece has the same $c$ as $P$. An
example is the section $T$ of the neighbours of a simple vertex $v$ of a polytope $P$ that is
not a simplex, with the pieces $P'$ and $conv(T union {v})$ (part (a) of the proof of
@p7-prop-cut-invariant): here @p7-eq-cut-c gives $c(P') = c(P)$, which is the statement of
@p1-thm-elem-move on $c$, proved there by restriction of the stresses.

For @p7-q-unique nothing follows from @p7-eq-cut-c beyond @p7-cor-cut-unique: the pieces depend on
the section, sections are not compatible with polarity, and a cut with $m >= 1$ is not a
reducing step.
