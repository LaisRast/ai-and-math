#import "notation.typ": *

= Bounds for the number of stresses <p1-sec-bounds>

@p1-thm-intro-bound and @p1-thm-inj bound the number of stresses from above by a multiple of $g_2$. We collect what we
know in the other direction. For $d = 4$ the best constant $C$ with $c <= C g_2$ for all
realizations satisfies $12\/13 <= C <= 9$; the lower bound uses a result announced in [Zie04], and
$4\/5 <= C$ follows from [JZ00].

A lower bound comes from counting. If the $4$-polytope $P$ is not a pyramid, then
$c(vb(x)) >= 24 - NG(cal(P))$ by @p1-eq-maxwell, and with @p1-eq-elem-ngg2
$ c(vb(x)) >= g_2(cal(P)) + 14 - (f_0 + f_3) quad "at every realization" vb(x). $ <p1-eq-elem-count>
Let $kappa(cal(P)) = (f_(0 3) - 20) \/ (f_0 + f_3 - 10)$ be the _complexity_ of a $4$-polytope other
than the simplex [Zie04, §1]. Then @p1-eq-elem-g2four reads $g_2 = (kappa - 3)(f_0 + f_3 - 10)$, and
for a polytope that is not a pyramid @p1-eq-elem-count reads
$ c >= (kappa - 4)(f_0 + f_3 - 10) + 4 quad "at every realization". $
A $4$-polytope with $g_2 >= 1$ is not a pyramid (@p1-ex-elem), so
$c >= (kappa - 4) \/ (kappa - 3) dot g_2$ at every realization of such a polytope.
For instance, for every $r >= 4$ there is a neighbourly cubical $4$-polytope with the graph of
the $r$-cube [JZ00]. It has $f_0 = 2^r$, $f_1 = r 2^(r-1)$, and, since its facets are cubes,
$f_2 = 3 f_3$ and $f_(0 3) = 8 f_3$; Euler's relation gives $f_3 = (r-2) 2^(r-2)$. By @p1-eq-elem-g2four and @p1-eq-elem-count
$ g_2 = (5r - 22) 2^(r-2) + 10, quad c >= 4(r - 6) 2^(r-2) + 24 quad "at every realization". $
For $r = 9$ this is $g_2 = 2954$ and $c >= 1560 > g_2 \/ 2$. The complexity of these polytopes
tends to $8$ as $r -> oo$, so $C >= 4\/5$. The projected products of polygons of Ziegler have
complexity arbitrarily close to $16$ [Zie04, Cor. 5.2]. That article is an announcement; the construction is
carried out in [SZ10, §4], and the flag vector is computed in [Zie04, Prop. 5.1]. This gives
$C >= 12\/13$.

For $d = 4$ there is a second source of stresses: $2$-faces in a hyperplane. A _prism tube_ of a $4$-polytope consists of three
quadrilateral $2$-faces with vertices $vb(A)_r, vb(A)_(r+1), vb(B)_(r+1), vb(B)_r$, $r in bb(Z) \/ 3$, that are
not contained in a common facet (@p1-fig-prism). For example, the three quadrilaterals of a
triangular prism $Q$ form a prism tube of $bipyr(Q)$: each of them lies in the two pyramids over
it with the two apexes, and in no other facet.

#figure(
  cetz.canvas(length: 0.85cm, {
    import cetz.draw: *
    let pr(p) = (p.at(0) + 0.35 * p.at(1), p.at(2) + 0.5 * p.at(1))
    let e(r) = (calc.cos((70 + 120 * r) * 1deg), calc.sin((70 + 120 * r) * 1deg))
    let A = range(3).map(r => pr((2 * e(r).at(0), 2 * e(r).at(1), -1)))
    let B = range(3).map(r => pr((e(r).at(0), e(r).at(1), 1.5)))
    let apex = pr((0, 0, 4))
    let hid = (dash: "dashed", thickness: 0.6pt)
    let aux = (paint: gray, thickness: 0.5pt, dash: "dotted")
    for r in range(3) { line(B.at(r), apex, stroke: aux) }
    circle(apex, radius: 0.04, fill: gray, stroke: none)
    line(A.at(0), A.at(1), stroke: hid)
    line(A.at(1), A.at(2), stroke: 0.8pt)
    line(A.at(2), A.at(0), stroke: 0.8pt)
    for r in range(3) { line(A.at(r), B.at(r), stroke: 0.8pt) }
    line(..B, close: true, stroke: 0.8pt)
    vtx(A.at(0), name: $vb(A)_1$, anchor: "west")
    vtx(A.at(1), name: $vb(A)_2$, anchor: "north-east")
    vtx(A.at(2), name: $vb(A)_3$, anchor: "north")
    vtx(B.at(0), name: $vb(B)_1$, anchor: "south-west")
    vtx(B.at(1), name: $vb(B)_2$, anchor: "east")
    vtx(B.at(2), name: $vb(B)_3$, anchor: "west")
  }),
  caption: [The six vertices of a prism tube, here of the bipyramid over a triangular prism.
    In every realization the lines $vb(A)_r vb(B)_r$ (dotted) meet in one point or are parallel,
    because any two of them lie in the plane of a quadrilateral $2$-face.],
) <p1-fig-prism>

#proposition(name: "stresses from a hyperplane")[
  Let $E$ be a hyperplane that is not a facet hyperplane of the $4$-polytope $P$, and let
  $cal(G)$ be a set of $2$-faces of $P$ contained in $E$. Suppose that there are linear
  dependencies $alpha^G$ of the vectors $vb(V)_i$, $i in G$, for $G in cal(G)$, not all zero,
  with $sum_(G in cal(G)) alpha^G = 0$ as functions on the vertices of $P$. Then
  $c(P) >= 1$ and $g_2(cal(P)) >= 1$ (in fact $g_2(cal(P)) >= 2$, @p1-prop-two). In particular a
  $4$-polytope with a prism tube has a non-zero stress at every realization. Moreover, for every $3$-polytope $Q$,
  $ c(bipyr(Q)) >= f_0(Q) - f_2(Q) quad "and" quad c(Q times Delta_1) >= f_2(Q) - f_0(Q) . $
] <p1-prop-elem-tube>

#proof[
  Let $H_E$ be a linear form on $bb(R)^5$ whose kernel is spanned by the vectors of $E$.
  Each $G in cal(G)$ lies in exactly two facets $F, F'$, and by @p1-lem-elem-normal
  $H_E = sigma H_F + sigma' H_(F')$ with $sigma, sigma' != 0$, since $H_E$ is not a multiple
  of a facet form. A facet contains at most one $G in cal(G)$, since two $2$-faces of a facet
  span its hyperplane, which would then be $E$. Put $omega_(i F) = sigma alpha^G_i$ and $omega_(i F') = sigma' alpha^G_i$
  for $i in G$, and $omega_(i j) = 0$ for all other incidences. The facet conditions hold
  because $alpha^G$ is a dependency, and at a vertex $i$,
  $sum_j omega_(i j) H_j = (sum_G alpha^G_i) H_E = 0$. So $omega$ is a non-zero stress, and
  $g_2 >= 1$ by @p1-thm-intro-bound.

  For a prism tube, any two of the lines $vb(A)_r vb(B)_r$ lie in the plane of a quadrilateral. The
  three lines do not lie in one plane, since the three quadrilaterals are different
  $2$-faces; so they are concurrent or parallel, and the six points span a hyperplane $E$.
  It is not a facet hyperplane, since the quadrilaterals do not lie in a common facet. The
  six homogeneous vectors span a $4$-dimensional space and have two independent
  dependencies, while each of the three quadrilaterals has one; so a non-trivial
  combination of the three vanishes, and the first part applies with $cal(G)$ the three
  quadrilaterals.

  Let $P = bipyr(Q)$, let $E$ be the hyperplane of $Q$, and let $cal(G)$ be the set of all
  $2$-faces of $Q$. The hyperplane $E$ is not a facet hyperplane, and every $G in cal(G)$ is a
  $2$-face of $P$. For a face $G$ of $Q$ let $D_G$ be the space of linear dependencies of the
  vectors $vb(V)_i$, $i in G$; so $dim D_G = f_0(G) - 3$ for $G in cal(G)$ and
  $dim D_Q = f_0(Q) - 4$. The sum $(alpha^G)_G |-> sum_G alpha^G$ is a linear map
  $plus.o.big_(G in cal(G)) D_G -> D_Q$, and by Euler's relation its kernel has dimension at least
  $ sum_(G in cal(G)) (f_0(G) - 3) - (f_0(Q) - 4) = 2 f_1(Q) - 3 f_2(Q) - f_0(Q) + 4 = f_0(Q) - f_2(Q) . $
  The construction of the first paragraph, with fixed forms, assigns to every element of this
  kernel a stress $omega$ of $P$. This assignment is linear, and it is injective because
  $sigma != 0$ and a facet contains at most one $G$. For the prism, $vb(0)$ can be chosen such
  that the polar of $Q times Delta_1$ is a bipyramid over the polar $Q^*$ of $Q$, and
  $f_0(Q^*) = f_2(Q)$, $f_2(Q^*) = f_0(Q)$; the number of stresses is the same by @p1-lem-inv-pre.
]

In dimension $d >= 5$ there is a further source of stresses.

#proposition(name: "product stresses")[
  Let $F$ be a proper face of a $d$-polytope $P$, and let $m_F$ be the number of facets that
  contain $F$. Let $alpha$ be a linear dependency of the vectors $vb(V)_i$, $i in F$, and $beta$ a
  linear dependency of the forms $H_j$, $F_j supset.eq F$. Then
  $omega_(i j) = alpha_i beta_j$ is a stress. Hence at every realization
  $ c(P) >= g_1(cal(F)) dot (m_F - d + dim F). $
  The second factor is $g_1$ of the polar of the quotient $P \/ F$. It vanishes iff $P \/ F$ is
  a simplex, and it equals $g_1(cal(P) \/ cal(F))$ if $dim F >= d - 3$.
] <p1-prop-elem-product>

#proof[
  $omega$ is supported on incidences, because $i in F subset.eq F_j$. The vertex condition at
  $i$ is $alpha_i sum_j beta_j H_j = 0$, the facet condition at $j$ is
  $beta_j sum_i alpha_i vb(V)_i = 0$. The dependencies $alpha$ form a space of dimension
  $f_0(F) - (dim F + 1) = g_1(cal(F))$. By @p1-lem-elem-normal the $m_F$ forms span a space of
  dimension $d - dim F$, so the $beta$ form a space of dimension $m_F - d + dim F$, and the
  matrices $(alpha_i beta_j)$ span the tensor product of the two spaces. The facets
  containing $F$ correspond to the facets of $P \/ F$, a polytope of dimension
  $d - 1 - dim F$; a polytope of dimension at most $2$ has as many facets as vertices.
]

For $d = 4$ the proposition gives nothing: vertices and edges are simplices, and the
quotients of $2$-faces and of facets are segments and points. Together with @p1-thm-elem we
get, for every $d$: if $g_2(cal(P)) = 0$, then $c = 0$ at every realization;
and if $c = 0$ at one realization, then every proper face $F$ of $P$ is a simplex or has a
simplex as quotient. The converse of the first implication fails: the product of two triangles has
$f = (9, 18, 15, 6)$, $f_(0 3) = 36$ and $g_2 = 36 - 45 + 10 = 1$, and it is simple. A stress
vanishes on the incidences of a simple vertex and of a simplex facet (@p1-sec-jac), so $c = 0$ at
every realization of a simple or simplicial polytope.

#example(name: [$c > g_2$ for $d = 5$])[
  Let $Q = {0, 1} times {vb(0), vb(e)_1, vb(e)_2, vb(e)_3} subset bb(R)^4$,
  a prism over a tetrahedron, and let $P subset bb(R)^5$ be the convex hull of $Q times {0}$
  and the two points $(vb(z) + vb(epsilon)^+, 1)$, $(vb(z) + vb(epsilon)^-, -4 \/ 3)$, where
  $vb(z) = (1\/2, 1\/4, 1\/4, 1\/4)$ is the barycentre of $Q$,
  $vb(epsilon)^+ = (1\/20, 1\/23, 1\/26, 1\/29)$ and
  $vb(epsilon)^- = (-1\/17, -1\/22, -1\/27, -1\/32)$. This is a bipyramid over $Q$ with
  $f = (10, 32, 46, 34, 12)$ and $g_2 = 3$. Each of the six squares of $Q$ lies in two facets
  of $Q$, hence in four facets of $P$, while $d - 2 = 3$; so condition (iii) of @p1-thm-inj fails,
  and @p1-prop-elem-product gives $c >= 1$ at every realization. We computed $c = 5$ at this
  realization, and also at a second one, with the prism replaced by a frustum over a
  tetrahedron and other apexes; at the first one the six product stresses of the squares span
  $Omega(P)$ and satisfy one linear relation. Similarly the bipyramid over the pyramid over a
  triangular prism, with apexes chosen in the same way, has $f = (9, 29, 44, 34, 12)$,
  $g_2 = 2$ and $c = 3$. (Exact computations over $bb(Q)$: `code/part-1/d5_examples.py` with the
  names `bipD1xD3`, `bippyrprism`; the second realization and the relation between the product
  stresses: `code/part-1/small_examples.py`.) So $c <= g_2$ fails in dimension $5$.
] <p1-ex-d5>

In dimension $4$ no such example is known.

#conjecture[
  $c(vb(x)) <= g_2(cal(P))$ at every realization $vb(x)$ of every $4$-polytope. Equivalently, the
  tangent space $ker J_(vb(x))$ of the incidence equations has dimension at most $f_0 + f_3 + 10$
  at every realization $vb(x)$.
] <p1-conj-Y>

The equivalence is @p1-eq-elem-ngg2 with $dim ker J = NG + c$. For simplicial polytopes $c = 0$, and
the conjecture reduces to $g_2 >= 0$; @p1-thm-elem is the case $g_2 = 0$. By the count after
@p1-eq-elem-count, the bound cannot be improved to $C g_2$ for any $C < 4\/5$, and, by the result announced in
[Zie04], not for any $C < 12\/13$; it cannot be improved to any
$C < 1$ if there are $4$-polytopes of arbitrarily large complexity; whether there are is an
open problem [Zie04, §1].

The evidence is computational. We have exact rational realizations with $c >= 1$ of $2004$
polytopes: the realizations in [Fir20] of the $126$ combinatorial types for which that
realization is obstructed, and $1878$ realizations of polytopes with $10$ vertices found by random
search, not necessarily of distinct types. At $1956$ of them
$c = 1$, at $48$ of them $c = 2$, and always $2c <= g_2$ (computed exactly with
`code/part-1/stresses_db.py`, and again with independent code, `code/part-1/stresses_check.py`).
Further exact values, each at one rational realization (`code/part-1/small_examples.py`):
$(g_2, c) = (2, 1)$ for the bipyramid over the triangular prism,
$(4, 2)$ for the bipyramid over the cube and for the prism over the octahedron, $(6, 3)$ for
the bipyramid over the pentagonal prism (in these four cases $c$ equals the lower bound of
@p1-prop-elem-tube), and $(10, 4)$ for the regular $24$-cell, for which
$c = 4$ is [RSZ20, Prop. 5.8] (recomputed with `code/part-1/cell24.py`). If $s(dot, A)$ were injective for
a single skew map $A$, then $c <= g_2$ would follow. For a random integer matrix $A$ this
map is injective at all $2004$ realizations (`code/part-1/stress_map_rank.py`, `code/part-1/stresses_check.py`). The proof
of @p1-thm-inj does not give this: it uses, for every vertex $p$, the maps $vb(V)_p and vb(X)$ for all
$vb(X)$.

#question[
  Does $c(vb(x)) >= 1$ at some realization of a $4$-polytope $P$ imply $g_2(cal(P)) >= 2$?
] <p1-q-two>

By @p1-thm-intro-bound it implies $g_2 >= 1$. For the stresses of @p1-prop-elem-tube the answer is
yes (@p1-prop-two below). The proof compares the stress maps of different triangulations of the
$2$-faces. So for the rest of this section $P$ is a $4$-polytope, and for a triangulation $T$ of
its $2$-faces without new vertices we write $S_T (P)$, $L_j^T$ and $s_T$ for the objects of
@p1-sec-elem-stressmap. A triangulated polygon with $t$ vertices has $2t - 3$ bars and no
self-stress: it has a vertex that lies in two bars only, which are not collinear and so carry no
tension, and this vertex can be removed. So @p1-lem-elem-facet holds for a $2$-face $G$ in place of
the facet, with the span $W_G$ of the $vb(V)_i$, $i in G$, in place of $U$, and with the same proof
(the symmetric matrices in question form a space of dimension $3t - 3$, which is the dimension of
the kernel of $W_G^t -> Lambda^2 W_G$): for a dependency $alpha$ of the $vb(V)_i$, $i in G$, and
$vb(Z) in W_G$ there is exactly one symmetric matrix with @p1-eq-elem-res whose entries vanish outside
the bars of $G$ and the entries $(i, i)$, $i in G$.

#lemma(name: "change of the triangulation")[
  Let $T, T'$ be two triangulations of the $2$-faces of $P$. There is a linear map
  $psi = psi_(T, T')$ from the symmetric matrices supported on the bars of $T$ and the entries
  $(i, i)$ to those of $T'$ that maps $S_T (P)$ to $S_(T') (P)$ and has the following properties.
  + $psi compose s_T = s_(T')$.
  + Let $L in S_T (P)$, and let $p k$ be a bar of $T'$ with $psi(L)_(p k) != 0$. Then $p k$ is a
    bar of $T$ with $L_(p k) != 0$, or there is a diagonal $e$ of $T$ with $L_e != 0$ whose
    $2$-face contains $p$ and $k$.
] <p1-lem-change>

#proof[
  For a diagonal $e = i k$ of $T$ in the $2$-face $G$ let $D^e$ be the symmetric matrix with the
  entries $1$ at $(i, k)$ and $(k, i)$ and $-1$ at $(i, i)$ and $(k, k)$. Its rows are
  $vb(V)_k - vb(V)_i$, $vb(V)_i - vb(V)_k$ and zero; they lie in $W_G$, and
  $vb(V)_i and (vb(V)_k - vb(V)_i) + vb(V)_k and (vb(V)_i - vb(V)_k) = 0$. As in the proof of
  @p1-lem-elem-facet, there is exactly one symmetric matrix $R^e$ with the same rows whose entries vanish outside the
  bars of $T'$ in $G$ and the entries $(i, i)$, $i in G$. Put
  $psi(L) = L + sum_e L_e (R^e - D^e)$, the sum over the diagonals $e$ of $T$. It is
  supported on the bars of $T'$ and the entries $(i, i)$, and it has the same rows as $L$; so $psi$ maps
  $S_T (P)$ to $S_(T') (P)$. The entry of $psi(L)$ at a bar $p k$ of $T'$ is $L_(p k)$ if $p k$ is
  an edge, plus $sum_e L_e R^e_(p k)$; and $R^e_(p k) != 0$ only if $p$ and $k$ lie in the $2$-face
  of $e$. This gives (2). The matrix $psi(L_j^T (alpha, vb(Z)))$ is supported on
  $F_j$ with respect to $T'$ and satisfies @p1-eq-elem-res, so it equals $L_j^(T') (alpha, vb(Z))$.
  Summing over $j$ gives (1).
]

#lemma(name: "no self-stress in a hyperplane")[
  Let $L in S_T (P)$, and let $Pi subset bb(R)^4$ be a hyperplane that contains both ends of
  every bar $i k$ with $L_(i k) != 0$. Then $L = 0$.
] <p1-lem-hyperplane>

#proof[
  If $L_(i k) = 0$ for all bars at $i$, then $L_(i i) = 0$ by @p1-eq-elem-selfstress. So the rows of
  $L$ at the vertices outside $Pi$ vanish. If $Pi$ does not meet the interior of $P$, then
  $P inter Pi$ is a proper face $F$, possibly empty, and $L in S(F) = 0$ (@p1-sec-elem-framework; a triangulated
  polygon has no self-stress). Otherwise $Q = P inter Pi$ is a $3$-polytope, whose faces are the
  sets $G inter Pi$ for faces $G$ of $P$ and whose vertices include the vertices of $P$ in $Pi$.
  Let $e$ be a bar of $T$ with both ends in $Pi$, and $G_e$ the smallest face that contains it. If
  $G_e subset Pi$, then $G_e$ is a face of $Q$, and $e$ is an edge of $Q$ or a diagonal of $T$ in
  the $2$-face $G_e$ of $Q$. If $G_e subset.not Pi$, then $G_e$ is a $2$-face, $e$ is a diagonal of
  it, and $G_e inter Pi = e$ is an edge of $Q$. Triangulate the $2$-faces of $Q$ without new
  vertices, using $T$ on those that are $2$-faces of $P$. Then every bar of $T$ with both ends in
  $Pi$ is a bar of this triangulation of $Q$, and $L$, restricted to the vertices of $P$ in $Pi$ and extended by zero to
  the other vertices of $Q$, is a self-stress of Kalai's framework of $Q$, in the homogeneous
  coordinates of $Pi$. It vanishes by
  @p1-thm-rigid for $d = 3$.
]

#proposition(name: [a stress from a hyperplane forces $g_2 >= 2$])[
  In the situation of @p1-prop-elem-tube, let $omega$ be the stress constructed in its proof. Then
  the self-stresses $s(omega, A)$, $A in Lambda^2 bb(R)^5$, span a subspace of $S(P)$ of dimension
  at least $2$. In particular $g_2(cal(P)) >= 2$ for every $4$-polytope that has a realization as in
  @p1-prop-elem-tube, and for every $4$-polytope with a prism tube.
] <p1-prop-two>

#proof[
  We may assume $alpha^G != 0$ for all $G in cal(G)$. Then every $G in cal(G)$ has at least four
  vertices, and $alpha^G$ is non-zero at four or more of them, since any three vertices of a polygon
  have independent vectors. Let $X$ be the set of the vertices of the members of $cal(G)$.
  By Step 1 below and @p1-lem-change (1), $s_T (omega, dot) != 0$ for every $T$; the proof does not
  use @p1-thm-inj. Suppose that for some triangulation $T_0$ the span has dimension $1$:
  $s_(T_0) (omega, A) = B(A) L^0$ with a linear form $B != 0$ on $Lambda^2 bb(R)^5$ and
  $0 != L^0 in S_(T_0) (P)$. For a triangulation $T$ put $L^T = psi_(T_0, T) (L^0)$. By @p1-lem-change (1),
  $s_T (omega, A) = B(A) L^T$ for all $A$, and then $L^(T') = psi_(T, T') (L^T)$ for all $T, T'$:
  apply $psi_(T, T')$ and choose $A$ with $B(A) != 0$.

  _Step 1._ Let $p in X$, and let $T_p$ be a triangulation in which every $2$-face through $p$ is
  triangulated by the diagonals at $p$. We show: the row of $L^(T_p)$ at $p$ is not zero, and if
  $L^(T_p)_(p k) != 0$ for a bar $p k$, then $p$ and $k$ lie in a common member of $cal(G)$. Let
  $F_j$ be a facet through $p$ with $omega_(dot j) != 0$. It contains exactly one $G in cal(G)$, and
  $p in G$: otherwise $F_j$ would contain $G$ and the point $p in E$, which is not in the plane of $G$ since
  $G$ is a face of $P$, and its hyperplane would be $E$. With the notation of the proof of @p1-prop-elem-tube,
  $omega_(i j) = sigma alpha^G_i$ for $i in G$, where $sigma, sigma'$ depend on $G$. The symmetric matrix $M^G$ with the entries
  $alpha^G_i$ at $(p, i)$ and $(i, p)$ for $i in G without {p}$ and $2 alpha^G_p$ at $(p, p)$ is
  supported on $F_j$ with respect to $T_p$, and $sum_k M^G_(i k) vb(V)_k = alpha^G_i vb(V)_p$ for all
  $i in F_j$, with $alpha^G_i = 0$ for $i in.not G$. So $Lambda^(j, p) = sigma M^G$, and in the same way $Lambda^(j', p) = sigma' M^G$ for the
  second facet $F_(j')$ through $G$. By the vertex test (@p1-lem-elem-vertex) and
  $sigma H_j + sigma' H_(j') = H_E$, the coefficient of $s_(T_p) (omega, vb(V)_p and vb(Y))$ on a bar
  $p k$ is
  $ c_(p k) H_E (vb(Y)), quad c_(p k) = sum_(G in cal(G) : p, k in G) alpha^G_k . $
  If $p$ and $k$ lie in $G in cal(G)$ and are not adjacent in $G$, then $G$ is the only $2$-face
  that contains both, and $c_(p k) = alpha^G_k$. Since $p$ lies in some $G in cal(G)$ and
  $alpha^G$ is non-zero at a vertex other than $p$ and its two neighbours in $G$, some $c_(p k)$ is
  not zero. Choose $vb(Y)$ with $H_E (vb(Y)) != 0$. Then
  $s_(T_p) (omega, vb(V)_p and vb(Y)) = B(vb(V)_p and vb(Y)) L^(T_p)$ has a non-zero coefficient on a
  bar at $p$, and all its non-zero coefficients on bars at $p$ are on bars $p k$ with $p, k$ in a
  common member of $cal(G)$. So $B(vb(V)_p and vb(Y)) != 0$, and the claim follows.

  _Step 2._ Let $T$ be any triangulation, $p in X$, and $p k$ a bar of $T$ with $L^T_(p k) != 0$.
  Then $p$ and $k$ lie in a common member of $cal(G)$. Indeed, $L^T = psi_(T_p, T) (L^(T_p))$, and we
  apply @p1-lem-change (2). If $p k$ is a bar of $T_p$ with $L^(T_p)_(p k) != 0$, this is Step 1.
  Otherwise there is a diagonal $e$ of $T_p$ with $L^(T_p)_e != 0$ whose $2$-face $G_e$ contains $p$
  and $k$. Then $e$ is a diagonal at $p$, by the choice of $T_p$; by Step 1 its ends lie in some
  $G in cal(G)$, and $G = G_e$ because a diagonal lies in only one $2$-face.

  _Step 3._ Fix $p in X$ and $T = T_p$. By Step 2, applied to all vertices of $X$, we have
  $L^T_(q k) = 0$ for $q in X$ and $k in.not X$. So the matrix $L'$ that agrees with $L^T$ in the
  rows and columns of $X$ and vanishes elsewhere is symmetric and has the rows of $L^T$ at the
  vertices of $X$ and zero rows elsewhere; hence $L' in S_T (P)$. The bars with $L' != 0$ have both
  ends in $X subset E$. By @p1-lem-hyperplane, $L' = 0$. So the row of $L^T$ at $p$ vanishes,
  which contradicts Step 1.
]

The bound is sharp: the bipyramid over the triangular prism has a prism tube and $g_2 = 2$.
Another geometric condition that forces $g_2 >= 2$ in dimension $4$ is central symmetry
[SWZ09, Thm 2.1]. Of the
$126$ obstructed realizations of [Fir20], $125$ have a stress of the kind of @p1-prop-elem-tube; the
exception is a polytope with $f = (9, 28, 32, 13)$ and $g_2 = 4$, whose stress is non-zero at all
nine vertices (`code/part-1/hyperplane_stresses.py`). For a stress that does not come from a hyperplane we
cannot exclude that $s(omega, dot)$ has rank $1$.
