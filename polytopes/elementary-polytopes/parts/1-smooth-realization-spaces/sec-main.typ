#import "notation.typ": *

= Elementary polytopes are unobstructed <p1-sec-elem-main>

#proposition[
  Let $cal(P)$ be the combinatorial type of an elementary $d$-polytope, $d >= 3$. Then
  $Omega(K) = 0$ for every cone $K$ over $cal(P)$.
] <p1-prop-elem-cone>

#proof(title: [Proof of @p1-thm-elem, given @p1-prop-elem-cone])[
  A realization $P$ gives a cone $K$ over $cal(P)$ with $Omega(K) = Omega(P)$
  (@p1-sec-elem-stressmap), so $c(P) = 0$; the statements on $R0(cal(P))$ are
  then @p1-prop-smooth-pre (1) and @p1-eq-elem-ngg2, and they carry over to $RR(cal(P))$ (@p1-sec-rs).
]

For $d = 3$ every
polytope is elementary, and the proposition is the theorem of Legendre and Steinitz.

#lemma(name: "Legendre–Steinitz; cf. [RSZ20, Cor. 4.10]")[
  If $K$ is a cone over a $3$-polytope, then $Omega(K) = 0$.
] <p1-lem-elem-ls>

#proof[
  By @p1-lem-elem-cone it suffices to show $c(Q) = 0$ for every realization $Q$ of a
  $3$-polytope. Every $3$-polytope is flag-peelable (@p1-ex-peel-three), so this is
  @p1-prop-peel.
]

For $d >= 4$ the proposition
follows by induction on $d$ from @p1-thm-inj below, which does not assume $g_2 = 0$. For a
vertex $p$ of $P$ let

$ K_p = {vb(y) in bb(R)^d : h_j (vb(y)) >= 0 "for all" j "with" p in F_j}, quad h_j (vb(y)) = H_j (vb(y), 0), $

be the _tangent cone_ of $P$ at $p$, and let
$vb(r)_k = vb(w)_k - vb(w)_p$ for the edges $p k$ of $P$; these vectors generate the extreme rays of $K_p$. Since $H_j (vb(V)_p) = 0$, we have
$h_j (vb(r)_k) = H_j (vb(V)_k)$; so $vb(r)_k$ lies in the facet $K_p inter ker h_j$ iff the edge $p k$ lies
in $F_j$, and $h_j (vb(r)_k) > 0$ otherwise. By the description of the vertex figure in
@p1-sec-faces, the vectors $vb(r)_k$ and the forms $h_j$ form a cone over the type of $P \/ p$ in the
sense of @p1-sec-elem-stressmap; we write $Omega(K_p)$ for its space of stresses.

The three conditions of the next theorem have different roles: (i) makes the stress map
defined (@p1-lem-elem-facet); (ii) is where the induction on the dimension enters; (iii) is
used in the local step (@p1-lem-elem-local).

#theorem(name: "injectivity of the stress map")[
  Let $P subset bb(R)^d$ be a $d$-polytope, $d >= 4$, such that
  - (i) every facet of $P$ is elementary,
  - (ii) $Omega(K_p) = 0$ for the tangent cone at every vertex $p$,
  - (iii) every $2$-face with at least four vertices lies in exactly $d - 2$ facets.
  Then:
  + If $omega in Omega(P)$ and $s(omega, vb(V)_p and vb(X)) = 0$ for all vertices $p$ and all
    $vb(X) in bb(R)^(d+1)$, then $omega = 0$. So $omega |-> s(omega, dot)$ is an injective linear
    map $Omega(P) -> Hom(Lambda^2 bb(R)^(d+1), S(P))$.
  + $c(P) <= (binom(d+1, 2) - 1) dot g_2(cal(P))$.
] <p1-thm-inj>

_Idea of the proof._ Assume that all $s(omega, vb(V)_p and vb(X))$ vanish. By the vertex test the
forms $phi_(p k)$ vanish for all bars $p k$. For a diagonal $p k$ this says that the bar
$p k$ carries no tension in any of the resolutions $Lambda^(j,p)$. For the edges at $p$ we
show that the numbers $theta_(k j) = Lambda^(j,p)_(p k)$ form a stress of the tangent cone
$K_p$: the vertex conditions are $phi_(p k) = 0$, and the facet conditions are the
equilibrium at $p$ of the resolution in $F_j$. By (ii) they vanish. So no bar at $p$ carries
tension in $Lambda^(j,p)$, and the load $omega_(p j) vb(V)_p$ at $p$ itself is carried by the
diagonal entry alone. This is the local step, @p1-lem-elem-local. A trace identity in the facet
$F_j$ (@p1-lem-elem-trace) compares the diagonal entry at $p$ with the entries at $p$ of the
resolutions for the neighbours of $p$, which vanish by the local step at the neighbours. The
result is $omega_(p j) = d dot omega_(p j)$.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let a = ((-2.6, -1.3), (2.6, -1.3), (0, 2.9))
    let b = ((-0.8, -0.4), (0.8, -0.4), (0, 0.95))
    let pe = (paint: gray, thickness: 0.7pt, dash: "dashed")
    let re = (paint: blue, thickness: 0.8pt)
    let hi = (paint: red, thickness: 1.5pt)
    line(..a, close: true, stroke: pe)
    line(..b, close: true, stroke: pe)
    for t in (0, 1, 2) { line(a.at(t), b.at(t), stroke: pe) }
    let c0 = (0, 0.05)
    let q0 = (0, -0.88)
    let q1 = (1.05, 0.62)
    let q2 = (-1.05, 0.62)
    let o = (0, -2.3)
    for t in (0, 1, 2) { line(c0, b.at(t), stroke: re) }
    for v in (a.at(0), a.at(1), b.at(0), b.at(1)) { line(q0, v, stroke: re) }
    for v in (a.at(1), a.at(2), b.at(1), b.at(2)) { line(q1, v, stroke: re) }
    for v in (a.at(2), a.at(0), b.at(2), b.at(0)) { line(q2, v, stroke: re) }
    line(o, a.at(0), stroke: re)
    line(o, a.at(1), stroke: re)
    bezier(o, a.at(2), (5.2, -2.6), (3.4, 3.3), stroke: re)
    line(q1, a.at(1), stroke: hi)
    for v in a { vtx(v, r: 0.08) }
    for v in b { vtx(v, r: 0.08) }
    for c in (c0, q0, q1, q2, o) {
      rect((c.at(0) - 0.1, c.at(1) - 0.1), (c.at(0) + 0.1, c.at(1) + 0.1), fill: white, stroke: 0.8pt)
    }
    content(a.at(1), text(size: 8pt)[$k$], anchor: "north-west", padding: 0.12)
    content(q1, text(size: 8pt)[$j$], anchor: "south-west", padding: 0.16)
    content((1.95, -0.25), text(size: 8pt, fill: red)[$theta_(k j)$], anchor: "west", padding: 0.05)
    content(o, text(size: 8pt)[outer face], anchor: "north", padding: 0.18)
  }),
  caption: [The local step of the proof for $d = 4$. Dashed: the vertex figure $P \/ p$, here a
    triangular prism in a Schlegel diagram. Its vertices (black) are the edges $p k$ at $p$,
    its faces (white squares) are the facets $F_j$ through $p$. Blue: the incidence graph,
    with an edge $(k, j)$ whenever $p k subset F_j$; this edge carries the number
    $theta_(k j) = Lambda^(j,p)_(p k)$. The graph is planar and bipartite, so every subgraph has
    a node of degree at most $3$, and the numbers $theta_(k j)$ can be shown to vanish one node
    at a time.],
) <p1-fig-elem-radial>

#lemma(name: "local step at a vertex")[
  Let $P$ be a $d$-polytope, $d >= 4$, with (i) and (iii), and $omega in Omega(P)$. Let $p$ be a
  vertex with $Omega(K_p) = 0$ such that $phi_(p k) = 0$ for every bar $p k$ at $p$. Then for
  every facet $F_j$ through $p$
  $ Lambda^(j,p)_(p k) = 0 "for all" k != p, quad "and" quad Lambda^(j,p)_(p p) = omega_(p j). $ <p1-eq-elem-star>
] <p1-lem-elem-local>

#proof[
  _Diagonals._ Let $p k$ be a diagonal of the $2$-face $G$. The smallest face of $P$ that
  contains $p$ and $k$ is $G$, so the facets that contain $p$ and $k$ are the facets that
  contain $G$. By (iii) and @p1-lem-elem-normal their forms $H_j$ are linearly independent. So
  $phi_(p k) = sum_(j : G subset.eq F_j) Lambda^(j,p)_(p k) H_j = 0$ gives
  $Lambda^(j,p)_(p k) = 0$ for all these $j$.

  _Edges._ For an edge $p k$ and a facet $F_j$ containing it put
  $theta_(k j) = Lambda^(j,p)_(p k)$. This is a matrix supported on the incidences between the
  extreme rays and the facets of $K_p$. Restricting $phi_(p k) = 0$ to vectors $(vb(y), 0)$ gives
  $sum_j theta_(k j) h_j = 0$ for every edge $p k$: the vertex conditions of $K_p$. Now fix a
  facet $F_j$ through $p$. The row of $p$ in @p1-eq-elem-res for $Lambda^(j,p)$ is
  $ sum_k Lambda^(j,p)_(p k) vb(V)_k = omega_(p j) vb(V)_p. $
  Here $k$ runs over $p$ and the vertices joined to $p$ by a bar in $F_j$. A bar at $p$ in
  $F_j$ is an edge of $F_j$ or a diagonal of a $2$-face of $F_j$, and the diagonals have
  coefficient $0$ by the first step. So
  $Lambda^(j,p)_(p p) vb(V)_p + sum_k theta_(k j) vb(V)_k = omega_(p j) vb(V)_p$, the sum over the edges
  $p k$ of $F_j$ (@p1-fig-elem-radial). The last coordinate gives
  $Lambda^(j,p)_(p p) + sum_k theta_(k j) = omega_(p j)$, and subtracting this multiple of $vb(V)_p$
  we get $sum_k theta_(k j) (vb(w)_k - vb(w)_p) = 0$: the facet conditions of $K_p$. Hence
  $theta in Omega(K_p) = 0$. This proves the first part of @p1-eq-elem-star, and the second part is the
  equation for the last coordinate.
]

#lemma(name: "trace identity")[
  In the situation of @p1-lem-elem-facet write $L(vb(Z)) = L_j (alpha, vb(Z))$. For every vertex $p$ of $F$,
  $ L(vb(V)_p)_(p p) + sum_(k : p k "a bar of" F) L(vb(V)_k)_(k p) = d dot alpha_p. $
] <p1-lem-elem-trace>

#proof[
  The row of $p$ in @p1-eq-elem-res is $sum_k L(vb(Z))_(p k) vb(V)_k = alpha_p vb(Z)$ for all $vb(Z) in U$, where $k$
  runs over $p$ and the vertices joined to $p$ by a bar of $F$. The maps
  $ell_k : vb(Z) |-> L(vb(Z))_(p k)$ are linear forms on $U$. So the endomorphism
  $vb(Z) |-> sum_k ell_k (vb(Z)) vb(V)_k$ of $U$ is $alpha_p$ times the identity. Its trace is
  $sum_k ell_k (vb(V)_k)$ on the one hand and $alpha_p dim U = d alpha_p$ on the other, and
  $ell_k (vb(V)_k) = L(vb(V)_k)_(p k) = L(vb(V)_k)_(k p)$ by symmetry.
]

#proof(title: [Proof of @p1-thm-inj])[
  The triangulation of the $2$-faces is the one fixed in @p1-sec-elem-stressmap; it is arbitrary.
  (1) By @p1-lem-elem-vertex, $phi_(p k) = 0$ for every vertex $p$ and every bar $p k$. By (ii)
  and @p1-lem-elem-local, @p1-eq-elem-star holds for all incidences $p in F_j$. Fix $p in F_j$ and apply
  @p1-lem-elem-trace to $alpha = omega_(dot j)$. Then $L(vb(V)_k) = Lambda^(j,k)$ for every vertex $k$ of
  $F_j$. So $L(vb(V)_p)_(p p) = Lambda^(j,p)_(p p) = omega_(p j)$, and
  $L(vb(V)_k)_(k p) = Lambda^(j,k)_(k p) = 0$ by @p1-eq-elem-star at the vertex $k$. The trace identity
  reads $omega_(p j) = d dot omega_(p j)$, so $omega_(p j) = 0$.

  (2) For a bar $p k$ the coefficient of $s(omega, vb(V)_p and vb(V)_k)$ on $p k$ is
  $phi_(p k)(vb(V)_k) = sum_(j : p, k in F_j) Lambda^(j,p)_(p k) H_j (vb(V)_k) = 0$. A self-stress is
  determined by its coefficients on the bars, so there are $r = g_2(cal(P))$ bars
  $e_1, ..., e_r$ whose coefficient functions $e_1^*, ..., e_r^*$ form a basis of the dual
  space of $S(P)$. The map $chi |-> (e_l^* compose chi)_l$ identifies
  $Hom(Lambda^2 bb(R)^(d+1), S(P))$ with the direct sum of $r$ copies of the dual space of
  $Lambda^2 bb(R)^(d+1)$. For $e_l = p k$ let $a_l = vb(V)_p and vb(V)_k != 0$. By the first sentence
  the $l$-th component of $s(omega, dot)$ vanishes at $a_l$. So the image of the injective map
  in (1) lies in the subspace of the families $(psi_l)$ with $psi_l (a_l) = 0$, which has
  dimension $r (binom(d+1, 2) - 1)$.
]

#proof(title: [Proof of @p1-prop-elem-cone])[
  Induction on $d$. The case $d = 3$ is @p1-lem-elem-ls. Let $d >= 4$ and let $K$ be a cone over
  $cal(P)$. By @p1-lem-elem-cone we may assume that $K$ is the cone of
  a realization $P$, with the vectors $vb(V)_i = (vb(w)_i, 1)$. By @p1-lem-elem-kalai, $P$ satisfies (i) and (iii), and every vertex figure
  $P \/ p$ is elementary. The tangent cone $K_p$ is a cone over $P \/ p$, so (ii) holds by the
  induction hypothesis. By @p1-thm-rigid, $S(P) = 0$. So $s(omega, A) = 0$ for all
  $omega in Omega(P)$ and all $A$, and @p1-thm-inj (1) gives $Omega(P) = 0$.
]

#remark[
  For $d = 4$ the proof uses only @p1-thm-rigid, for $P$ and for $3$-polytopes, and
  @p1-lem-elem-ls; @p1-thm-mono is needed for $d >= 5$, to pass to vertex figures and
  $2$-faces. The proposition is formulated for cones because the induction applies it to
  the tangent cones. The induction can also be started at $d = 3$: @p1-thm-inj and its proof hold for $d = 3$, with
  polygons as facets (a triangulated polygon has no self-stress), with cones over polygons as
  tangent cones, for which (ii) holds because every extreme ray lies in two facets with
  independent forms, and with the trace identity $omega_(p j) = 3 omega_(p j)$; here $S(P) = 0$
  is the theorem of Dehn and Alexandrov. We keep the proof of @p1-lem-elem-ls above, which is
  elementary.
]

#proof(title: [Proof of @p1-thm-intro-bound])[
  Conditions (i) and (iii) of @p1-thm-inj are assumptions. The tangent cone $K_p$ is a cone over
  the elementary $(d-1)$-polytope $P \/ p$, so $Omega(K_p) = 0$ by @p1-prop-elem-cone; this is (ii).
  So @p1-thm-inj (2) applies. For $d = 4$ the conditions hold by @p1-lem-elem-kalai.
]

#remark(name: [a sharper form of @p1-thm-inj (2)])[
  The proof of @p1-thm-inj (2) uses one linear condition for each of $g_2$ bars. There are more.
  Let $e = p k$ be a bar, let $G_e$ be the smallest face that contains it (the edge $e$, or the
  $2$-face of which $e$ is a diagonal), and let $W_e$ be the span of the $vb(V)_i$, $i in G_e$. The
  facets that contain $p$ and $k$ are the facets that contain $G_e$, and their forms vanish on
  $W_e$. So $A H_j = 0$ for all these facets if $A in Lambda^2 W_e$, and then the coefficient of
  $s(omega, A)$ on $e$, which is $sum_(j : p, k in F_j) L_j (omega_(dot j), A H_j)_(p k)$, vanishes.
  Hence, under the assumptions of @p1-thm-inj,
  $ c(P) <= dim {chi in Hom(Lambda^2 bb(R)^(d+1), S(P)) : e^* (chi(a)) = 0 "for all bars" e "and all" a in Lambda^2 W_e} , $
  where $e^*$ is the coefficient function of $e$. The space $Lambda^2 W_e$ has dimension $1$ for
  an edge and $3$ for a diagonal. The right hand side is at most
  $(binom(d+1, 2) - 1) g_2$; it depends on the realization. For $d = 4$ and the $126$ obstructed
  realizations of [Fir20] (@p1-sec-bounds), which have $c = 1$ and $2 <= g_2 <= 7$, it lies between
  $g_2$ and $5.6 g_2$, and it equals $g_2$ in five cases; so it is sharper than $9 g_2$ in all
  these cases, and it does not give $c <= g_2$ in general (computed exactly,
  `code/part-1/stress_conditions_rank.py`, which also verifies the conditions on the maps $s(omega, dot)$).
] <p1-rem-elem-sharper>
