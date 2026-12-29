#import "../preamble.typ": *

= Perfectness <sec-perfect>

#theorem[
  For every convex $4$-polytope $P$ the pairing $lk : S(P) times S(P^*) -> orl(W)$ is perfect:
  if $lk(L, M) = 0$ for all $M$ then $L = 0$, and if $lk(L, M) = 0$ for all $L$ then $M = 0$.
] <thm-perfect>

@cor-main follows: the map $M |-> lk(dot, M)$ is an isomorphism $S(P^*) -> S(P)^* times.o orl(W)$,
and its compatibility with isomorphisms of cones and positive rescalings is @prop-inv. The proof
of @thm-perfect uses neither $g_2 (P) = g_2 (P^*)$ nor Whiteley's theorem in dimension $4$ nor
@thm-sym; in the other direction, two propositions of the proof give Whiteley's theorem for
$d = 4$ (@cor-rig and @cor-whiteley in @sec-rig). The proof has three steps, which are the three steps of the proof for polygons in
@sec-polygon: a chain $Y$ that bounds $z_L$ is normalized by means of the hypothesis
(@lem-bound); a normalized chain can be changed by a boundary so that its values are aligned
with the $2$-faces (@prop-abs); and an aligned chain with aligned boundary is $0$ (@prop-aligned).

== The two inputs on convex 3-polytopes <sec-inputs-statement>

#known("Theorem", "Cauchy, Dehn; see [SW17, Thm 61.1.29]")[
  The edge graph of a convex $3$-polytope $Q subset bb(R)^3$ with vertices $vb(p)_v$ has no
  non-zero self-stress: if $omega$ is a real function on the edges with
  $sum_k omega_(v k) (vb(p)_k - vb(p)_v) = vb(0)$ at every vertex $v$, the sum over the
  neighbours $k$ of $v$, then $omega = 0$.
] <thm-cauchy>

#known("Theorem", "Alexandrov, according to [Pak10, Ex. 32.4, 33.1]; see also [Izm14, Thm 3.4 and §3.8]")[
  Let $Q subset bb(R)^3$ be a convex $3$-polytope with vertices $vb(p)_i$, and consider the bar
  framework on the vertices of $Q$ with a bar for every pair of vertices in a common $2$-face.
  Every infinitesimal motion of it is trivial: if velocities $vb(u)_i in bb(R)^3$ satisfy
  $(vb(u)_i - vb(u)_k) dot (vb(p)_i - vb(p)_k) = 0$ for all these pairs, then
  $vb(u)_i = vb(a) times vb(p)_i + vb(t)$ with vectors $vb(a), vb(t) in bb(R)^3$.
] <thm-alex>

Both theorems are proved in @sec-inputs, starting from Cauchy's sign counting lemma; the names say to
whom they are attributed. For @thm-alex this attribution is taken from Kalai, who writes that Alexandrov
"extended Cauchy's arguments and proved that every $3$-polytopal framework is infinitesimally rigid"
[Kal87, p. 132]; we did not consult Alexandrov's book [Ale05] itself. The sources that we read state
@thm-alex for triangulated $2$-faces, and the form above, with a bar for every pair in a common
$2$-face, follows from it (@sec-inputs). @thm-alex is not a statement about polytopes with
rigid $2$-faces: the complete graph on four or more coplanar points is not infinitesimally rigid
in $bb(R)^3$. In a $2$-face the bars force the components of the velocities in the plane of the
face to be an infinitesimal isometry of this plane and leave the normal components free.

The next lemma translates between velocities of points in $bb(R)^d$ and forms on
$bb(R)^d times bb(R)$. It is used for $d = 3$ and $d = 4$. A form on $bb(R)^d times bb(R)$ is
written as a pair $[vb(c), gamma]$, with the value $vb(c) dot vb(x) + gamma s$ on $(vb(x), s)$.

#lemma(name: "velocities and forms")[
  Let $vb(p)_1, ..., vb(p)_n in bb(R)^d$ and $vb(x)_i = (vb(p)_i, 1) in W = bb(R)^d times bb(R)$. For a
  family of velocities $vb(u)_i in bb(R)^d$ put $psi_i = [vb(u)_i, - vb(u)_i dot vb(p)_i] in W^*$.
  + The map $vb(u) |-> (psi_i)_i$ is a linear bijection from the families of velocities onto
    $plus.o.big_i ann vb(x)_i$, and
    $ psi_i (vb(x)_k) + psi_k (vb(x)_i) = - (vb(u)_i - vb(u)_k) dot (vb(p)_i - vb(p)_k) quad "for all" i, k . $ <eq-strain-points>
  + It maps the families $vb(u)_i = N vb(p)_i + vb(t)$ with a skew-symmetric matrix $N$ and
    $vb(t) in bb(R)^d$, the _trivial_ infinitesimal motions, onto the families
    $(iota_(vb(x)_i) beta)_i$ with $beta in Lambda^2 W^*$.
  + If the $vb(x)_i$ span $W$, the map $beta |-> (iota_(vb(x)_i) beta)_i$ is injective. So the
    trivial motions of a set of points that affinely spans $bb(R)^d$ form a space of dimension
    $d (d+1) \/ 2$.
] <lem-velocities>

#proof[
  (1) A form $[vb(c), gamma]$ vanishes on $vb(x)_i$ if and only if $gamma = - vb(c) dot vb(p)_i$. The
  left side of @eq-strain-points is
  $vb(u)_i dot vb(p)_k - vb(u)_i dot vb(p)_i + vb(u)_k dot vb(p)_i - vb(u)_k dot vb(p)_k$.

  (2) An element $beta in Lambda^2 W^*$ is an alternating bilinear form on $W$, and
  $iota_(vb(x)) beta = beta(vb(x), dot)$. Every such form can be written in exactly one way as
  $ beta( (vb(x), s), (vb(y), r) ) = (N vb(x)) dot vb(y) + s (vb(t) dot vb(y)) - r (vb(t) dot vb(x)) $
  with $N$ skew-symmetric and $vb(t) in bb(R)^d$. Since $(N vb(p)_i) dot vb(p)_i = 0$,
  $ iota_(vb(x)_i) beta = [N vb(p)_i + vb(t), - vb(t) dot vb(p)_i]
    = [N vb(p)_i + vb(t), - (N vb(p)_i + vb(t)) dot vb(p)_i] . $

  (3) If $beta(vb(x)_i, dot) = 0$ for all $i$ and the $vb(x)_i$ span $W$, then $beta = 0$. The
  dimension is that of $Lambda^2 W^*$.
]

For $d = 3$ the maps $vb(p) |-> N vb(p)$ are the maps $vb(p) |-> vb(a) times vb(p)$ of @thm-alex. Both
theorems are used in the form for cones, as follows.

#lemma[
  Let $E$ be a real vector space of dimension $4$ and $vb(x)_i in E$ vectors that span the
  extreme rays of a pointed cone over a convex $3$-polytope $Q$.
  + Let $Omega$ be a symmetric matrix supported on the edges of $Q$ and the diagonal, with
    $sum_k Omega_(i k) vb(x)_k = vb(0)$ for all $i$. Then $Omega = 0$.
  + Let $psi_i in ann vb(x)_i subset E^*$ be such that the _strain_
    $psi_i (vb(x)_k) + psi_k (vb(x)_i)$ vanishes for every pair of vertices $i, k$ of $Q$ in a
    common $2$-face. Then there is $beta in Lambda^2 E^*$ with $psi_i = iota_(vb(x)_i) beta$ for
    all $i$.
] <lem-coneforms>

#proof[
  Both hypotheses and both conclusions are invariant under linear isomorphisms of $E$ and under
  rescalings $vb(x)_i -> lambda_i vb(x)_i$, $lambda_i > 0$, with
  $Omega_(i k) -> Omega_(i k) \/ (lambda_i lambda_k)$ and $psi_i -> lambda_i psi_i$. So we may
  assume $E = bb(R)^4$ and $vb(x)_i = (vb(p)_i, 1)$.

  (1) The last coordinate gives $Omega_(i i) = - sum_(k != i) Omega_(i k)$, and the others give
  $sum_k Omega_(i k) (vb(p)_k - vb(p)_i) = vb(0)$; so $Omega = 0$ by @thm-cauchy.

  (2) By @lem-velocities (1), $(psi_i)_i$ comes from velocities $vb(u)_i$ that satisfy the hypothesis of
  @thm-alex. So they are a trivial motion, and @lem-velocities (2) gives $beta$.
]

#lemma[
  In the situation of @lem-coneforms let, in addition, finitely many _nodes_ be given on the
  $2$-faces of the cone (the edges of $Q$): vectors in the relative interior of the $2$-cone
  spanned by two adjacent $vb(x)_p, vb(x)_q$. Consider the framework whose nodes are the
  $vb(x)_i$ and these vectors, and whose bars join consecutive nodes on each $2$-face of the
  cone. Every symmetric matrix $Omega$ supported on the bars and the diagonal with
  $sum_k Omega_(i k) vb(x)_k = vb(0)$ for all nodes $i$ is $0$.
] <lem-nodes>

#proof[
  Let $vb(x)_m$ be a node in the interior of a $2$-face, with the neighbours $vb(x)_p, vb(x)_q$
  on it; so $vb(x)_m = alpha_p vb(x)_p + alpha_q vb(x)_q$ with $alpha_p, alpha_q > 0$, and $m$
  lies in the two bars $m p$, $m q$ only. The row of $m$ gives
  $(Omega_(m p), Omega_(m q)) = - Omega_(m m) (alpha_p, alpha_q)$. Remove $m$, add the bar
  $p q$, and put $Omega'_(p q) = - Omega_(m m) alpha_p alpha_q$,
  $Omega'_(p p) = Omega_(p p) - Omega_(m m) alpha_p^2$,
  $Omega'_(q q) = Omega_(q q) - Omega_(m m) alpha_q^2$, the other entries unchanged. Then $Omega'$
  satisfies the equations of the new framework, and $Omega' = 0$ implies $Omega_(m m) = 0$ and
  $Omega = 0$. By induction on the number of interior nodes one arrives at @lem-coneforms (1).
]

== Normalization of the bounding chain <sec-norm>

Fix a triangulation $T$ of the $2$-faces of $P$, and use the notation $cal(A)$, $z_L^T$, $c_b$
of @sec-triform. For a chain $Y in C_2 (X_T; Lambda^2 W)$ consider the conditions

- *(i)* $partial Y in cal(A)$;
- *(ii)* $ip(Y, c_b) = 0$ for every pair $b$ of facets that contain a common edge $e$, every
  path around $e$, and the crossing triangles that have $e$ as a side.

#lemma[
  Let $Y$ satisfy (i). Then for every pair $b$ the number $ip(Y, c_b)$ does not depend on the
  path or on the crossing triangles. If $Y$ satisfies (i) and (ii), then $ip(Y, c_b) = 0$ for
  all paths and all crossing triangles, and $Y(tau) in W_G and W$ for every triangle $tau$ of
  every $2$-face $G$.
] <lem-norm>

#proof[
  Let $b = (j, j')$ and $beta = H_j and H_(j')$. Let $tau, tau'$ be the two triangles of $G^s$ at
  a diagonal $d$. By @lem-inc (3),
  $[F^s : tau] dot tau^or - [F^s : tau'] dot tau'^or = epsilon dot delta(d^or)$ with
  $epsilon = [F^s : tau] [tau : d]$. So moving the crossing from $tau$ to $tau'$ changes
  $ip(Y, c_b)$ by $epsilon ip(partial Y (d), beta)$, which is $0$: $partial Y (d)$ is a multiple
  of $vb(V)_i and vb(V)_k$ with $i, k in G^s$, and $beta$ vanishes on $Lambda^2 W_(G^s)$
  (@lem-ann). Any two triangles of a $2$-face are connected through diagonals. If the crossing
  triangles are those at $e$, the two arcs around $e$ differ by
  $plus.minus beta dot delta(e^or)$ (@lem-inc (3), as in the proof of @thm-well), and
  $ip(partial Y (e), beta) = 0$ because $partial Y (e) in bb(R) dot vb(V)_i and vb(V)_k$ for
  $e = i k$. If $F_j$ and $F_(j')$ are adjacent, a path may go around any edge of
  $G = F_j inter F_(j')$; the direct step through $G$ is an arc around each of these edges, so the paths around
  different edges give the same value, too. This proves the first two statements. For the last one let $G = F inter F'$ and
  $tau subset G$. The pair $(F, F')$ with the direct step crossing $tau$ gives
  $ip(Y(tau), H_F and H_(F')) = 0$, and the annihilator of $H_F and H_(F')$ is
  $(W_F inter W_(F')) and W = W_G and W$ (@sec-ext).
]

Condition (ii) alone gives $Y(tau) in W_G and W$ only for the triangles that have an edge of $G$
as a side: a triangle with three diagonals as sides is not crossed by any path of (ii). The
other triangles follow from (i) at the diagonals.

#lemma[
  Let $L in S_T (P)$ with $lk(L, M) = 0$ for all $M in S(P^*)$. Then there is
  $Y in C_2 (X_T; Lambda^2 W)$ with $partial Y = z_L^T$ that satisfies (ii), and also (i), since
  $z_L^T in cal(A)$.
] <lem-bound>

#proof[
  Fix, for every admissible pair $b = {j, j'}$ of facets, an order, a path, and the crossing
  triangles at the edge. Fix $Y_1$ with $partial Y_1 = z_L^T$ and let $kappa_b = ip(Y_1, c_b)$.
  By @lem-triform and @thm-well (3), $sum_b M_b kappa_b = lk_o (L, M) = 0$ for all
  $M in Sfull (P^*)$, where $M_b = M_(j j')$ and the sum is over the unordered admissible pairs
  $b$, each taken once. Consider the _strain map_ $strm = strm_(P^*)$ of $P^*$,
  $ strm : plus.o.big_j ker H_j -> bb(R)^"pairs" , quad
    (psi_j)_j |-> ( H_(j') (psi_j) + H_j (psi_(j')) )_({j, j'}) . $
  For a symmetric matrix $M$ supported on the admissible pairs,
  $sum_b M_b strm(psi)_b = sum_j (sum_(j' != j) M_(j j') H_(j')) (psi_j)$, and this vanishes
  for all $psi$ if and only if $sum_(j' != j) M_(j j') H_(j') in bb(R) H_j$ for all $j$, that
  is, if and only if $M$ extends by diagonal entries to an element of $Sfull (P^*)$. So
  $Sfull (P^*)$ is the annihilator of the image of $strm$, and $kappa$, which vanishes on
  $Sfull (P^*)$, is in the image: $kappa_b = H_(j') (psi_j) + H_j (psi_(j'))$ with
  $psi_j in ker H_j$. Choose $vb(zeta)_j in W$ with $H_j (vb(zeta)_j) = 1$ and let
  $Theta in C_3 (X_T; Lambda^2 W)$ be the $3$-chain with
  $Theta(F_j) = - psi_j and vb(zeta)_j$. Since
  $delta c_b = (H_j and H_(j')) (F_(j')^or - F_j^or)$,
  $ ip(partial Theta, c_b) = ip(psi_j and vb(zeta)_j, H_j and H_(j')) - ip(psi_(j') and vb(zeta)_(j'), H_j and H_(j'))
    = - H_(j') (psi_j) - H_j (psi_(j')) = - kappa_b . $
  So $Y = Y_1 + partial Theta$ satisfies $partial Y = z_L^T$ and $ip(Y, c_b) = 0$ for the chosen
  paths, and by @lem-norm for all paths.
]

== Aligned chains <sec-two>

#proposition[
  Let $Y in C_2 (X_T; Lambda^2 W)$ with $Y(tau) in Lambda^2 W_G$ for every triangle $tau$ of
  every $2$-face $G$, and $partial Y in cal(A)$. Then $Y = 0$.
] <prop-aligned>

#proof[
  Orient all bars at a vertex $v$ away from $v$; this changes signs of basis elements only. For
  a triangle $tau = {v, a, c}$ of the $2$-face $G$ write
  $ Y(tau) = alpha_1 vb(V)_v and vb(V)_a + alpha_2 vb(V)_v and vb(V)_c + alpha_3 vb(V)_a and vb(V)_c ,
    quad Omega^v_(a c) = [tau : v -> a] dot alpha_3 . $
  Exchanging $a$ and $c$ changes the sign of the coefficient of $vb(V)_a and vb(V)_c$, and
  $[tau : v -> c] = -[tau : v -> a]$; so $Omega^v_(a c) = Omega^v_(c a)$. Let
  $U = W \/ vb(V)_v$ and write $macron(vb(x))$ for the image of $vb(x) in W$. The kernel of
  $Lambda^2 W -> Lambda^2 U$ is $vb(V)_v and W$, and the image of $Y(tau)$ is
  $alpha_3 macron(vb(V))_a and macron(vb(V))_c$. The condition $partial Y in cal(A)$ at the bar
  $v a$ is $sum_tau [tau : v -> a] Y(tau) in bb(R) dot vb(V)_v and vb(V)_a$, the sum over the
  triangles that contain $v a$; in $Lambda^2 U$ it reads
  $ macron(vb(V))_a and sum_c Omega^v_(a c) macron(vb(V))_c = 0 , quad "that is," quad
    sum_c Omega^v_(a c) macron(vb(V))_c in bb(R) dot macron(vb(V))_a , $ <eq-aligned>
  the sum over the vertices $c$ such that ${v, a, c}$ is a triangle of $T$. Now $U$ contains
  the cone over the vertex figure $Q_v$ (F4). The triangles of a $2$-face $G$ that contain $v$
  form a fan ${v, a_0, a_1}, ..., {v, a_(k-1), a_k}$, where $a_0, a_k$ are the neighbours of $v$
  in $G$; the vectors $macron(vb(V))_(a_0)$ and $macron(vb(V))_(a_k)$ span the extreme rays of the $2$-face
  of the cone with the linear span $W_G \/ vb(V)_v$, which corresponds to an edge of $Q_v$, and
  $macron(vb(V))_(a_1), ..., macron(vb(V))_(a_(k-1))$ lie in its relative interior, in this
  order. The triangles that contain a bar $v a$ are: one in every $2$-face through $v a$ if
  $v a$ is an edge; the two triangles of $G$ at $v a$ if $v a$ is a diagonal of $G$. So
  $Omega^v$, completed by the diagonal entries given by @eq-aligned, is a matrix as in
  @lem-nodes for the cone over $Q_v$ with the nodes $macron(vb(V))_a$ for the diagonals $v a$.
  Hence $Omega^v = 0$. This holds for every vertex $v$, and every coefficient of $Y(tau)$ in the
  basis above is, up to sign, an entry of $Omega^v$ for one of the three vertices $v$ of $tau$.
  So $Y = 0$.
]

== Absorbing a normalized chain <sec-abs>

#proposition[
  Let $Y in C_2 (X_T; Lambda^2 W)$ satisfy (i) and (ii). Then there are
  $Theta(F) in Lambda^2 W_F$ for all facets $F$ such that, for the $3$-chain
  $Theta = sum_F Theta(F) dot F$,
  $ (Y - partial Theta)(tau) in Lambda^2 W_G quad "for every triangle" tau "of every" 2"-face" G . $
] <prop-abs>

#proof[
  By @lem-norm, $Y(tau) in W_G and W$ for all $tau subset G$.

  _Step 1 (the link of a vertex)._ Fix a vertex $v$, let $U = W \/ vb(V)_v$, and let
  $pr : Lambda^2 W -> Lambda^2 U$ be the map induced by the projection $W -> U$; its kernel is
  $vb(V)_v and W$. For the triangles $tau in.rev v$ put $eta(tau) = pr(Y(tau))$. The facets,
  triangles and bars of $X_T$ that contain $v$, with the incidence numbers $[F : tau]$ and
  $[tau : v a]$ of $X_T$, form a complex
  $ plus.o.big_(F in.rev v) bb(R) -> plus.o.big_(tau in.rev v) bb(R) -> plus.o.big_("bars" v a) bb(R) . $
  It is a complex, because all triangles of $F$ that contain the bar $v a$ contain $v$, so the
  relation $partial partial = 0$ of $X_T$ at the pair $(F, v a)$ is a relation of this complex.
  Its $0$-cells and $1$-cells form a graph $Gamma$: the edge graph of the vertex figure $Q_v$
  with subdivided edges (the nodes are the bars $v a$; a triangle ${v, a, c}$ joins the nodes
  $a$ and $c$). We orient all bars at $v$ away from $v$, as in the proof of @prop-aligned; then
  $[tau : v a] = -[tau : v c]$ for $tau = {v, a, c}$, so the second map is the boundary map of the oriented graph $Gamma$. $Gamma$ is a connected graph drawn on the $2$-sphere $partial Q_v$, and its
  faces are the facets $F in.rev v$. The boundary of $F$ in this complex has the coefficients
  $plus.minus 1$ on the edges of $Gamma$ around the face $F$ and is a cycle; so it is
  $plus.minus$ the boundary circuit of the face. The cycle space of a connected plane graph is spanned by the boundary circuits of its faces. So the complex is exact in the middle. By (i),
  $sum_(tau in.rev v a) [tau : v a] Y(tau) in bb(R) dot vb(V)_v and vb(V)_a subset vb(V)_v and W$,
  so $eta$ is a $1$-cycle with coefficients in $Lambda^2 U$. Hence there are
  $Theta_v (F) in Lambda^2 U$, $F in.rev v$, with
  $ eta(tau) = [F : tau] Theta_v (F) + [F' : tau] Theta_v (F') = [F : tau] dot (Theta_v (F) - Theta_v (F')) $ <eq-link>
  for $tau subset F inter F'$, $v in tau$,
  and the right side does not change if one element of $Lambda^2 U$ is subtracted from all
  $Theta_v (F)$.

  _Step 2 (the strains in the link vanish)._ For a facet $F in.rev v$ let
  $h_F in U^* = ann vb(V)_v$ be the form induced by $H_F$, and
  $psi_F = iota_(h_F) Theta_v (F) in ker h_F subset U$. Let $F_p, F_q$ be two facets through a
  common edge $e = v a$, and let $F_p = F^0, ..., F^r = F_q$ be a path around $e$, crossing the
  triangles $tau^s$ at $e$; these contain $v$. The form $H_p and H_q$ vanishes on
  $vb(V)_v and W$ and induces $h_p and h_q$ on $Lambda^2 U$. By (ii) and @eq-link,
  $ 0 &= sum_s [F^s : tau^s] ip(eta(tau^s), h_p and h_q)
       = sum_s ip(Theta_v (F^s) - Theta_v (F^(s-1)), h_p and h_q) \
      &= ip(Theta_v (F_q) - Theta_v (F_p), h_p and h_q) = - ( h_p (psi_q) + h_q (psi_p) ) . $
  The forms $h_F$, $F in.rev v$, span the extreme rays of the dual of the cone over $Q_v$, a
  pointed cone in $U^*$ over the polar of $Q_v$; two of them lie in a common $2$-face of the
  polar if and only if the two facets contain a common edge $v a$. So @lem-coneforms (2),
  applied with $E = U^*$, the vectors $h_F$ and $psi_F in ann h_F subset E^* = U$, gives
  $beta_v in Lambda^2 U$ with $psi_F = iota_(h_F) beta_v$ for all $F in.rev v$. Replace
  $Theta_v (F)$ by $Theta_v (F) - beta_v$. Then $iota_(h_F) Theta_v (F) = 0$, that is, by
  @eq-contraction,
  $ Theta_v (F) in Lambda^2 (ker h_F) = Lambda^2 (W_F \/ vb(V)_v) quad "for every facet" F in.rev v . $

  _Step 3 (classes on the $2$-faces)._ Let $tau subset G = F inter F'$. Since
  $W_G and W = Lambda^2 W_F + Lambda^2 W_(F')$ (the dimensions are $9 = 6 + 6 - 3$, with
  $Lambda^2 W_F inter Lambda^2 W_(F') = Lambda^2 W_G$), we can write $Y(tau) = y_F + y_(F')$ with
  $y_F in Lambda^2 W_F$ and $y_(F') in Lambda^2 W_(F')$, unique modulo $Lambda^2 W_G$. Put
  $ Xi_G^F = [F : tau] dot y_F mod Lambda^2 W_G quad in Lambda^2 W_F \/ Lambda^2 W_G . $
  It does not depend on $tau subset G$: for the two triangles $tau, tau'$ at a diagonal $d$, (i)
  gives $[tau : d] Y(tau) + [tau' : d] Y(tau') in Lambda^2 W_G$, and multiplying by
  $[F : tau] [tau : d]$ and using @lem-inc (3) we get
  $[F : tau] Y(tau) - [F : tau'] Y(tau') in Lambda^2 W_G$; the decomposition of
  $(W_G and W) \/ Lambda^2 W_G$ into $Lambda^2 W_F \/ Lambda^2 W_G$ and
  $Lambda^2 W_(F') \/ Lambda^2 W_G$ is direct, so the components in the first summand agree.

  Now let $v$ be a vertex of $tau$, and let $tilde(Theta)_v (F) in Lambda^2 W_F$ and
  $tilde(Theta)_v (F') in Lambda^2 W_(F')$ be lifts of $Theta_v (F)$ and $Theta_v (F')$ (Step 2).
  Applying $pr$ to $Y(tau) = y_F + y_(F')$ and comparing with @eq-link,
  $ pr( y_F - [F : tau] tilde(Theta)_v (F) ) + pr( y_(F') - [F' : tau] tilde(Theta)_v (F') ) = 0 . $
  The first term lies in $Lambda^2 (W_F \/ vb(V)_v)$, the second in
  $Lambda^2 (W_(F') \/ vb(V)_v)$; so both lie in the intersection
  $Lambda^2 (W_G \/ vb(V)_v) = pr(Lambda^2 W_G)$. The kernel of $pr$ on $Lambda^2 W_F$ is
  $vb(V)_v and W_F$. Hence, for every $2$-face $G$ of $F$ through $v$,
  $ Xi_G^F equiv tilde(Theta)_v (F) quad "modulo" Lambda^2 W_G + vb(V)_v and W_F , $ <eq-classes>
  with an element $tilde(Theta)_v (F)$ that depends on $v$ and $F$ only.

  _Step 4 (the facet)._ Fix a facet $F$. For a $2$-face $G subset F$ let $h_G in W_F^*$ be the
  restriction of the form of the other facet through $G$ (F2). The $h_G$ span the extreme rays
  of the dual of the cone over $F$ in $W_F$, a pointed cone in $W_F^*$ over the polar of the
  $3$-polytope $F$; two of them lie in a common $2$-face of the polar if and only if $G$ and
  $G'$ have a common vertex. Put $psi_G = iota_(h_G) Xi_G^F in ker h_G subset W_F$; this is well
  defined because $iota_(h_G)$ vanishes on $Lambda^2 W_G = Lambda^2 (ker h_G)$. For two
  $2$-faces $G, G'$ of $F$ and lifts $xi_G, xi_(G') in Lambda^2 W_F$ of $Xi_G^F, Xi_(G')^F$ the
  strain is
  $ h_(G') (psi_G) + h_G (psi_(G')) = ip(xi_G - xi_(G'), h_G and h_(G')) . $
  If $G$ and $G'$ have a common vertex $v$, then by @eq-classes
  $xi_G - xi_(G') in Lambda^2 W_G + Lambda^2 W_(G') + vb(V)_v and W_F$, and $h_G and h_(G')$
  vanishes on all three spaces. So all strains of @lem-coneforms (2) vanish (with $E = W_F^*$
  and the vectors $h_G$), and there is $Theta(F) in Lambda^2 W_F$ with
  $iota_(h_G) (xi_G - Theta(F)) = 0$, that is, $Xi_G^F equiv Theta(F)$ modulo $Lambda^2 W_G$, for
  all $G subset F$. Then, for $tau subset G = F inter F'$,
  $ (Y - partial Theta)(tau) = ( y_F - [F : tau] Theta(F) ) + ( y_(F') - [F' : tau] Theta(F') ) in Lambda^2 W_G , $
  which is the claim.
]

== Proof of @thm-perfect <sec-proof-perfect>

#proof[
  Let $L in S(P)$ with $lk(L, M) = 0$ for all $M$, represented in $S_T (P)$ (@lem-tri).
  @lem-bound gives $Y$ with $partial Y = z_L^T$ and (i), (ii). @prop-abs gives $Theta$ such that
  $Y' = Y - partial Theta$ has values in $Lambda^2 W_G$ on the triangles of $G$; and
  $partial Y' = z_L^T in cal(A)$. By @prop-aligned, $Y' = 0$. So $z_L^T = 0$ and $L = 0$. This
  proves that the left kernel of $lk_P$ is $0$ for every $4$-polytope $P$, hence
  $dim S(P) <= dim S(P^*)$. Applied to the cone $C^or$ over $P^*$ it shows that the left kernel
  of $lk_(P^*) : S(P^*) times S(P) -> orl(W)$ is $0$, hence $dim S(P^*) <= dim S(P)$. So the
  injective map $S(P) -> Hom(S(P^*), orl(W))$ is bijective, and $lk_P$ is perfect.
]

@thm-sym was not used; with it, the right kernel of $lk_P$ is the left kernel of $lk_(P^*)$
directly. The inputs are @thm-alex for the polars of the vertex figures and of the facets, and
@thm-cauchy for the vertex figures, of $P$ and of $P^*$.

== The rigidity of Kalai's framework <sec-rig>

Two propositions of the proof, Propositions #ref(<prop-aligned>, supplement: none) and #ref(<prop-abs>, supplement: none), have a second consequence: the
infinitesimal rigidity of Kalai's framework of every convex $4$-polytope, first in the form for
cones (@cor-rig) and then for points and velocities (@cor-whiteley). This is the theorem of Whiteley that is quoted in @sec-stress, for $d = 4$. @cor-rig is used in
the proof of @cor-whiteley and nowhere else, and @cor-whiteley is not used in any other proof;
the proof of @prop-equiv uses the identity @eq-equiv-strain. The proofs of the two corollaries use neither @thm-well nor @thm-sym nor
@thm-perfect.

#corollary[
  Let $C subset W$ be a cone over a convex $4$-polytope $P$.
  + Let $psi_j in ker H_j subset W$, $j = 1, ..., m$, be such that
    $H_(j') (psi_j) + H_j (psi_(j')) = 0$ for all admissible pairs ${j, j'}$ of facets. Then
    there is exactly one $beta in Lambda^2 W$ with $psi_j = iota_(H_j) beta$ for all $j$.
  + Let $phi_i in ann vb(V)_i subset W^*$, $i = 1, ..., n$, be such that
    $phi_i (vb(V)_k) + phi_k (vb(V)_i) = 0$ for all admissible pairs ${i, k}$ of vertices. Then
    there is exactly one $beta in Lambda^2 W^*$ with $phi_i = iota_(vb(V)_i) beta$ for all $i$.
] <cor-rig>

#proof[
  (1) Fix a triangulation $T$ of the $2$-faces of $P$. Let $Theta in C_3 (X_T; Lambda^2 W)$ be
  any $3$-chain, and put $psi_j = iota_(H_j) Theta(F_j) in ker H_j$. Let $b = (j, j')$ be an
  ordered admissible pair of facets and $c_b$ the cochain @eq-cb for a path and for crossing
  triangles. Since $delta c_b = (H_j and H_(j')) (F_(j')^or - F_j^or)$ (@sec-triform),
  $ ip(partial Theta, c_b) = ip(Theta(F_(j')) - Theta(F_j), H_j and H_(j'))
    = - ( H_(j') (psi_j) + H_j (psi_(j')) ) : $ <eq-equiv-strain>
  by @eq-contraction, $ip(Theta(F_j), H_j and H_(j')) = H_(j') (iota_(H_j) Theta(F_j)) = H_(j') (psi_j)$
  and
  $ip(Theta(F_(j')), H_j and H_(j')) = - ip(Theta(F_(j')), H_(j') and H_j) = - H_j (psi_(j'))$.

  Now let $(psi_j)_j$ be a family as in (1). Choose $vb(zeta)_j in W$ with
  $H_j (vb(zeta)_j) = 1$ and let $Theta$ be the $3$-chain with
  $Theta(F_j) = - psi_j and vb(zeta)_j$, as in the proof of @lem-bound; then
  $iota_(H_j) Theta(F_j) = - H_j (psi_j) vb(zeta)_j + H_j (vb(zeta)_j) psi_j = psi_j$. The chain
  $Y = partial Theta$ satisfies (i), because $partial Y = 0 in cal(A)$, and it satisfies (ii) by
  @eq-equiv-strain and the hypothesis. By @prop-abs there is a $3$-chain $Theta'$ with
  $Theta'(F) in Lambda^2 W_F$ for every facet $F$ such that $Y' = Y - partial Theta'$ has the
  values $Y'(tau) in Lambda^2 W_G$ on the triangles $tau$ of every $2$-face $G$; and
  $partial Y' = 0 in cal(A)$. So $Y' = 0$ by @prop-aligned, that is,
  $partial (Theta - Theta') = 0$. A $3$-cycle of $X_T$ has the same value on all facets: the
  chains with the same value on all facets are cycles by @lem-inc (2), they form a space of
  dimension $10 = dim Lambda^2 W$, and by @lem-inc (1) the space of the $3$-cycles is the third
  homology of the $3$-sphere with coefficients in $Lambda^2 W$, which has this dimension. Hence
  there is $beta in Lambda^2 W$ with $Theta(F_j) = Theta'(F_j) + beta$ for all $j$, and
  $ psi_j = iota_(H_j) Theta'(F_j) + iota_(H_j) beta = iota_(H_j) beta , $
  because $Lambda^2 W_(F_j) = Lambda^2 (ker H_j)$ is the kernel of $iota_(H_j)$, by
  @eq-contraction. Uniqueness: if $iota_(H_j) beta = 0$ for all $j$, then
  $ip(beta, H_j and H_(j')) = H_(j') (iota_(H_j) beta) = 0$ for all $j, j'$, and the
  $H_j and H_(j')$ span $Lambda^2 W^*$, because the $H_j$ span $W^*$; so $beta = 0$.

  (2) This is (1) for the dual cone $C^or subset W^*$. By @sec-cones, $C^or$ is a cone over the
  convex $4$-polytope $P^*$, its extreme rays are spanned by the $H_j$, and its facet forms are
  the $vb(V)_i$, read as elements of $W = W^(**)$. The kernel of $vb(V)_i$ in $W^*$ is $ann vb(V)_i$. The facet of $P^*$ with the
  form $vb(V)_i$ is $i^*$, and two facets $i^*, k^*$ of $P^*$ contain a common edge $G^*$ of
  $P^*$ if and only if the vertices $i, k$ lie in the $2$-face $G$ of $P$; so the admissible
  pairs of facets of $P^*$ are the admissible pairs of vertices of $P$. Statement (1) was proved
  for every cone over every convex $4$-polytope, in particular for $C^or$, and for $C^or$ it is
  statement (2).
]

Statement (2) is @lem-coneforms (2) one dimension higher: the pairs are again the pairs of
vertices in a common $2$-face, not in a common facet. Statement (1) is the same statement for
the dual cone. The next corollary translates statement (2) to the points of a polytope in
$bb(R)^4$ and counts.

#known("Corollary", "Whiteley [Whi84]; in this form Kalai [Kal87]")[
  Let $P subset bb(R)^4$ be a convex $4$-polytope with the vertices $vb(w)_1, ..., vb(w)_n$, and
  let $T$ be a triangulation of its $2$-faces.
  + Kalai's framework of $P$ for $T$ is infinitesimally rigid: if velocities
    $vb(u)_i in bb(R)^4$ satisfy $(vb(u)_i - vb(u)_k) dot (vb(w)_i - vb(w)_k) = 0$ for every bar
    $i k$ of $T$, then there are a skew-symmetric $4 times 4$ matrix $N$ and a vector
    $vb(t) in bb(R)^4$ with $vb(u)_i = N vb(w)_i + vb(t)$ for all $i$.
  + $dim S(P) = dim S_T (P) = g_2 (P)$, the number @eq-intro-g2. Here $S(P)$ and $S_T (P)$ are
    formed for any cone over $P$.
] <cor-whiteley>

#proof[
  _The cone._ Let $W = bb(R)^4 times bb(R)$ and $vb(V)_i = (vb(w)_i, 1)$, as in @sec-stress.
  These vectors span the extreme rays of a cone $C$ over $P$. Let $C' subset W'$ be another cone
  over $P$: there are an affine hyperplane $A subset W'$ not through $vb(0)$ and an affine
  isomorphism $a : bb(R)^4 -> A$ with $a(P) = C' inter A$. The linear map $g : W -> W'$ with
  $g(vb(x), 1) = a(vb(x))$ is an isomorphism with $g C = C'$, and the vectors on the extreme
  rays of $C'$ are $lambda_i g vb(V)_i$ with $lambda_i > 0$. The matrices of $Sfull (P)$ are
  unchanged by $g$ and transported by $L_(i k) -> L_(i k) \/ (lambda_i lambda_k)$ under the
  rescaling (@sec-stress); this preserves the supports, hence the spaces $Planar(G)$, $S_T (P)$
  and $S(P)$ and their dimensions. So it suffices to prove (2) for $C$.
  
  _Step 1 (velocities and forms)._ By @lem-velocities with $d = 4$, $vb(p)_i = vb(w)_i$ and
  $vb(x)_i = vb(V)_i$, the families of velocities $vb(u)_i in bb(R)^4$ correspond to the families
  $(phi_i)_i$ in $plus.o.big_i ann vb(V)_i$, the strain $phi_i (vb(V)_k) + phi_k (vb(V)_i)$ of a pair
  vanishes if and only if the velocities preserve the distance of $vb(w)_i$ and $vb(w)_k$ to first
  order, and the trivial motions correspond to the families $(iota_(vb(V)_i) beta)_i$,
  $beta in Lambda^2 W^*$, a space of dimension $10$.

  _Step 2 (from the bars to all admissible pairs)._ Let $L in Sfull (P)$ and
  $phi_i in ann vb(V)_i$ for all $i$. Then
  $ sum_({i, k}) L_(i k) ( phi_i (vb(V)_k) + phi_k (vb(V)_i) )
    = sum_i phi_i ( sum_(k != i) L_(i k) vb(V)_k ) = - sum_i L_(i i) phi_i (vb(V)_i) = 0 , $ <eq-stress-strain>
  the first sum over the unordered admissible pairs of vertices, each taken once (the same
  computation as in the proof of @lem-bound). Now let $(phi_i)_i$ have strain $0$ on every bar
  of $T$, and let $c = {i, k}$ be a chord of a $2$-face $G$ that is not a bar of $T$. By fact
  (P2) of the proof of @lem-tri there is a planar stress $L^c in Planar(G)$ that is
  supported on $c$, on the bars of $T$ in $G$ and on the diagonal, with $L^c_(i k) != 0$. In
  @eq-stress-strain for $L^c$ all terms of bars vanish, and what remains is
  $L^c_(i k) ( phi_i (vb(V)_k) + phi_k (vb(V)_i) ) = 0$. So the strain of $c$ is $0$, and
  $(phi_i)_i$ has strain $0$ on all admissible pairs of vertices. In terms of velocities:
  velocities that preserve the lengths of the bars of a triangulated convex polygon to first
  order preserve the lengths of all its chords to first order (their components in the plane of
  the polygon form an infinitesimal isometry of this plane, because the triangulated polygon is
  infinitesimally rigid in its plane). So the framework with a bar for every admissible pair and
  Kalai's framework for any triangulation have the same infinitesimal motions.

  _Step 3 (rigidity)._ Let the velocities $vb(u)_i$ be as in (1). By @eq-strain-points the
  family $(phi_i)_i$ of Step 1 has strain $0$ on the bars of $T$, and by Step 2 on all admissible
  pairs. By @cor-rig (2), $phi_i = iota_(vb(V)_i) beta$ with $beta in Lambda^2 W^*$, and by
  Step 1, $vb(u)_i = N vb(w)_i + vb(t)$. This is (1); the triangulation $T$ was arbitrary.

  _Step 4 (the count)._ Consider the linear map
  $ strm_(P, T) : plus.o.big_i ann vb(V)_i -> bb(R)^"bars" , quad
    (phi_i)_i |-> ( phi_i (vb(V)_k) + phi_k (vb(V)_i) )_("bars" i k) . $
  By Step 1 it is, up to the sign and the bijection $vb(u) |-> (phi_i)_i$, the rigidity map of Kalai's framework, which
  sends $vb(u)$ to the numbers $(vb(u)_i - vb(u)_k) dot (vb(w)_i - vb(w)_k)$ at the bars $i k$. Its
  source has the dimension $4 n = 4 f_0$. Its kernel consists of the families
  $(iota_(vb(V)_i) beta)_i$: these have strain $beta(vb(V)_i, vb(V)_k) + beta(vb(V)_k, vb(V)_i) = 0$
  on all pairs, and every element of the kernel is of this form by Step 2 and @cor-rig (2). By
  Step 1 the kernel has dimension $10$, so the rank of $strm_(P, T)$ is $4 f_0 - 10$. For a symmetric
  matrix $L$ that is supported on the bars of $T$,
  $sum_("bars" i k) L_(i k) strm_(P, T) (phi)_(i k) = sum_i phi_i ( sum_(k != i) L_(i k) vb(V)_k )$,
  and this vanishes for all $(phi_i)_i$ if and only if
  $sum_(k != i) L_(i k) vb(V)_k in bb(R) vb(V)_i$ for all $i$ (the $phi_i$ range independently
  over $ann vb(V)_i$), that is, if and only if $L$ extends by diagonal entries to an element of
  $S_T (P)$; the extension is unique. So $S_T (P)$ is the annihilator of the image of $strm_(P, T)$,
  and $dim S_T (P)$ is the number of bars minus $4 f_0 - 10$. A $2$-face $G$ with $t_G$
  vertices has $t_G - 3$ diagonals in $T$, and $sum_G t_G = f_(0 2)$; so there are
  $f_1 + f_(0 2) - 3 f_2$ bars, and
  $ dim S_T (P) = f_1 + f_(0 2) - 3 f_2 - 4 f_0 + 10 = g_2 (P) . $
  Finally $S_T (P) -> S(P)$ is an isomorphism (@lem-tri (2)).
]

@cor-whiteley is the theorem of Whiteley of @sec-stress for $d = 4$, in the form in which it is
quoted there. It is derived here from Propositions #ref(<prop-aligned>, supplement: none) and #ref(<prop-abs>, supplement: none), applied to the cone $C^or$;
the proofs of these propositions use @thm-cauchy, @thm-alex, @lem-norm, the facts of
@sec-setting and the standard fact on the cycle space of a plane graph, and the proof of
@cor-whiteley uses in addition @lem-tri; none of them uses a statement on the rigidity of
$4$-polytopes or a count of their stresses. We do not claim that this
is a new proof of that theorem, and we obtain nothing for dimensions $d != 4$. Deducing the
rigidity of a $4$-polytope from the rigidity of its facets and of its vertex figures and from the
theorem of Cauchy and Dehn is the classical induction on the dimension: Kalai describes
Whiteley's proof as an inductive argument of this kind, which seems to be quite old
[Kal87, pp. 134–135]. The proof above uses @thm-alex for the facets and the vertex figures of $P$
and @thm-cauchy for the polars of its facets.

== Variants of the proof <sec-variants>

*Simple facets.* If all facets of $P$ are simple $3$-polytopes, @prop-abs has a shorter proof. It rests on
the following observation, in which $Xi_G^F$ and $h_G$ are as in Steps 3 and 4 of the proof of
@prop-abs. The classes $Xi_G^F$ are defined in the first paragraph of Step 3, which uses only
@lem-norm and (i).

#lemma[
  Let $Y in C_2 (X_T; Lambda^2 W)$ satisfy (i) and (ii), let $F$ be a facet that is a simple
  $3$-polytope, let $G, G'$ be two different $2$-faces of $F$ with a common vertex $v$, and let
  $xi_G, xi_(G') in Lambda^2 W_F$ be lifts of $Xi_G^F$ and $Xi_(G')^F$. Then
  $ip(xi_G - xi_(G'), h_G and h_(G')) = 0$.
] <lem-simple>

#proof[
  Exactly three edges and three $2$-faces of $F$ contain $v$, and every one of
  these $2$-faces contains two of the edges; so $G inter G'$ is an edge $e$. Let $F'$ and $F''$
  be the other facets through $G$ and through $G'$. They are different, because
  $F inter F' = G != G'$, and $F', F, F''$ is a path around $e$. Let it cross the triangles
  $tau subset G$ and $tau' subset G'$ at $e$. Write $Y(tau) = y_F + y_(F')$ and
  $Y(tau') = tilde(y)_F + tilde(y)_(F'')$ with $y_F, tilde(y)_F in Lambda^2 W_F$, $y_(F') in Lambda^2 W_(F')$,
  $tilde(y)_(F'') in Lambda^2 W_(F'')$; then $xi_G = [F : tau] y_F$ and $xi_(G') = [F : tau'] tilde(y)_F$
  are lifts of $Xi_G^F$ and $Xi_(G')^F$; the number in question does not depend on the lifts, since $h_G and h_(G')$ vanishes on
  $Lambda^2 W_G$ and on $Lambda^2 W_(G')$. The form $H_(F') and H_(F'')$ vanishes on
  $Lambda^2 W_(F')$ and on $Lambda^2 W_(F'')$, and its restriction to $Lambda^2 W_F$ is
  $h_G and h_(G')$. Condition (ii) for the pair $(F', F'')$ and this path, with
  $[F'' : tau'] = -[F : tau']$ (@lem-inc (2)), gives
  $ 0 = [F : tau] ip(Y(tau), H_(F') and H_(F'')) + [F'' : tau'] ip(Y(tau'), H_(F') and H_(F''))
      = ip(xi_G - xi_(G'), h_G and h_(G')) , $
  which is the claim.
]

The number in @lem-simple is the strain $h_(G') (psi_G) + h_G (psi_(G'))$ of Step 4. So, if all facets are
simple, Steps 1 and 2 and the second paragraph of Step 3, which serve to derive this relation from
@eq-classes, are not needed, and the rest of Step 4 is unchanged. Moreover the polar of a simple
$3$-polytope is simplicial; two of its vertices lie in a common $2$-face only if they are joined by
an edge, and @thm-alex for a simplicial polytope says that its edge framework is infinitesimally
rigid. This is Dehn's theorem ([Deh16]; we read it as [Pak10, Thm 32.1] and [Izm14, Thm 3.4]).

If $P$ is simplicial or simple, the facets of $P$ and of $P^*$ are simple. So in these two cases
the proof of @thm-perfect uses only Dehn's theorem, for the polars of the facets, and @thm-cauchy,
for the vertex figures (through @lem-nodes in @prop-aligned), of $P$ and of $P^*$. These
vertex figures are simplicial $3$-polytopes (if $P$ is simplicial, those of $P$ are simplicial and
those of $P^*$ are tetrahedra; if $P$ is simple, the other way round), and for a simplicial
$3$-polytope @thm-cauchy is again Dehn's theorem: its edge graph has $3 f_0 - 6$ edges, so it has
no non-zero self-stress if and only if it is infinitesimally rigid. So in these two cases the
whole proof of @thm-perfect uses Dehn's theorem only.

In general a facet has $2$-faces $G, G'$ with only a vertex $v$ in common. No path of (ii) crosses
both, and the relation @eq-classes between $Xi_G^F$ and $Xi_(G')^F$ is supplied by Steps 1 and 2,
which read condition (i) modulo $vb(V)_v and W$.

#remark(name: "the pairs of non-adjacent facets are needed")[
  If (ii) is required only for adjacent facets, the conclusion of @prop-abs fails in computed examples, the
  first being the bipyramid over the cuboctahedron. The dimensions were computed modulo a prime
  (@sec-computations), so this is strong evidence and not a proof over $bb(R)$.
] <rem-nonadjacent>

*An equivalent form.* Let $cal(Y) subset C_2 (X_T; Lambda^2 W)$ be the space of the chains with (i) and
(ii), and let $cal(Y)_0$ be the space of the boundaries $partial Theta$ of the $3$-chains $Theta$ with
$Theta(F) in Lambda^2 W_F$ for every facet $F$.

#proposition[
  + $cal(Y) = cal(Y)_0$ and $dim cal(Y) = 6 f_3$, where $f_3$ is the number of facets of $P$.
  + For a given cone, the inclusion $cal(Y) subset cal(Y)_0$ is equivalent to the following two
    statements together: the left kernel of $lk_P$ is $0$; and
    - *(Rig)* the statement (1) of @cor-rig holds for this cone: every family $(psi_j)_j$ with
      $psi_j in ker H_j subset W$ and $H_(j') (psi_j) + H_j (psi_(j')) = 0$ for all admissible
      pairs ${j, j'}$ of facets is of the form $psi_j = iota_(H_j) beta$ with one
      $beta in Lambda^2 W$.
] <prop-equiv>

#proof[
  (1) $cal(Y)_0 subset cal(Y)$: let $Theta(F) in Lambda^2 W_F$ for all $F$. Then
  $partial partial Theta = 0 in cal(A)$, and
  $ip(partial Theta, c_b) = ip(Theta(F_(j')) - Theta(F_j), H_j and H_(j')) = 0$ for every
  $b = (j, j')$ and every path, because $delta c_b = (H_j and H_(j')) (F_(j')^or - F_j^or)$ and
  $H_j and H_(j')$ vanishes on $Lambda^2 W_(F_j)$ and on $Lambda^2 W_(F_(j'))$. The dimension:
  the $3$-cycles of $X_T$ are the chains with the same value $beta$ on
  all facets (@lem-inc (1), (2); see the proof of @cor-rig); if such a chain has $beta in Lambda^2 W_F$ for all $F$, then
  $beta in Lambda^2 (inter.big_F W_F)$ (@sec-ext, applied repeatedly), and this space is $0$ because the forms
  $H_j$ span $W^*$. So $partial$ is injective on
  $plus.o.big_F Lambda^2 W_F$, and $dim cal(Y)_0 = 6 f_3$.
  $cal(Y) subset cal(Y)_0$: for $Y in cal(Y)$, @prop-abs gives $Theta$ with
  $Theta(F) in Lambda^2 W_F$ such that $Y' = Y - partial Theta$ has the values
  $Y'(tau) in Lambda^2 W_G$, and $partial Y' = partial Y in cal(A)$; so $Y' = 0$ by
  @prop-aligned.

  (2) This part uses neither @prop-abs nor @prop-aligned. For a $3$-chain $Theta$
  put $psi_j = iota_(H_j) Theta(F_j) in ker H_j$. Then @eq-equiv-strain holds (it is proved in
  the first paragraph of the proof of @cor-rig for every $3$-chain),
  and $Theta(F_j) - beta in Lambda^2 W_(F_j)$ if and only if $psi_j = iota_(H_j) beta$. Every
  family $(psi_j)_j$ with $psi_j in ker H_j$ arises in this way, for instance from
  $Theta(F_j) = - psi_j and vb(zeta)_j$ as in the proof of @lem-bound. Assume
  $cal(Y) subset cal(Y)_0$. If $lk(L, M) = 0$ for all $M$, then @lem-bound gives
  $Y in cal(Y)$ with $partial Y = z_L^T$; since $Y in cal(Y)_0$ is a boundary,
  $z_L^T = partial Y = 0$ and $L = 0$.
  If $(psi_j)_j$ is a family as in (Rig) and $Theta$ a $3$-chain with
  $iota_(H_j) Theta(F_j) = psi_j$, then $partial Theta$ satisfies (i), because $partial partial Theta = 0$, and (ii) by
  @eq-equiv-strain; so $partial Theta in cal(Y) subset cal(Y)_0$, that is,
  $partial Theta = partial Theta'$ with $Theta'(F) in Lambda^2 W_F$; the cycle
  $Theta - Theta'$ has the same value $beta$ on all facets, and
  $psi_j = iota_(H_j) (Theta'(F_j) + beta) = iota_(H_j) beta$. Conversely, assume that the
  left kernel is $0$ and that (Rig) holds, and let $Y in cal(Y)$. Then
  $partial Y in cal(A) inter Z_1$ is $z_L^T$ for some $L in S_T (P)$ (@sec-triform), and
  $lk_o (L, M) = ip(Y, c_M^T) = sum_b M_b ip(Y, c_b) = 0$ for all $M$ by @lem-triform and
  (ii). So $L = 0$ and $partial Y = 0$, and $Y = partial Theta$ for a $3$-chain $Theta$
  (@lem-inc (1)). By (ii) and @eq-equiv-strain the family $psi_j = iota_(H_j) Theta(F_j)$ is as
  in (Rig), so $psi_j = iota_(H_j) beta$, and
  $Y = partial (Theta - beta dot sum_F F) in cal(Y)_0$.
]

The equality $cal(Y) = cal(Y)_0$ for $P$ and for $P^*$ contains @thm-perfect, and the proof in
@sec-proof-perfect uses the inclusion $cal(Y) subset cal(Y)_0$ for $P$ and for $P^*$. The same
inclusion contains (Rig), and the proof of @cor-rig (1) is this implication, written with the two
propositions in place of the inclusion. Statement (Rig) is @cor-rig (2) for the cone $C^or$. By
Steps 1 and 2 of the proof of @cor-whiteley, applied to a section of $C^or$ (both the hypothesis
and the conclusion of (Rig) are invariant under linear isomorphisms and under positive rescalings
of the $H_j$, with $psi_j -> lambda_j psi_j$), it says that Kalai's framework of this section, a
polar polytope $P^*$, is infinitesimally rigid for every triangulation $T^*$.
