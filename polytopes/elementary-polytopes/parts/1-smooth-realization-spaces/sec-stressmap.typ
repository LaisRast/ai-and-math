#import "notation.typ": *

= The stress map <p1-sec-elem-stressmap>

Throughout this section $P subset bb(R)^d$ is a $d$-polytope with the notation $vb(V)_i$, $H_j$, $U_j$ of @p1-sec-elem-framework, and we
fix once and for all a triangulation of its $2$-faces without new vertices; the bars, Kalai's
framework and $S(P)$ refer to it. The plan is as follows. By the facet condition, the
column of an incidence stress $omega$ at a facet $F_j$ is a linear dependency of the vectors
of $F_j$; together with a vector $vb(Z)$ it defines a load on the vertices of $F_j$, which the
bars of $F_j$ balance in exactly one way, by a matrix $L_j (alpha, vb(Z))$ (@p1-lem-elem-facet).
Summing over the facets gives, for every skew map $A$, a self-stress $s(omega, A)$ of $P$
(@p1-prop-elem-stress). The proofs in @p1-sec-elem-main use only the skew maps $A = vb(V)_p and vb(X)$;
for them the coefficients of $s(omega, A)$ on the bars at $p$ are computed by the vertex test
(@p1-lem-elem-vertex), in terms of the matrices $Lambda^(j,p)$ and the forms $phi_(p k)$.

*Stresses of cones.* The conditions @p1-eq-hom-pre use only the vectors $vb(V)_i$ and the forms
$H_j$, and we need them for cones as well. Let $cal(Q)$ be the combinatorial type of a
$k$-polytope. A _cone over_ $cal(Q)$ is a pair $K = (vb(V), H)$ of a family of vectors
$vb(V)_i in bb(R)^(k+1)$, one for every vertex of $cal(Q)$, and a family of linear forms $H_j$ on
$bb(R)^(k+1)$, one for every facet, such that $H_j (vb(V)_i) = 0$ if $i in F_j$ and
$H_j (vb(V)_i) > 0$ otherwise. We write $XX(cal(Q))$ for the set of cones over $cal(Q)$ and
$Omega(K)$ for the space of solutions $omega$ of @p1-eq-hom-pre. A realization $Q$ of $cal(Q)$
with vertices $vb(q)_i$ gives the cone with the vectors $(vb(q)_i, 1)$ and the forms $H_j$ of
@p1-sec-faces, for which $Omega(K) = Omega(Q)$.

#lemma[
  Every cone $K = (vb(V), H)$ over $cal(Q)$ is obtained from the cone of a realization $Q$ of
  $cal(Q)$ by a linear change of coordinates and positive factors. In particular
  $dim Omega(K) = c(Q)$, and the $vb(V)_i$ span $bb(R)^(k+1)$.
] <p1-lem-elem-cone>

#proof[
  The form $ell = sum_j H_j$ is positive on every $vb(V)_i$, and every $H_j$ is positive on
  $vb(e) = sum_i vb(V)_i$, because every vertex misses a facet and every facet misses a vertex.
  Choose linear coordinates $(vb(y), t)$ on $bb(R)^(k+1)$ with $t = ell \/ ell(vb(e))$ and
  $vb(e) = (vb(0), 1)$. Then $vb(V)_i = lambda_i (vb(w)_i, 1)$ and
  $H_j (vb(y), t) = kappa_j (t - vb(b)_j dot vb(y))$ with $lambda_i = t(vb(V)_i) > 0$ and
  $kappa_j = H_j (vb(e)) > 0$, and $1 - vb(w)_i dot vb(b)_j = H_j (vb(V)_i) \/ (lambda_i kappa_j)$
  vanishes if $i in F_j$ and is positive otherwise. By @p1-prop-rzero-pre,
  $(vb(w), vb(b)) in R0(cal(Q))$. The statement on $Omega(K)$ is @p1-lem-inv-pre (1).
]

*Skew maps.* A linear map $A : (bb(R)^(d+1))^* -> bb(R)^(d+1)$ is _skew_ if
$H(A H') = - H'(A H)$ for all linear forms $H, H'$; in coordinates, $A$ is a skew-symmetric
matrix. Then $H(A H) = 0$. For $vb(X), vb(Y) in bb(R)^(d+1)$ let $vb(X) and vb(Y)$ be the skew map
$H |-> H(vb(Y)) vb(X) - H(vb(X)) vb(Y)$. This identifies the space of skew maps with
$Lambda^2 bb(R)^(d+1)$, of dimension $binom(d+1, 2)$.

*Resolution of a load in a facet.* For a facet $F = F_j$ we say that a matrix is _supported
on $F$_ if its entries $L_(i k)$ vanish unless $i, k in F$ and either $i = k$ or $i k$ is a
bar.

#lemma(name: "resolution in a facet")[
  Let $d >= 4$, let $F = F_j$ be an elementary facet of $P$ with $n_F$ vertices (any facet, if
  $d = 4$), and $U = U_j$. Let $alpha = (alpha_i)_(i in F)$ with $sum_i alpha_i vb(V)_i = 0$, and
  let $vb(Z) in U$. Then there is exactly one symmetric matrix $L = L_j (alpha, vb(Z))$ supported on
  $F$ with
  $ sum_k L_(i k) vb(V)_k = alpha_i vb(Z) quad "for all" i in F. $ <p1-eq-elem-res>
  It depends linearly on $alpha$ and on $vb(Z)$.
] <p1-lem-elem-facet>

#proof[
  By @p1-thm-rigid for the $(d-1)$-polytope $F$, whose homogeneous coordinates are the vectors
  $vb(V)_i in U$, the framework of $F$ has $(d-1) n_F - binom(d, 2) + g_2(cal(F)) = (d-1) n_F - binom(d, 2)$
  bars, and $S(F) = 0$. So the symmetric matrices supported on $F$ form a space of dimension
  $d n_F - binom(d, 2)$, and the linear map $L |-> (sum_k L_(i k) vb(V)_k)_(i in F)$ from this space
  to $U^(n_F)$ is injective, since its kernel is $S(F)$. Its image lies in the kernel of
  $ Psi : U^(n_F) -> Lambda^2 U, quad (vb(R)_i)_(i in F) |-> sum_i vb(V)_i and vb(R)_i, $
  because $sum_(i, k) L_(i k) vb(V)_i and vb(V)_k = 0$ for a symmetric $L$. The map $Psi$ is onto,
  because the $vb(V)_i$ span $U$; so its kernel has dimension $d n_F - binom(d, 2)$, and the image
  is all of $ker Psi$. Finally $(alpha_i vb(Z))_i in ker Psi$, since
  $sum_i vb(V)_i and alpha_i vb(Z) = (sum_i alpha_i vb(V)_i) and vb(Z) = 0$. Linearity follows from
  uniqueness.
]

#proposition(name: "stress map")[
  Let $d >= 4$ and suppose that all facets of $P$ are elementary (no condition if $d = 4$).
  For $omega in Omega(P)$ and a skew map $A$ put
  $ s(omega, A) = sum_j L_j (omega_(dot j), A H_j). $
  Then $s(omega, A) in S(P)$, and $s : Omega(P) times Lambda^2 bb(R)^(d+1) -> S(P)$ is bilinear.
] <p1-prop-elem-stress>

#proof[
  $A H_j in U_j$ because $H_j (A H_j) = 0$, and $omega_(dot j)$ is a dependency by the facet
  condition; so the summands are defined by @p1-lem-elem-facet. The sum is symmetric and vanishes
  outside the bars and the diagonal. The matrix $L_j (omega_(dot j), A H_j)$ has non-zero rows
  only at the vertices of $F_j$, so for every vertex $i$
  $ sum_k s(omega, A)_(i k) vb(V)_k = sum_(j : i in F_j) omega_(i j) A H_j
    = A (sum_j omega_(i j) H_j) = 0 $
  by the vertex condition.
]

In mechanical terms: a vector $vb(R) = (vb(r), rho) in bb(R)^(d+1)$ attached to the vertex $i$ stands
for the force $vb(r) - rho vb(w)_i$ acting on $vb(w)_i$. By the facet condition the forces
$omega_(i j) A H_j$ at the vertices of $F_j$, which are tangent to the hyperplane of $F_j$,
form an equilibrium load, and @p1-eq-elem-res says that the bars of $F_j$ balance it with the
tensions $L_(i k)$. By the vertex condition the loads of the facets through a vertex
cancel. So in the sum over all facets the loads disappear and the tensions remain.

*The vertex test.* For skew maps of the form $vb(V)_p and vb(X)$ the stress map can be evaluated at
the vertex $p$. If $p in F_j$, then $H_j (vb(V)_p) = 0$, so

$ (vb(V)_p and vb(X)) H_j = H_j (vb(X)) vb(V)_p: $

every vertex $i$ of $F_j$ is loaded with a multiple of $vb(V)_p$, a force pointing from $vb(w)_i$
towards $vb(w)_p$ (@p1-fig-elem-vertex). For $p in F_j$ put

$ Lambda^(j,p) = L_j (omega_(dot j), vb(V)_p). $

#lemma(name: "vertex test")[
  In the situation of @p1-prop-elem-stress let $omega in Omega(P)$ and let $p$ be a vertex.
  For every $vb(X) in bb(R)^(d+1)$ and every bar $p k$, the coefficient of
  $s(omega, vb(V)_p and vb(X))$ on $p k$ is $phi_(p k)(vb(X))$, where
  $ phi_(p k) = sum_(j : p, k in F_j) Lambda^(j,p)_(p k) H_j in (bb(R)^(d+1))^*. $
] <p1-lem-elem-vertex>

#proof[
  Let $A = vb(V)_p and vb(X)$. If $p in F_j$, then $A H_j = H_j (vb(X)) vb(V)_p$, so
  $L_j (omega_(dot j), A H_j) = H_j (vb(X)) Lambda^(j,p)$ by linearity. If $p in.not F_j$, this
  matrix has no entry in the row of $p$. Summing over $j$ gives the claim; the facets that
  contain $p$ but not $k$ do not contribute, since $Lambda^(j,p)$ is supported on $F_j$.
]

#figure(
  cetz.canvas(length: 1.25cm, {
    import cetz.draw: *
    let p = (0, 1.9)
    let A2 = (2.0, 1.6)
    let A3 = (1.0, 2.5)
    let B1 = (0, 0)
    let B2 = (2.0, -0.3)
    let B3 = (1.0, 0.6)
    let thin = (paint: gray, dash: "dashed", thickness: 0.5pt)
    line(B1, B3, stroke: thin)
    line(B2, B3, stroke: thin)
    line(A3, B3, stroke: thin)
    line(p, B3, stroke: (paint: blue, dash: "dashed", thickness: 0.8pt))
    line(p, B2, stroke: 0.8pt + blue)
    line(p, A2, A3, close: true, stroke: 0.9pt)
    line(p, B1, stroke: 0.9pt)
    line(B1, B2, stroke: 0.9pt)
    line(A2, B2, stroke: 0.9pt)
    for q in (A2, A3, B1, B2, B3) {
      let tip = (q.at(0) + 0.32 * (p.at(0) - q.at(0)), q.at(1) + 0.32 * (p.at(1) - q.at(1)))
      line(q, tip, stroke: 1pt + red, mark: (end: ">", fill: red))
    }
    vtx(p, name: $p$, anchor: "east")
    vtx(A2, name: $i$, anchor: "west")
    vtx(A3, name: none)
    vtx(B1, name: none)
    vtx(B2, name: none)
    vtx(B3, name: none)
    content((2.15, 1.15), text(size: 8pt, fill: red)[$H_j (vb(X)) omega_(i j) vb(V)_p$], anchor: "west")
  }),
  caption: [The stress map for $A = vb(V)_p and vb(X)$ at a facet $F_j$ through $p$, here a
    triangular prism whose faces through $p$ are triangulated as fans from $p$ (blue). Every
    vertex $i$ is loaded with the force $H_j (vb(X)) omega_(i j) vb(V)_p$, which points towards $p$
    (red).],
) <p1-fig-elem-vertex>

