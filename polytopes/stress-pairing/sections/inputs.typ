#import "../preamble.typ": *

= The two theorems on 3-polytopes <sec-inputs>

We prove @thm-cauchy and @thm-alex, starting from the combinatorial half of Cauchy's rigidity theorem.

*What is used without proof.* With this appendix the proof of @thm-main is complete up to the following
standard facts, which are named where they are used: the facts (F1) to (F4) and the description
of the dual cone in @sec-cones; that $X_0$ and $X_T$ are regular cell decompositions of a
$3$-sphere, and that the cellular chain complex of a regular cell complex computes its homology;
Euler's relation for $3$-polytopes and for connected plane graphs; that the cycle space of a
connected plane graph is spanned by the boundary circuits of its faces; and that a triangulated
convex polygon with $t$ vertices is infinitesimally rigid in its plane, with $2 t - 3$ independent
bars, and therefore resolves every equilibrium load in its plane. @cor-whiteley and @prop-ops use
no further facts of this kind.

#known("Lemma", "Cauchy's sign counting lemma")[
  Let the edges of a finite simple graph, drawn on the $2$-sphere without crossings, be labeled with $0$,
  $+$ and $-$ such that at every vertex either all labels are $0$ or there are at least four sign changes in
  the cyclic order of the edges with labels $!= 0$. Then all labels are $0$.
] <lem-sign>

#proof[
  This is Cauchy's argument, see also [Pak10, Lemma 26.5]. Suppose that not all labels are $0$. Delete the
  edges with the label $0$, and let $Gamma$ be a component, with at least one edge, of the graph that remains.
  Let $V, E, F$ be the numbers of its vertices, edges and faces. $Gamma$ is connected, so
  $V - E + F = 2$. At every vertex of $Gamma$ there are at least four sign changes, hence at least four
  edges. The boundary of a face $f$ is a closed walk of a length $k_f$, and
  $sum_f k_f = 2 E$. We have $k_f >= 3$: there are no loops, and a closed walk of length $2$ around a
  face of a simple graph runs along one edge on both sides, which is then the whole graph
  $Gamma$. A _corner_ of $Gamma$ is a pair of consecutive edges at a vertex. The corners at a vertex are the places
  where a sign change can occur, and every corner belongs to one step of the boundary walk of
  one face. The number of sign changes along a closed walk of length $k$ is even and at most $k$, and
  for $k >= 3$ this gives at most $2 k - 4$: for $k = 3$ it is at most $2$, and for $k >= 4$ we
  have $k <= 2 k - 4$. Counting the sign changes at the vertices and in the faces gives
  $ 4 V <= sum_f (2 k_f - 4) = 4 E - 4 F = 4 V - 8 , $
  a contradiction.
]

#lemma[
  Let $K$ be a pointed convex $3$-cone, $r_1, ..., r_k$ distinct rays on its boundary in cyclic
  order, with vectors $vb(r)_i$ on them, and $omega_i != 0$ with
  $sum_i omega_i vb(r)_i = vb(0)$. Then the cyclic sequence of the signs of the $omega_i$ has at
  least four changes, or all $r_i$ lie in one $2$-face of $K$.
] <lem-local>

#proof[
  The number of changes is even. No change: a form that is positive on $K without {vb(0)}$ is
  non-zero on the sum. Two changes, with the blocks $r_1, ..., r_j$ $(+)$ and
  $r_(j+1), ..., r_k$ $(-)$: choose boundary rays $s$ strictly between $r_j$ and $r_(j+1)$ and
  $s'$ strictly between $r_k$ and $r_1$, and a form $h$ whose kernel is the plane spanned by $s$
  and $s'$. If this plane meets the interior of $K$, the two blocks lie strictly on opposite
  sides of it and $h(sum_i omega_i vb(r)_i) != 0$. Otherwise the plane supports $K$ along a
  $2$-face $phi$ that contains $s$ and $s'$; $phi$ contains one of the two blocks, $h >= 0$ on
  $K$ for a suitable sign of $h$, and $h$ of the sum is
  $plus.minus sum_i |omega_i| h(vb(r)_i)$ over the other block; so that block lies in $phi$ too.
]

#proof(title: [Proof of @thm-cauchy from @lem-sign])[
  Let $omega$ be a self-stress of the edge graph of $Q$. At a vertex $v$ the rays of the edges
  are the extreme rays of the cone of $Q$ at $v$, in the cyclic order of the edges around $v$.
  Apply @lem-local to the edges at $v$ with $omega != 0$. At most two extreme rays lie in a
  common $2$-face of the cone, and one or two independent vectors with non-zero coefficients are
  not in equilibrium. So every vertex with a stressed edge has at least four sign changes, and
  @lem-sign gives $omega = 0$.
]

The argument is the classical one, see [Pak10, §32.3]. @lem-local treats also rays that lie inside a
$2$-face of the cone; this is needed for @prop-noncrossing.

For @thm-alex we use two reformulations. (a) The framework of @thm-alex has the same
infinitesimal motions as the framework of any triangulation of the $2$-faces of $Q$ without new
vertices: in a face, either set of bars forces the components of the velocities in the
plane of the face to be an infinitesimal isometry of this plane and leaves the normal
components free, so the two frameworks have the same infinitesimal motions. (b) The
triangulated framework has $f_1 + sum_G (t_G - 3) = 3 f_1 - 3 f_2 = 3 f_0 - 6$ bars, where
$t_G$ is the number of vertices of the $2$-face $G$ and $f_i$ are the face numbers of $Q$, and the trivial motions form a space of dimension $6$ (@lem-velocities); so it is infinitesimally rigid if and only if
it has no non-zero self-stress. In this form, "the triangulated framework has no non-zero
self-stress", the theorem is the case $d = 3$ of the rigidity theorem for Kalai's framework [Kal87, Theorem W]; for the
statement that a convex polytope with triangulated faces, without new vertices, is infinitesimally
rigid see also [Izm14, Thm 3.4 and §3.8] and [Pak10, Ex. 32.4 and 33.1]; the latter attributes it to
Alexandrov.

#proposition[
  Let $Q$ be a convex $3$-polytope, and consider a framework whose bars are non-crossing
  segments between vertices of $Q$, each contained in a $2$-face of $Q$ (edges and chords). It
  has no non-zero self-stress.
] <prop-noncrossing>

#proof[
  Let $omega != 0$ be a self-stress. Call a vertex _bad_ if it has stressed bars and fewer than
  four sign changes; by @lem-local all its stressed bars lie in one face. Here @lem-local
  applies because the bars at a vertex $v$ give distinct rays on the boundary of the cone of $Q$
  at $v$, in the cyclic order of the drawing on $partial Q$. If there is no bad vertex,
  @lem-sign, applied to the graph of the bars drawn on the sphere $partial Q$, gives a
  contradiction. Otherwise let $G$ be a face with a bad vertex, $cal(E)_G$ the set of the
  stressed bars in the closed face $G$, $cal(I)$ the set of the vertices that have stressed
  bars, all of them in $G$, and $cal(O)$ the set of the other end points of bars of $cal(E)_G$. The forces
  $vb(ell)_u = sum_(u x in cal(E)_G) omega_(u x) (vb(p)_x - vb(p)_u)$, $u in cal(O)$, form an
  equilibrium load in the plane of $G$: the sum and the moment of all end forces of a set of
  bars vanish, and the forces at the vertices of $cal(I)$ vanish by equilibrium. The points of
  $cal(O)$ are in strictly convex position; a triangulation of their convex hull (one bar if
  $|cal(O)| = 2$, nothing if $|cal(O)| <= 1$) is infinitesimally rigid in the plane and
  therefore resolves this load by a stress $omega'$ on its bars. Remove all bars in the closed face $G$ (those
  outside $cal(E)_G$ carry no stress) and put in these bars with $omega'$. The result is a self-stress of a framework of the same kind (no crossings,
  no double bars); the vertices of $cal(I)$ no longer carry stress and no new vertex does, so
  the number of vertices with stress has dropped. The new stress is not $0$: otherwise all
  $vb(ell)_u$ vanish, and $omega$ restricted to $cal(E)_G$ would be a planar self-stress on
  non-crossing bars between points in strictly convex position, which is $0$ by fact (P1) in the proof of @lem-tri, because such a set of bars is contained in a
  triangulation of the convex hull of the points (if there are only two points, there is one bar, which is not in
  equilibrium). This contradicts that the bad vertex, which lies in $cal(I)$, has a stressed bar. After finitely many steps there is no
  bad vertex.
]

#proof(title: [Proof of @thm-alex from @lem-sign])[
  By @prop-noncrossing the framework of a triangulation of the $2$-faces of $Q$ has no non-zero
  self-stress. By (b) it is infinitesimally rigid, and by (a) this is @thm-alex.
]
