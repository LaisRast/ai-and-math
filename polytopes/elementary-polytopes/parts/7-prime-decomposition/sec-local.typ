#import "notation.typ": *

= Removal moves with $q >= 1$ and the local structure <p7-sec-local>

We describe all ways to undo a removal move. Let $cal(P)$, $v$, $F_1, ..., F_4$,
$n_1, ..., n_4$ and $T$ be as in @p7-sec-moves, let $I$ be the set of the $i$ for which $F_i$ is a
tetrahedron, $q = |I|$, and let $cal(P)'$ be the result of the move at $v$. Its facets are $T$,
the facets $F_i without {v}$ for $i in.not I$, and the facets of $cal(P)$ that do not contain
$v$. The triangle $T without {n_i}$ lies in $T$ and in exactly one further facet $N_i$ of
$cal(P)'$, the _neighbour_ of $T$ opposite to $n_i$. The $N_i$ are pairwise different and
$n_i in.not N_i$, since a facet that contains two of these triangles, or one of them and $n_i$,
contains $T$. For $i in.not I$ we have $N_i = F_i without {v}$, and for $i in I$ the facet
$N_i$ does not contain $v$ in $cal(P)$.

Let $K' = (vb(V), H)$ be a cone over $cal(P)'$, with the forms $H_T$ of $T$ and $A_i$ of $N_i$.
The vectors $vb(V)_(n_1), ..., vb(V)_(n_4)$ are a basis of $ker H_T$, and $A_i (vb(V)_(n_j)) = 0$ for
$j != i$, $A_i (vb(V)_(n_i)) > 0$. So $H_T, A_1, ..., A_4$ are a basis of the dual space. Let
$-vb(z), vb(e)_1, ..., vb(e)_4$ be the dual basis:
$ H_T (vb(z)) = -1, quad A_i (vb(z)) = 0, quad H_T (vb(e)_i) = 0, quad A_j (vb(e)_i) = delta_(i j) . $
Then $vb(e)_i$ is a positive multiple of $vb(V)_(n_i)$, and $vb(z)$ spans the common kernel of the forms of
the four neighbours of $T$, on the side of $T$ away from the polytope; we call it the _pole_ of $T$.

#lemma[
  $H_G (vb(z)) > 0$ for every facet $G$ of $cal(P)'$ other than $T$ and its four neighbours.
] <p7-lem-apex>

#proof[
  The cone $S = {vb(y) : H_T (vb(y)) >= 0, A_i (vb(y)) >= 0 "for all" i}$ is simplicial, with the
  generators $-vb(z), vb(e)_1, ..., vb(e)_4$, and it contains all $vb(V)_x$. We have $H_G (vb(e)_i) >= 0$.
  Suppose $H_G (-vb(z)) >= 0$. Then $H_G >= 0$ on $S$, so $S inter ker H_G$ is a face of $S$. It
  contains the vectors of $G$, which span a hyperplane; so it is a facet of $S$, and $ker H_G$
  is $ker H_T$ or $ker A_i$ for some $i$. Then $G$ has the same vertices as $T$ or as $N_i$, a
  contradiction.
]

#theorem[
  Let $K'$ be a cone over $cal(P)'$. The vectors $vb(u)$ for which $K'$ without the form $H_T$,
  together with the vector $vb(V)_v = vb(u)$ and suitable forms for the facets $F_i$, $i in I$, is a
  cone over $cal(P)$ are exactly the vectors
  $ vb(u) = s vb(z) + sum_(i in I) a_i vb(e)_i quad "with" s > 0 "and" a_i > 0 "for" i in I . $ <p7-eq-orthant>
  For such $vb(u)$ the forms are $H_(F_i) = lambda_i (a_i H_T + s A_i)$ with arbitrary
  $lambda_i > 0$. In particular every cone over $cal(P)'$ is obtained from a cone over
  $cal(P)$ by the removal move. So every realization of $cal(P)'$ is obtained from a realization
  of $cal(P)$ up to an admissible projective transformation.
] <p7-thm-onto>

#proof[
  Let $vb(u)$ be given by @p7-eq-orthant and $H_(F_i) = a_i H_T + s A_i$ for $i in I$. We check the
  signs that $cal(P)$ requires. A facet $G$ of $cal(P)'$ other than $T$ and its neighbours has
  the same vertices in $cal(P)$, and $H_G (vb(u)) = s H_G (vb(z)) + sum a_i H_G (vb(e)_i) > 0$ by
  @p7-lem-apex. For $i in I$ the facet $N_i$ has the same vertices in $cal(P)$, and
  $A_i (vb(u)) = a_i > 0$. For $i in.not I$ the facet $F_i$ of $cal(P)$ has the form $A_i$, and
  $A_i (vb(u)) = 0$. For $i in I$ and a vertex $x != v$ we have
  $H_(F_i) (vb(V)_x) = a_i H_T (vb(V)_x) + s A_i (vb(V)_x) >= 0$, with equality iff
  $x in T inter N_i = T without {n_i}$, and $H_(F_i) (vb(u)) = - a_i s + s a_i = 0$; so $H_(F_i)$
  vanishes exactly on the vectors of the tetrahedron $F_i$. These are all facets of $cal(P)$.

  Conversely let $K$ be a cone over $cal(P)$ that extends $K'$ in this way, with $vb(V)_v = vb(u)$.
  Then $A_i (vb(u)) = 0$ for $i in.not I$ and $a_i = A_i (vb(u)) > 0$ for $i in I$. If
  $H_T (vb(u)) >= 0$, then $H_T$ would be non-negative on all vectors of $K$ and vanish on
  $vb(V)_(n_1), ..., vb(V)_(n_4)$, so $n_1, ..., n_4$ would lie in a common facet of $cal(P)$; it is
  none of the $F_i$, so it would be $T$ itself, or a facet of $cal(P)'$ that contains $T$ properly. The latter is impossible. If $T$ is a facet of $cal(P)$, then its triangles are
  faces of the $F_i$, so the $F_i$ are tetrahedra, and $cal(P)$ is the simplex, which is excluded. Hence
  $s = - H_T (vb(u)) > 0$. For $i in I$ the form $H_(F_i)$ vanishes on the three vectors
  $vb(V)_(n_j)$, $j != i$, so it is a combination of $H_T$ and $A_i$; it vanishes on $vb(u)$ and
  is positive on $vb(V)_(n_i)$, so it is a positive multiple of $a_i H_T + s A_i$.
]

So, in projective terms, the set of vertices that can be added to a realization of $cal(P)'$ beyond the facet $T$ is
an open simplex of dimension $q$, or, for $q = 0$, the single point of the proof of
@p7-thm-intro-flip. Its vertices are the point of $vb(z)$, in which the hyperplanes of the four
facets $N_1, ..., N_4$ meet, and the vertices $n_i$ of $T$ with $i in I$: indeed
$vb(e)_i = vb(V)_(n_i) \/ A_i (vb(V)_(n_i))$, because $n_i$ lies in $T$ and in $N_j$ for $j != i$
(@p7-fig-simplex).

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let panel(x0, I, t, lab) = {
      let n = ((x0 - 1.25, 0), (x0 + 1.25, 0.1), (x0 + 0.25, -0.75))
      let z = (x0 + 0.05, 1.9)
      let vs = (z,) + I.map(i => n.at(i))
      if I.len() == 1 { line(z, n.at(I.at(0)), stroke: 2.4pt + rgb("#9db7dd")) }
      if I.len() == 2 { line(..vs, close: true, fill: rgb("#cfdcf0"), stroke: none) }
      for p in n { line(z, p, stroke: (paint: gray, thickness: 0.4pt, dash: "dashed")) }
      for p in n {
        let d = ((p.at(0) - z.at(0)) * 0.3, (p.at(1) - z.at(1)) * 0.3)
        line(p, (p.at(0) + d.at(0), p.at(1) + d.at(1)), stroke: 0.6pt)
      }
      line(n.at(0), n.at(2), n.at(1), stroke: 0.6pt)
      line(n.at(0), n.at(1), stroke: (thickness: 0.6pt, dash: "dotted"))
      let w = (1 - t * I.len(),) + range(3).map(i => if I.contains(i) { t } else { 0 })
      let v = (
        w.at(0) * z.at(0) + w.at(1) * n.at(0).at(0) + w.at(2) * n.at(1).at(0) + w.at(3) * n.at(2).at(0),
        w.at(0) * z.at(1) + w.at(1) * n.at(0).at(1) + w.at(2) * n.at(1).at(1) + w.at(3) * n.at(2).at(1),
      )
      line(v, n.at(0), stroke: 0.9pt)
      line(v, n.at(1), stroke: 0.9pt)
      line(v, n.at(2), stroke: 0.9pt)
      circle(v, radius: 0.06, fill: black)
      circle(z, radius: 0.04, fill: white, stroke: 0.5pt)
      content((z.at(0) + 0.25, z.at(1) + 0.1), text(size: 8pt, $vb(z)$))
      content((n.at(0).at(0) - 0.25, n.at(0).at(1) + 0.05), text(size: 8pt, $n_1$))
      content((n.at(1).at(0) + 0.27, n.at(1).at(1) + 0.05), text(size: 8pt, $n_2$))
      content((n.at(2).at(0) + 0.3, n.at(2).at(1) - 0.12), text(size: 8pt, $n_3$))
      content((x0, -1.75), text(size: 8.5pt, lab))
    }
    panel(0, (), 0, [$q = 0$: $v$ at $vb(z)$])
    panel(4.6, (0,), 0.45, [$q = 1$, $I = {1}$])
    panel(9.2, (0, 1), 0.27, [$q = 2$, $I = {1, 2}$])
  }),
  caption: [The positions of the new vertex $v$ (black) beyond the facet $T$, one dimension lower:
    $T$ is a triangle with the vertices $n_1, n_2, n_3$, and the planes of its three
    neighbours $N_i$ meet in the point of $vb(z)$. For $q = 0$ the vertex is this point. If the
    facet $F_i$ through $v$ opposite to $n_i$ is to be a simplex for $i in I$, then $v$ leaves the
    plane of $N_i$, and its positions form the open simplex (blue) spanned by $vb(z)$ and the $n_i$, $i in I$.],
) <p7-fig-simplex>

For $q = 0$ this point, the class of $vb(z)$, can lie at infinity or on the
other side of the affine chart; for $q >= 1$ the last coordinate of $vb(u)$ is positive when
the $a_i$ are large, so then every realization of $cal(P)'$ is obtained from a realization of $cal(P)$ by removing $v$. For the projective realization spaces this gives a product. For $i in I$
choose, if there is one, a vertex $x_i$ of $cal(P)'$ outside $T union N_i$. There is none iff
all vertices other than $n_i$ lie in $N_i$, that is, iff $cal(P)'$ is a pyramid with apex $n_i$.
For a cone $K$ over $cal(P)$ let $H_T$ be a form that vanishes on $vb(V)_(n_1), ..., vb(V)_(n_4)$ and is
positive on $vb(V)_(x_i)$, and put
$ rho_i (K) = (A_i (vb(V)_v) dot H_T (vb(V)_(x_i))) / (- H_T (vb(V)_v) dot A_i (vb(V)_(x_i))) > 0 . $
It does not change under linear maps and under positive factors of the vectors and forms.

#theorem[
  Suppose that $cal(P)'$ is not a pyramid with apex $n_i$ for any $i in I$; for example, that
  $cal(P)'$ is not a pyramid. Then $K |-> (K', (rho_i (K))_(i in I))$ induces a homeomorphism
  $ Rpr(cal(P)) -> Rpr(cal(P)') times bb(R)_(> 0)^q . $
  The same holds for removal moves of type II, by polarity.
] <p7-thm-product>

#proof[
  The map is defined on the quotients and continuous, as in the proof of @p7-thm-intro-flip. In
  the notation of @p7-thm-onto, $rho_i (K) = (a_i \/ s) dot H_T (vb(V)_(x_i)) \/ A_i (vb(V)_(x_i))$. So for a
  cone $K'$ over $cal(P)'$ and $rho in bb(R)_(> 0)^q$ the cones $K$ over $cal(P)$ with image
  $(K', rho)$ are those with
  $ vb(V)_v = s (vb(z) + sum_(i in I) rho_i (A_i (vb(V)_(x_i)) \/ H_T (vb(V)_(x_i))) vb(e)_i), quad s > 0 , $ <p7-eq-inverse>
  and the forms of @p7-thm-onto; they differ by positive factors. Hence the map of the quotients is
  bijective: it is onto, and two cones over $cal(P)$ with the same image can be moved by
  $Gamma$ to cones with the same $K'$, which then differ by positive factors. The right hand
  side of @p7-eq-inverse with $s = 1$ depends continuously on $(K', rho)$, and
  $XX(cal(P)') times bb(R)_(> 0)^q -> Rpr(cal(P)') times bb(R)_(> 0)^q$ is a quotient map, since
  the quotient map of a group action is open. So the inverse is continuous.
]

#remark[
  Suppose that $cal(P)'$ is a pyramid with apex $n_i$ exactly for the indices $i$ in a subset $J$ of $I$ with $r$ elements. Then
  $Rpr(cal(P)) tilde.equiv Rpr(cal(P)') times bb(R)_(> 0)^(q - r)$, by the map $K |-> (K', (rho_i (K))_(i in I without J))$.
  Indeed for $i in J$ and $mu > 0$ let $h$ be the linear map that multiplies $vb(V)_(n_i)$ by $mu$ and is the identity on $ker A_i$, the span of the base $N_i$.
  Every facet other than $N_i$ contains $n_i$, so $h$ maps $K'$ to itself up to positive factors. It fixes $vb(z)$ and the $vb(e)_j$ with $j != i$, which lie in $ker A_i$, and
  multiplies $vb(e)_i$ by $mu$. So it multiplies $a_i \/ s$ by $mu$ and changes no other $a_j \/ s$. Hence two cones over $cal(P)$ with the same image lie in one orbit of $Gamma$, and
  the map of the quotients is bijective. Its inverse is continuous as in the proof of @p7-thm-product, with $a_i = s = 1$ for $i in J$.
] <p7-rem-pyramid>

For
example the removal of an apex of the bipyramid over a tetrahedron has $q = 4$ and leads to the
simplex, and both projective realization spaces are points.

Connected sums have moduli as well.

#lemma[
  Let $cal(P)$ be a connected sum along a tetrahedron with the summands $cal(Q)_1, cal(Q)_2$,
  and suppose that $cal(Q)_1$ is not a pyramid. Then $Rpr(cal(P))$ is infinite.
] <p7-lem-sum-moduli>

#proof[
  Let $K$ be a cone over $cal(P)$, and let $K_1, K_2$ be the cones over the summands: they
  consist of the vectors and forms of $K$ on the two sides of $T$ and of a form $H_T$ that
  vanishes on $vb(V)_(n_1), ..., vb(V)_(n_4)$, with opposite signs for $K_1$ and $K_2$
  (@p1-prop-elem-sum). Let $G_0$ be the group of the $g in "GL"_5(bb(R))$ that fix
  $vb(V)_(n_1), ..., vb(V)_(n_4)$; it has dimension $5$. For $g in G_0$ the cone $g K_2$ over
  $cal(Q)_2$ has the same four vectors of $T$, and its form of $T$ is a multiple of $H_T$,
  by a factor that is positive for $g$ near the identity. After this form is rescaled, $K_1$ and $g K_2$
  glue to a cone $K^g$ over $cal(P)$ for all $g$ in a neighbourhood $U$ of the identity,
  because the condition for gluing is open (proof of @p7-prop-germs (2) below).

  Let $g, g' in U$ and suppose that $K^g$ and $K^(g')$ lie in one orbit of $Gamma$, by a linear
  map $h$ and positive factors. The vectors of $cal(Q)_1$ are the same in both cones, so each
  of them is an eigenvector of $h$. A $4$-polytope that is a join is a pyramid (@p1-sec-faces), so $h$ is a
  scalar matrix by @p1-lem-join (1), and we may assume $h = 1$. Then every vector of
  $g' K_2$ is a positive multiple of the corresponding vector of $g K_2$, that is, every vector
  $vb(V)_i$ of $K_2$ is an eigenvector of $k = g^(-1) g'$. Fix a vertex $y$ of $cal(Q)_2$
  outside $T$. The vectors $vb(V)_(n_1), ..., vb(V)_(n_4), vb(V)_y$ form a basis, $k$ fixes the
  first four, and $k vb(V)_y = mu vb(V)_y$; so $k$ is determined by the number $mu$. These $k$ form a group $C$ of dimension at most $1$. Hence $K^(g')$ lies in the orbit of
  $K^g$ only if $g' in g C$, and the open subset $U$ of the $5$-dimensional group $G_0$ meets
  infinitely many cosets of $C$; so there are infinitely many orbits.
]

#proof(title: [Proof of @p7-thm-intro-unique (1)])[
  By @p7-cor-flip-class all members of the flip class of $cal(P)$ are projectively unique, and
  they have the same $g_2 >= 1$ (@p1-thm-elem-move), so they are not simplices. Let
  $cal(Q)$ be one of them. Suppose that a removal move with $q >= 1$ leads from $cal(Q)$ to
  $cal(Q)'$. Then $g_2(cal(Q)') = g_2(cal(P)) >= 1$, so $cal(Q)'$ is not a pyramid, and
  $Rpr(cal(Q)) tilde.equiv Rpr(cal(Q)') times bb(R)_(> 0)^q$ is infinite by @p7-thm-product.
  Suppose that $cal(Q)$ is a connected sum. By @p7-eq-sum one of the summands has $g_2 >= 1$, so
  it is not a pyramid, and $Rpr(cal(Q))$ is infinite by @p7-lem-sum-moduli. If the polar of
  $cal(Q)$ is a connected sum, the same holds for $Rpr(cal(Q)^*) tilde.equiv Rpr(cal(Q))$
  by @p7-eq-polar. So $cal(Q)$ is prime.
]

#corollary[
  Let $cal(P)'$ be obtained from $cal(P)$ by a removal move. Then the numbers $c$ that occur at
  realizations of $cal(P)$ are the same as for $cal(P)'$. In particular $cal(P)$ is unobstructed
  at every realization if and only if $cal(P)'$ is.
] <p7-cor-values>

#proof[
  This follows from @p1-thm-elem-move and @p7-thm-onto.
]

== Germs of realization spaces

The space $XX(cal(P))$ is an open subset of a real algebraic set. By a _germ_ we mean the germ
of such a set at a point, and by an isomorphism of germs a homeomorphism of neighbourhoods
that is given by rational functions without poles in both directions. The set of cones in which the
last coordinates of the vectors and the coefficients of the last coordinate in the forms are positive is
isomorphic to the product of the realization space $cal(R)_vb(0)(cal(P))$ of @p1-sec-prelim with
$bb(R)_(> 0)^(f_0 + f_3)$, and every cone is moved into this set by a linear map
(@p1-prop-rzero-pre, @p1-lem-elem-cone). So the germ of $XX(cal(P))$ at a cone is the germ of the
realization space at the corresponding realization times $(bb(R)^(f_0 + f_3), 0)$.

#proposition[
  + Let $cal(P)'$ be obtained from $cal(P)$ by a removal move with $q$ tetrahedra. Then
    $ XX(cal(P)) times bb(R)_(> 0) tilde.equiv XX(cal(P)') times bb(R)_(> 0)^(2 q + 1) $
    by maps that are rational without poles in both directions and commute with $"GL"_5(bb(R))$.
  + Let $cal(P)$ be a connected sum with the summands $cal(Q)_1, cal(Q)_2$, and let $K$ be a
    cone over $cal(P)$ with the cones $K_1, K_2$ over the summands. Then the germ of
    $XX(cal(P))$ at $K$ times $(bb(R)^(22), 0)$ is isomorphic to the product of the germs of
    $XX(cal(Q)_1)$ at $K_1$ and of $XX(cal(Q)_2)$ at $K_2$.
] <p7-prop-germs>

#proof[
  (1) By @p7-thm-onto a cone $K$ over $cal(P)$ together with a positive factor for the form
  $H_T$ of the proof of @p7-thm-intro-flip is the same as a cone $K'$ over $cal(P)'$ together with the
  $q + 1$ positive numbers $s, a_i$ and the $q$ positive numbers $lambda_i$. The vectors
  $vb(z), vb(e)_i$ are rational functions of $K'$ without poles, and so are $s, a_i, lambda_i$ as
  functions of $K$ and the factor.

  (2) Let $Y$ be the set of pairs of four linearly independent vectors in $bb(R)^5$ and a non-zero
  linear form that vanishes on them; it is a smooth variety of dimension $21$ on which
  $"GL"_5(bb(R))$ acts transitively, and the matrix whose columns are the four vectors and the
  transpose of the form divided by its squared norm is a section $sigma : Y -> "GL"_5(bb(R))$ of the orbit map.
  A cone over $cal(Q)_k$ gives a point of $Y$, the vectors and the form of $T$, with the sign
  of the form changed for $k = 2$; let $pi_k : XX(cal(Q)_k) -> Y$ be this map and $Phi_k$ its
  fibre over a base point. Then $XX(cal(Q)_k) tilde.equiv Y times Phi_k$ by
  $K_k |-> (pi_k (K_k), sigma(pi_k (K_k))^(-1) K_k)$. A cone $K$ over $cal(P)$ and a positive
  factor for the form of the hyperplane of $T$ give a pair $(K_1, K_2)$ with
  $pi_1 (K_1) = pi_2 (K_2)$ (@p1-prop-elem-sum), and conversely such a pair glues to a cone over
  $cal(P)$ iff every form of one side is positive on the vectors of the other side outside
  $T$, which is an open condition. So $XX(cal(P)) times bb(R)_(> 0)$ is isomorphic to an open
  subset of $Y times Phi_1 times Phi_2$, and
  $XX(cal(Q)_1) times XX(cal(Q)_2) tilde.equiv Y times Y times Phi_1 times Phi_2$. The germ
  of $Y$ at a point is isomorphic to $(bb(R)^(21), 0)$: a point of $Y$ is a $5 times 4$ matrix of rank $4$
  and a non-zero multiple of the row of its signed maximal minors. And $1 + 21 = 22$.
]

We say that two germs are _equivalent up to smooth factors_ if they become isomorphic after
each is multiplied with a germ $(bb(R)^n, 0)$.

#corollary[
  Suppose that $cal(P)$ reduces to the prime classes $frak(C)_1, ..., frak(C)_r$. Then for
  every realization $P$ of $cal(P)$ there are realizations $Q_i$ of members of $frak(C)_i$ such
  that the germ of the realization space of $cal(P)$ at $P$ is equivalent up to smooth factors
  to the product of the germs of the realization spaces at the $Q_i$. In particular the
  realization space of $cal(P)$ is a smooth submanifold near $P$ if and only if this holds for
  every $Q_i$.
] <p7-cor-germs>

#proof[
  The first statement follows from @p7-prop-germs by induction over the reducing steps; the
  realization space of the simplex is smooth. For moves of type II and for splittings of the
  polar we use that $XX(cal(P)) tilde.equiv XX(cal(P)^*)$ by exchanging vectors and forms. For the second we use three facts about a subset
  $M = Y_1 times Y_2$ of $bb(R)^(N_1) times bb(R)^(N_2)$. An isomorphism of germs maps smooth
  submanifolds to smooth submanifolds. If $Y_1$ and $Y_2$ are smooth submanifolds, so is $M$.
  Conversely let $M$ be a smooth submanifold near $(vb(a), vb(b))$. For a point $(vb(a)', vb(b)')$ of
  $M$ nearby, the tangent space of $M$ contains the tangent cones of the slices
  $Y_1 times {vb(b)'}$ and ${vb(a)'} times Y_2$ and is contained in the product of the two tangent
  cones; so it is the product of a space $V_1 (vb(a)')$ and a space $V_2 (vb(b)')$, whose dimensions
  are locally constant because their sum is. Hence the projection of $M$ to $bb(R)^(N_1)$ has
  constant rank, its image near $vb(a)$ is a smooth submanifold by the constant rank theorem, and this
  image is $Y_1$ near $vb(a)$.
]

Two cautions. A point of the realization space can be smooth and obstructed, so the corollary
says more than @p7-lem-additive only at such points. And the property of not being a topological
manifold is not invariant under smooth factors in general, so it does not pass through
@p7-cor-germs without an argument for the singularity at hand. For flips no such argument is
needed, because the spaces of cones are isomorphic up to one factor $bb(R)_(> 0)$ on each side. We apply this to the following singularity.

#proposition(name: "the bipyramid over the gyrobifastigium")[
  Let $G$ be the $3$-polytope with the eight vertices
  $ vb(q)_1 = (1, 1, 0), quad vb(q)_2 = (-1, 1, 0), quad vb(q)_3 = (-1, -1, 0), quad vb(q)_4 = (1, -1, 0), \
    vb(s)^(plus.minus) = (plus.minus 1, 0, 1), quad vb(t)^(plus.minus) = (0, plus.minus 1, -1) , $
  the gyrobifastigium. Let $vb(x)_0$ be the realization of $bipyr(G)$ with the base $G times {0}$ and the apexes $(vb(0), plus.minus 1)$. Near $vb(x)_0$ the realization
  space of $bipyr(G)$ is the union of two closed smooth submanifolds of dimension $32$, whose intersection has dimension $31$. In particular it
  is not a topological manifold.
] <p7-prop-gyro>

#proof[
  The facets of $G$ are the triangles $vb(q)_1 vb(q)_4 vb(s)^+$, $vb(q)_2 vb(q)_3 vb(s)^-$, $vb(q)_1 vb(q)_2 vb(t)^+$, $vb(q)_3 vb(q)_4 vb(t)^-$, in the
  planes $x = 1$, $x = -1$, $y = 1$, $y = -1$, and the quadrilaterals
  $ vb(q)_1 vb(q)_2 vb(s)^- vb(s)^+, quad vb(q)_3 vb(q)_4 vb(s)^+ vb(s)^-, quad vb(q)_2 vb(q)_3 vb(t)^- vb(t)^+, quad vb(q)_1 vb(q)_4 vb(t)^- vb(t)^+ , $
  in the planes $y + z = 1$, $-y + z = 1$, $-x - z = 1$, $x - z = 1$. The facets of $bipyr(G)$ are the pyramids over these eight polygons with the two apexes.

  _The conditions near_ $vb(x)_0$. We describe a realization by its ten vertices in $bb(R)^4$ (@p1-sec-rs). A family of ten points near the vertices of $vb(x)_0$ is a realization if and only if the points of
  every facet lie in a hyperplane, because the strict inequalities persist. For the tetrahedra this is no condition. The four vertices of
  a quadrilateral together with either apex lie in a hyperplane; the two hyperplanes are different, since at $vb(x)_0$ they are; so the quadrilateral lies in
  a plane. Conversely, if it lies in a plane, both pyramids over it lie in hyperplanes. So the condition is that the four quadrilaterals
  are planar. The apexes are free and contribute $8$ parameters. Let $M$ be the set of the families of eight points near the vertices of $G times {0}$ that satisfy this condition.

  _The two sheets._ Let $F subset M$ be the set of the families in $M$ that lie in a hyperplane, and $B subset M$ the set of those for which $vb(q)_1, ..., vb(q)_4$ lie in a
  plane. Both are closed in $M$. Let $L_s$ be the line through $vb(s)^+$ and $vb(s)^-$, and $L_t$ the line through $vb(t)^+$ and $vb(t)^-$. We consider these lines in the projective space
  $bb(P)^4 supset bb(R)^4$, where two different lines in a plane meet in exactly one point. In a family in $M$ the line $L_s$ meets the lines $vb(q)_1 vb(q)_2$ and $vb(q)_3 vb(q)_4$, each
  in one point, and $L_t$ meets $vb(q)_2 vb(q)_3$ and $vb(q)_1 vb(q)_4$. If $vb(q)_1, ..., vb(q)_4$ do not lie in a plane, then the lines $vb(q)_1 vb(q)_2$ and $vb(q)_3 vb(q)_4$ are skew, so $L_s$ meets them
  in two different points and lies in the hyperplane spanned by the $vb(q)_i$; so does $L_t$, and the family lies in $F$. Hence $M = F union B$.

  _The set_ $F$. A hyperplane near $bb(R)^3 times {0}$ has $4$ parameters, and in the hyperplane the condition is that the eight points are the vertices of a realization of $G$. The realization space of the
  $3$-polytope $G$ is a smooth manifold of dimension $f_1 (G) + 6 = 20$ (@p1-lem-elem-ls and @p1-prop-smooth-pre). So $F$ is a smooth manifold of dimension $24$.

  _The set_ $B$. The four points $vb(q)_i$ in a common plane $Pi$ form a smooth manifold of dimension $14$. Near $vb(x)_0$ the line $L_s$ does not lie in $Pi$, so it has at most one point in common with $Pi$. So
  a family with the $vb(q)_i$ in $Pi$ lies in $M$ if and only if $L_s$ passes through the point $vb(a)$ of $bb(P)^4$ in which the lines $vb(q)_1 vb(q)_2$ and $vb(q)_3 vb(q)_4$ meet, and $L_t$ through the common point $vb(b)$ of $vb(q)_2 vb(q)_3$ and $vb(q)_1 vb(q)_4$.
  Both points depend smoothly on the $vb(q)_i$. So $vb(s)^+$ is free, with $4$ parameters, $vb(s)^-$ lies on the line through $vb(s)^+$ and $vb(a)$, with one parameter, and the same holds for $vb(t)^+$, $vb(t)^-$. So $B$ is a smooth manifold
  of dimension $14 + 5 + 5 = 24$.

  _The intersection._ In $F inter B$ all points lie in a hyperplane. Counting as for $B$ inside the hyperplane gives a smooth manifold of dimension $4 + 11 + 4 + 4 = 23$, which contains the vertices of $G times {0}$. So every neighbourhood of this family contains points of
  $F without B$ and of $B without F$. If $M$ were a topological manifold near it, its dimension would be $24$, since $F without B$ is open in $M$; by invariance of domain the manifold $F$ would be a neighbourhood of the family in $M$, which contradicts the points of
  $B without F$. The product with $bb(R)^8$, the realization space near $vb(x)_0$, is treated in the same way.
]

#example(name: "flips of the bipyramid over the gyrobifastigium")[
  Let $B$ be the bipyramid over the gyrobifastigium $G$ of @p7-prop-gyro, with $f_0 = 10$, $f_3 = 16$
  and $g_2 = 4$. By @p7-prop-gyro its realization space is, near a suitable realization, the union of
  two smooth sheets of the same dimension, both closed, that meet in a hypersurface of each. This
  polytope is prime, and its flip class has $14$ members, with $10$ to $14$ vertices
  (`code/part-7/primes_gyrobifastigium.py`, `code/part-7/gyrobifastigium_class.py`). None of them is polar to a member, so the polars form a second
  prime class of $14$ types. By @p7-prop-germs (1) with $q = 0$ and the paragraph before it, the
  realization space of each of the $28$ types, times $bb(R)^(27)$, has a point with the germ of
  the two sheets times $bb(R)^(27)$ (here $f_0 + f_3 + 1 = 27$ is the same number for all of them). This germ is not a topological manifold, by invariance of
  domain, since the two sheets times $bb(R)^(27)$ are again closed and of the same dimension
  and neither contains the other near the point. So none of the $28$ realization spaces is a
  topological manifold.
] <p7-ex-gyro>

== The incidence equations as schemes

The isomorphisms of @p7-prop-germs respect the incidence equations, and not only their real
solutions. For a type $cal(Q)$ let $X(cal(Q))$ be the affine scheme over $bb(Z)$ of the
equations $H_j (vb(V)_i) = 0$, $i in F_j$, in the coordinates of the vectors $vb(V)_i$ and of the
forms $H_j$. So for a commutative ring $B$ the set $X(cal(Q))(B)$ consists of the families of
vectors in $B^5$ and of forms on $B^5$ that satisfy these equations, and $XX(cal(Q))$ is an open
subset of $X(cal(Q))(bb(R))$. The Zariski tangent space of $X(cal(Q))$ at a cone $K$ has
dimension $5 (f_0 + f_3) - f_(0 3) + c(K)$ (@p1-sec-elem-rs).

#theorem[
  + In the situation of @p7-thm-onto there are principal open subschemes
    $W subset.eq X(cal(P)) times bb(G)_m$ and
    $W' subset.eq X(cal(P)') times bb(G)_m times bb(A)^q times bb(G)_m^q$, which contain all
    real points that come from cones with positive factors, and an isomorphism of schemes
    $W tilde.equiv W'$ that restricts to the isomorphism of @p7-prop-germs (1) on these points.
  + In the situation of @p7-prop-germs (2) there are principal open subschemes
    $X(cal(P))^circle.small subset.eq X(cal(P))$ and $X(cal(Q)_k)^circle.small subset.eq X(cal(Q)_k)$, which contain all
    cones, and a smooth scheme $Y$ of relative dimension $21$ with
    $ X(cal(P))^circle.small times bb(G)_m times Y tilde.equiv X(cal(Q)_1)^circle.small times X(cal(Q)_2)^circle.small , $
    compatible with @p7-prop-germs (2) on the cones.
] <p7-thm-scheme>

#proof[
  A morphism between such schemes is a natural transformation of their functors of points, so
  it suffices to repeat the linear algebra of the proofs of @p7-thm-onto and @p7-prop-germs over an
  arbitrary commutative ring $B$ in which finitely many expressions are units; these
  expressions define the principal open subschemes.

  (1) Fix a vertex $y in.not T union {v}$. A $B$-point of $W$ is a point $K$ of $X(cal(P))(B)$
  and a unit $kappa$ such that the following are units: $d = det(vb(V)_(n_1), ..., vb(V)_(n_4), vb(V)_y)$;
  the determinant of the forms $H_T, A_1, ..., A_4$, where
  $H_T = kappa det(vb(V)_(n_1), ..., vb(V)_(n_4), dot) \/ d$ and $A_i$ is the form of $N_i$ (for
  $i in.not I$, of $F_i$); the numbers $A_j (vb(V)_(n_j))$; $s = - H_T (vb(V)_v)$; and
  $H_(F_i) (vb(V)_(n_i))$ for $i in I$. A $B$-point of $W'$ is a point $K'$ of $X(cal(P)')(B)$
  with units $s$, $lambda_i$ and elements $a_i$ of $B$, such that the same determinant, the
  $A_j (vb(V)_(n_j))$ and $H_T (vb(V)_y)$ are units. The map $W -> W'$ removes $vb(V)_v$ and the
  $H_(F_i)$, $i in I$, adds $H_T$, and records $s$, $a_i = A_i (vb(V)_v)$ and
  $lambda_i = H_(F_i) (vb(V)_(n_i)) \/ (s A_i (vb(V)_(n_i)))$. The equations of $cal(P)'$ hold: they
  are equations of $cal(P)$, or the identities $H_T (vb(V)_(n_j)) = 0$. The map $W' -> W$ adds
  $vb(V)_v = s vb(z) + sum_(i in I) a_i vb(e)_i$ and $H_(F_i) = lambda_i (a_i H_T + s A_i)$, where
  $-vb(z), vb(e)_1, ..., vb(e)_4$ is the basis dual to $H_T, A_1, ..., A_4$, and puts
  $kappa = H_T (vb(V)_y)$. The equations of $cal(P)$ hold by the computation in the proof of
  @p7-thm-onto, which uses only the equations of $cal(P)'$. The determinant of the forms $H_T, A_1, ..., A_4$ times $d$ is, up to sign,
  $H_T (vb(V)_y) product_j A_j (vb(V)_(n_j))$, the determinant of the triangular matrix of the
  values of these forms on $vb(V)_y, vb(V)_(n_1), ..., vb(V)_(n_4)$; so $d$ is a unit on $W'$
  as well, and the condition on the determinant of the forms follows from the others. The composition $W' -> W -> W'$ is the identity,
  because the given form $H_T$ equals $H_T (vb(V)_y) det(vb(V)_(n_1), ..., vb(V)_(n_4), dot) \/ d$:
  both vanish on the $vb(V)_(n_j)$ and agree on $vb(V)_y$. That $W -> W' -> W$ is the identity
  is the uniqueness part of that proof: over $B$, expand $vb(V)_v$ and $H_(F_i)$ in the two
  bases; the coefficients that have to vanish do so by equations of $cal(P)$, after division by
  the units $A_j (vb(V)_(n_j))$ and $s$.

  (2) Let $tilde(Y)$ be the scheme of pairs $(M, h)$ of a $5 times 4$ matrix and a row with
  $h M = 0$, and $Y$ its principal open subscheme where $D D^top$ and $h h^top$ are units, for
  the row $D = D(M)$ of the signed maximal minors of $M$. Then $h = mu D$ with a unit $mu$: since $D D^top$ is a unit, the maximal minors of $M$ generate
  the unit ideal, on each open set where one minor is a unit the rows $h$ with $h M = 0$ are the multiples of $D$,
  so $h = mu D$ with $mu = h D^top \/ (D D^top)$, and $mu^2 D D^top = h h^top$ is a unit. So
  $Y$ is isomorphic to a principal open subscheme of $bb(A)^(20) times bb(G)_m$, and the matrix
  $sigma(M, h)$ with the columns of $M$ and $h^top \/ (h h^top)$ is invertible and maps the base
  point $((vb(e)_1, ..., vb(e)_4), vb(e)_5^*)$ to $(M, h)$. The group scheme $"GL"_5$ acts on
  $tilde(Y)$ and on the $X(cal(Q)_k)$, and the map $pi_k : X(cal(Q)_k) -> tilde(Y)$ of the proof
  of @p7-prop-germs is equivariant. Let $X(cal(Q)_k)^circle.small$ be the preimage of $Y$ and $Phi_k$ the
  fibre of $pi_k$ over the base point. Then $K_k |-> (pi_k (K_k), sigma(pi_k (K_k))^(-1) K_k)$ is
  an isomorphism $X(cal(Q)_k)^circle.small tilde.equiv Y times Phi_k$. The equations of $cal(P)$ are those
  of $cal(Q)_1$ and $cal(Q)_2$ without the eight equations of the two forms of $T$. So a point
  of the fibre product of $X(cal(Q)_1)^circle.small$ and $X(cal(Q)_2)^circle.small$ over $Y$ is a point of
  $X(cal(P))$ at which $D D^top$ is a unit for the matrix $M$ of the vectors of $T$, together
  with a form $h = mu D$, that is, with a unit $mu$. Hence
  $X(cal(P))^circle.small times bb(G)_m tilde.equiv Y times Phi_1 times Phi_2$, and the claim follows.
]

#corollary[
  Let $K$ be a cone over $cal(P)$.
  + If $K'$ is the cone over $cal(P)'$ obtained by a removal move, of type I or II, then the local ring of
    $X(cal(P))_bb(R)$ at $K$ is reduced if and only if the local ring of $X(cal(P)')_bb(R)$ at $K'$ is.
  + If $cal(P)$ is a connected sum and $K_1, K_2$ are the cones over the summands, then the
    local ring at $K$ is reduced if and only if the local rings at $K_1$ and at $K_2$ are.
  The same holds for the scheme of the equations $vb(w)_i dot vb(b)_j = 1$ of the realization space
  $cal(R)_vb(0)$ of @p1-sec-prelim at the corresponding realizations.
] <p7-cor-reduced>

#proof[
  Let $A$ be a local $bb(R)$-algebra. The local ring of $"Spec" A times bb(A)^n$ at a real point over the closed
  point is a localization of $A[x_1, ..., x_n]$, and it is faithfully flat over $A$; so it is
  reduced if and only if $A$ is. With @p7-thm-scheme (1) this gives (1) for moves of type I, since the conditions that define
  $W$ and $W'$ hold for cones with positive factors; for type II exchange vectors and forms. For (2), the local ring
  of the product at $(K_1, K_2)$ is a localization of $A_1 times.o_bb(R) A_2$ for the two local
  rings $A_k$; it is reduced if both $A_k$ are, since $bb(R)$ is perfect, and it contains both
  $A_k$. For the last statement, the open subscheme of $X(cal(Q))$ where the last coordinates of
  the vectors and the coefficients of the last coordinate in the forms are units is the product of the
  scheme of the equations $vb(w)_i dot vb(b)_j = 1$ with $bb(G)_m^(f_0 + f_3)$. A cone need
  not lie in it, but a linear map moves it there (@p1-prop-rzero-pre, @p1-lem-elem-cone), and the local rings
  at a cone and at its image under a linear map are isomorphic.
]

Comparing the dimensions of the Zariski tangent spaces on both sides of @p7-thm-scheme gives the
statements of @p1-thm-elem-move and @p7-eq-sum on $c$ once more.
