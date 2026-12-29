#import "../preamble.typ": *

= A cut that can be repeated <sec-cut>

We now cut off vertices of a $4$-polytope, one after the other. Each cut is spanned by four vertices, and after the cut the polytope looks near the new vertices as it did before. For a polytope $Z$ and a vector $vb(f)$ let $cone(Z, vb(f))$ be the set of all sums of a vector of $Z$ and a nonnegative multiple of $vb(f)$.

== Undoing a cut

#lemma[
  Let $H$ be a facet of a $4$-polytope $Z$, and let $vb(f) in RR^5$ be a vector with $H(vb(f)) < 0$ and with $F(vb(f)) = 0$ for all facets $F$ adjacent to $H$. Then the set where all facets of $Z$ except $H$ are nonnegative is $cone(Z, vb(f))$, and every facet of $Z$ that is neither $H$ nor adjacent to $H$ is positive at $vb(f)$.
] <lem-undo>
#proof[
  Let $F != H$ be a facet that is not adjacent to $H$, and let $vb(p)$ be a point in its relative interior. Put $vb(z) = H(vb(p)) vb(f) - H(vb(f)) vb(p)$. Then $H(vb(z)) = 0$, and all facets adjacent to $H$ are positive at $vb(z)$, because they are positive at $vb(p)$. The facet $H$ is described by these adjacent facets, so $vb(z)$ lies in its relative interior, and $0 < F(vb(z)) = H(vb(p)) F(vb(f))$.

  So all forms except $H$ are nonnegative on $cone(Z, vb(f))$. Conversely, let them be nonnegative at $vb(x)$. If $H(vb(x)) >= 0$, then $vb(x) in Z$. Otherwise put $s = H(vb(x)) \/ H(vb(f)) > 0$ and $vb(z) = vb(x) - s vb(f)$. Then $H(vb(z)) = 0$, and $F(vb(z)) = F(vb(x)) >= 0$ for all facets $F$ adjacent to $H$. So $vb(z)$ lies in the facet $H$ of $Z$, and $vb(x) = vb(z) + s vb(f)$.
]

== The corner

The vertices that we cut off will be $vb(f)_0, vb(f)_1, vb(f)_2, ...$, in this order. They lie alternately on two edges at a vertex $vb(u)$. So some names have an index that counts all steps ($vb(f)_n, vb(y)_n, N_n$), and the other names have an index that matters only modulo $2$: for example $U_n$ is $U_0$ if $n$ is even and $U_1$ if $n$ is odd.

#definition[
  Let $n >= 0$. A _zigzag corner_ with number $n$ of a $4$-polytope $X$ consists of the vertices
  $vb(u), vb(f)_n, vb(f)_(n+1), vb(y)_n, vb(y)_(n+1), vb(k)_0, vb(k)_1, vb(l)_0, vb(l)_1$ and the facets $U_0, U_1, V_0, V_1, W_0, W_1, N_n, N_(n+1)$, all different, such that
  $vb(k)_0$ is not on $V_1$, $vb(k)_1$ is not on $V_0$, and @tab-corner lists all edges at $vb(f)_n$ and at $vb(f)_(n+1)$ and all facets through these edges.
] <def-corner>

#figure(
  table(columns: 4, align: left, inset: (x: 7pt, y: 3.4pt), stroke: none, table.hline(stroke: 0.5pt),
    [edges, for $j = n$ and $j = n + 1$], [facets], [one edge each], [facets], table.hline(stroke: 0.3pt),
    $vb(f)_j vb(u)$, $U_0, U_1, V_j, W_j$, $vb(f)_n vb(y)_n$, $V_n, U_(n+1), N_n, N_(n+1)$,
    $vb(f)_j vb(k)_j$, $U_j, W_j, N_j$, $vb(f)_n vb(f)_(n+1)$, $U_0, U_1, N_(n+1)$,
    $vb(f)_j vb(l)_j$, $V_j, W_j, N_j$, $vb(f)_n vb(y)_(n+1)$, $U_n, N_n, N_(n+1)$,
    [], [], $vb(f)_(n+1) vb(y)_(n+1)$, $V_(n+1), U_n, N_(n+1)$,
    table.hline(stroke: 0.5pt)),
  kind: table,
  caption: [The six edges at $vb(f)_n$ and the five edges at $vb(f)_(n+1)$ in a zigzag corner.],
) <tab-corner>

So exactly six facets contain $vb(f)_n$, namely $U_0, U_1, V_n, W_n, N_n, N_(n+1)$; and exactly five contain $vb(f)_(n+1)$, namely $U_0, U_1, V_(n+1), W_(n+1), N_(n+1)$. See @fig-corner for $n = 0$. The step from $n$ to $n + 1$ is this: we cut off $vb(f)_n$ by the hyperplane $N_(n+2)$ through $vb(k)_n, vb(l)_n, vb(f)_(n+1), vb(y)_(n+1)$. The new vertices are $vb(f)_(n+2)$ on the edge $vb(f)_n vb(u)$ and $vb(y)_(n+2)$ on the edge $vb(f)_n vb(y)_n$. The hyperplanes turn alternately about the two lines $vb(k)_0 vb(l)_0$ and $vb(k)_1 vb(l)_1$.

#include "../figures/corner.typ"

In the rest of this section $X$ is a $4$-polytope with a zigzag corner with number $n$.

#lemma[
  There is exactly one form $N_(n+2)$ up to a positive factor that is zero at $vb(k)_n, vb(l)_n, vb(f)_(n+1), vb(y)_(n+1)$ and positive at $vb(u)$. It is negative at $vb(f)_n$.
] <lem-H>
#proof[
  The edge $vb(f)_(n+1) vb(y)_(n+1)$ lies in exactly the facets $U_n, V_(n+1), N_(n+1)$. So the forms that vanish at its ends are $H = nu N_(n+1) - lambda V_(n+1) + mu U_n$. At $vb(u)$ only the first term is not zero, and $N_(n+1)$ is positive there, because it contains $vb(f)_n$ but not the edge $vb(f)_n vb(u)$. So $H(vb(u)) > 0$ means $nu > 0$, and we scale such that $nu = 1$. At $vb(k)_n$ the form $U_n$ is zero, and $V_(n+1), N_(n+1)$ are positive, since $vb(k)_n$ is not on $V_(n+1)$ and the edge $vb(f)_n vb(k)_n$ is not on $N_(n+1)$. So $H(vb(k)_n) = 0$ determines $lambda$, and $lambda > 0$. At $vb(l)_n$ the form $U_n$ is positive, since the edge $vb(f)_n vb(l)_n$ is not on $U_n$. So $H(vb(l)_n) = 0$ determines $mu$. At $vb(f)_n$ the forms $U_n, N_(n+1)$ are zero and $V_(n+1)$ is positive, so $H(vb(f)_n) < 0$.
]

We say that _the cut is possible_ if $N_(n+2)(vb(y)_n) > 0$.

#lemma[
  If the cut is possible, then the polytope $X'$ of all points of $X$ with $N_(n+2) >= 0$ has the vertices of $X$ except $vb(f)_n$, and the two new ones $vb(f)_(n+2), vb(y)_(n+2)$. Its facets are those of $X$ and $N_(n+2)$ with the vertices $vb(k)_n, vb(l)_n, vb(f)_(n+1), vb(y)_(n+1), vb(f)_(n+2), vb(y)_(n+2)$. The facets adjacent to $N_(n+2)$ are the six facets of $X$ through $vb(f)_n$. And $X'$ has a zigzag corner with number $n + 1$, with the same names.
] <lem-cut>
#proof[
  Write $H = N_(n+2)$. By assumption $H$ is positive at the neighbours $vb(u), vb(y)_n$ of $vb(f)_n$ and zero at the other four. The polytope lies in the cone with apex $vb(f)_n$ that is spanned by the edges at $vb(f)_n$ [Zie95, Lemma 3.6]. So each vertex $vb(v) != vb(f)_n$ is $kappa vb(f)_n + sum t_j vb(n)_j$ with $t_j >= 0$, where the $vb(n)_j$ are the neighbours. If $vb(v)$ is not a neighbour, then $kappa < 0$, since a vertex is not a nonnegative combination of others, and so $H(vb(v)) >= kappa H(vb(f)_n) > 0$.
  Hence only $vb(f)_n$ is cut off, and the new vertices are those in the lemma. Every facet through $vb(f)_n$ contains $vb(u)$ or $vb(y)_n$, so all facets survive.

  The new vertices lie on $H$ and on the facets through their edges:
  $ vb(f)_(n+2): U_0, U_1, V_n, W_n, N_(n+2), quad quad vb(y)_(n+2): V_n, U_(n+1), N_n, N_(n+1), N_(n+2). $ <eq-newvertices>
  So $H$ has the six vertices in the lemma, and its $2$-faces are its intersections with the six facets through $vb(f)_n$:
  $ & U_n: vb(k)_n vb(f)_(n+1) vb(y)_(n+1) vb(f)_(n+2); quad U_(n+1): vb(f)_(n+1) vb(f)_(n+2) vb(y)_(n+2); quad V_n: vb(l)_n vb(f)_(n+2) vb(y)_(n+2); \
    & W_n: vb(k)_n vb(l)_n vb(f)_(n+2); quad N_n: vb(k)_n vb(l)_n vb(y)_(n+1) vb(y)_(n+2); quad N_(n+1): vb(f)_(n+1) vb(y)_(n+1) vb(y)_(n+2). $
  Each of these sets has at least three elements, so it is a $2$-face. The sum of the numbers $|A| - 2$ is $2 + 1 + 1 + 1 + 2 + 1 = 8 = 2 dot 6 - 4$, so there are no others (see the proof of @prop-exists).

  It remains to check @tab-corner for $n + 1$. The edges of $H$ at $vb(f)_(n+1)$ and $vb(f)_(n+2)$ are the intersections of two of these $2$-faces:
  $ & vb(f)_(n+1) vb(f)_(n+2): U_0, U_1, H; quad vb(f)_(n+1) vb(y)_(n+1): V_(n+1), U_n, N_(n+1), H; quad vb(f)_(n+1) vb(y)_(n+2): U_(n+1), N_(n+1), H; \
    & vb(f)_(n+2) vb(k)_n: U_n, W_n, H; quad vb(f)_(n+2) vb(l)_n: V_n, W_n, H; quad vb(f)_(n+2) vb(y)_(n+2): V_n, U_(n+1), H. $
  The other edges are parts of old edges with the same facets: $vb(f)_(n+1) vb(u)$, $vb(f)_(n+1) vb(k)_(n+1)$, $vb(f)_(n+1) vb(l)_(n+1)$ and $vb(f)_(n+2) vb(u)$. This is the table for $n + 1$, since $vb(k)_n = vb(k)_(n+2)$ and so on.
]

== Uniqueness is inherited

#lemma[
  Let $X$ have a zigzag corner for which the cut is possible. If $X$ is projectively unique, then so is the polytope $X'$ of @lem-cut.
] <lem-inherit>
#proof[
  Let $Z$ be a polytope with the face lattice of $X'$, with the same names, and $H = N_(n+2)$. The lines of the edges $vb(f)_(n+2) vb(u)$ and $vb(y)_(n+2) vb(y)_n$ lie in the $3$-dimensional space $U_(n+1) = V_n = 0$, so they have a common vector $vb(f)_n != 0$. By @tab-corner and @eq-newvertices the first line lies on $U_0, U_1, V_n, W_n$ and the second one on $V_n, U_(n+1), N_n, N_(n+1)$. So $vb(f)_n$ lies on all six facets that are adjacent to $H$.
  The form $N_n$ is zero at $vb(f)_n$ and positive at $vb(f)_(n+2)$ and $vb(u)$. So we can choose the sign of $vb(f)_n$ such that $vb(f)_n = alpha vb(f)_(n+2) - beta vb(u)$ with $alpha, beta > 0$, and then $H(vb(f)_n) = -beta H(vb(u)) < 0$.

  By @lem-undo the facets of $Z$ other than $H$ define the cone $Z^+ = cone(Z, vb(f)_n)$, and $vb(f)_n$ lies on those that are adjacent to $H$ and on no other one. The cone $Z^+$ is pointed: a vector in $Z^+ inter (-Z^+)$ is zero on all facets of $Z$ except $H$. The six facets through $vb(f)_n$ have only the multiples of $vb(f)_n$ in common, because four of them define the first line and four the second one. And $V_(n+1)(vb(f)_n) > 0$.

  So we know all incidences between these facets and the vectors, that is, $vb(f)_n$ and the vertices of $Z$. They are the same as for $X = cone(X', vb(f)_n)$. The incidences determine which of the vectors are vertices, namely those for which no other one lies on all facets that contain it. So $Z^+$ is a polytope with the face lattice of $X$.

  As $X$ is projectively unique, a linear isomorphism maps $X$ onto $Z^+$ and respects the names. By @lem-H it maps $N_(n+2)$ to a positive multiple of $H$. So it maps $X'$ onto $Z$ and respects the names of the two new vertices, too.
]

== The cut is possible forever

#lemma[
  Suppose that some facet $L$ contains $vb(k)_n$ and $vb(y)_n$, but not $vb(f)_n$, and that it does not contain both $vb(y)_(n+1)$ and $vb(l)_n$. Then the cut is possible.
] <lem-test>
#proof[
  Let $H = N_(n+2)$. We have $L(vb(f)_n) > 0 > H(vb(f)_n)$. So $L + kappa H$ vanishes at $vb(f)_n$ for some $kappa > 0$, and it vanishes at $vb(k)_n$. The edge $vb(f)_n vb(k)_n$ lies in exactly the facets $U_n, W_n, N_n$, so
  $ L = -kappa H + beta U_n + epsilon W_n + nu N_n. $
  At $vb(y)_(n+1)$ this is $L = epsilon W_n$, and at $vb(l)_n$ it is $L = beta U_n$. Here $W_n (vb(y)_(n+1))$ and $U_n (vb(l)_n)$ are positive. So $beta, epsilon >= 0$, and by assumption they are not both zero.
  At $vb(y)_n$ the forms $L, N_n$ are zero and $U_n, W_n$ are positive. So $kappa H(vb(y)_n) = beta U_n (vb(y)_n) + epsilon W_n (vb(y)_n) > 0$.
]

#theorem[
  Let $X_0$ be a $4$-polytope with a zigzag corner with number $0$. If the first and the second cut (by $N_2$ and by $N_3$) are possible, then the cut can be repeated forever. If in addition $X_0$ is projectively unique, then so are all the polytopes $X_0, X_1, X_2, ...$ that we obtain. The polytope $X_n$ has $n$ vertices and $n$ facets more than $X_0$.
] <thm-forever>
#proof[
  The facets $U_0, U_1, V_0, V_1, W_0, W_1$ are the same in all $X_n$. They are facets of $X_0$ different from $N_0, N_1$, and $N_2, N_3, ...$ are new. So none of them is one of the $N_j$.

  By @lem-cut and @lem-inherit we only have to show that the cut of $X_n$ is possible for $n >= 2$. We use @lem-test with the old facet $L = N_(n-2)$.
  By @tab-corner for $X_(n-2)$ it contains $vb(k)_(n-2) = vb(k)_n$. The vertex $vb(y)_n$ was new in $X_(n-1)$, and by @eq-newvertices it lies on $N_(n-2)$. The vertex $vb(y)_(n+1)$ is new in $X_n$, and by @eq-newvertices it lies on $N_j$ only for $j = n - 1, n, n + 1$. By @tab-corner $vb(f)_n$ lies on $N_j$ only for $j = n, n + 1$. So $L$ contains $vb(k)_n$ and $vb(y)_n$, but neither $vb(f)_n$ nor $vb(y)_(n+1)$.
]
