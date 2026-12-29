#import "../preamble.typ": *

= Introduction <sec-intro>

== The lower bound theorem and Kalai's conjecture

For a $d$-polytope $P$ let $f_k = f_k (P)$ be the number of its $k$-dimensional faces. A _stacked_ $d$-polytope is obtained from the $d$-simplex by repeatedly placing a pyramid on a facet. All stacked $d$-polytopes with $n$ vertices have the same number $phi_k (n, d)$ of $k$-faces, namely
$ phi_k (n, d) &= binom(d, k) n - k binom(d + 1, k + 1) quad (1 <= k <= d - 2), \ phi_(d-1) (n, d) &= (d - 1) n - (d + 1)(d - 2) , $ <eq-phi>
and $phi_0 (n, d) = n$. The lower bound theorem of Barnette [Bar73] says that $f_k (P) >= phi_k (n, d)$ for every _simplicial_ $d$-polytope with $n$ vertices. For $d >= 4$ equality for one $k$ with $1 <= k <= d - 1$ holds only for stacked polytopes; see Kalai [Kal87, Thm 1.1].

For general polytopes the inequality is false: the $3$-cube has $12$ edges, and $phi_1 (8, 3) = 18$. The faces of the cube are not simplices, and one has to correct for that. For a polytope $F$ put $g_1 (F) = f_0 (F) - dim F - 1$; this number is non-negative and vanishes only for simplices. For a $d$-polytope $P$ let
$ gr(1, j) = gr(1, j) (P) = sum_(dim F = j) g_1 (F) , $
the sum over all $j$-dimensional faces $F$ of $P$, $0 <= j <= d - 1$. In 1994 Kalai proposed "what seems to be the right 'analogs' of the lower bound inequalities for general polytopes" [Kal94, §4.5].

#conjecture(name: [Kalai [Kal94, Conjecture 17]])[
  Let $P$ be a $d$-polytope (and more generally an abstract polytope) with $n$ vertices. Then
  $ f_k + gr(1, k) + gr(1, k+1) >= phi_k (n, d) quad (k < d - 1), wide f_(d-1) + gr(1, d-1) >= phi_(d-1) (n, d) . $ <eq-kalai>
  Equality holds if and only if $P$ is an elementary polytope.
] <conj-kalai>

A $d$-polytope is _elementary_ if $g_2 (P) = 0$, where $g_2 (P)$ is the second toric $g$-number. This number can be described without the toric theory: triangulate the $2$-faces of $P$ without new vertices; then, for $d >= 3$, $g_2 (P) = b - d f_0 + binom(d+1, 2)$, where $b = f_1 + gr(1, 2)$ is the number of edges and diagonals. All $3$-polytopes are elementary. The simplicial elementary polytopes of dimension at least $4$ are the stacked ones, but there are many others. All pyramids over $3$-polytopes are elementary. So is the hypersimplex $Delta(m, 2)$, $m >= 5$, the convex hull of the vectors with two entries $1$ and $m - 2$ entries $0$: it has dimension $m - 1$ and $f_0 = binom(m, 2)$ vertices, each on $2(m - 2)$ edges, and all its $2$-faces are triangles, so $g_2 = (m - 2) f_0 - (m - 1) f_0 + f_0 = 0$.

Two remarks on the equality clause. Kalai gives no lower bound for $k$. For $k = 0$ both sides of @eq-kalai are equal to $n$ for every $P$, so the clause can only be meant for $k >= 1$. For $d = 3$ equality always holds, in agreement with the fact that all $3$-polytopes are elementary; see @ex-small.

We treat the conjecture for convex polytopes.

#theorem[
  Let $P$ be a convex $d$-polytope with $n$ vertices, $d >= 2$. Then the inequalities @eq-kalai hold for all $0 <= k <= d - 1$. If $d >= 4$ and equality holds for one $k$ with $1 <= k <= d - 1$, then $P$ is elementary. If $P$ is elementary, then equality holds for all $k$.
] <thm-main>

The inequality is @cor-inequality, the equality case is @thm-equality. For abstract polytopes, which Kalai includes, we prove nothing; see @sec-limits.

== The case of facets

For $k = d - 1$ the correction term is $sum_F (f_0 (F) - d)$ over the facets, so the inequality is a statement on the number $f_(0,d-1)$ of incident pairs of a vertex and a facet.

#corollary[
  For every $d$-polytope $P$, $d >= 2$,
  $ f_(0,d-1) >= (d - 1)(f_0 + f_(d-1)) - (d + 1)(d - 2) . $ <eq-incidences>
  For $d >= 4$ equality holds if and only if $P$ is elementary.
] <cor-incidences>

#proof[
  We have $sum_F f_0 (F) = f_(0,d-1)$, so $f_(d-1) + gr(1, d-1) = f_(0,d-1) - (d - 1) f_(d-1)$. Insert this in @thm-main for $k = d - 1$.
]

The inequality is symmetric in vertices and facets. So for $d >= 4$ the corollary shows again that the polar of an elementary polytope is elementary, a theorem of Kalai [Kal94, Thm 4.2], [Bra06, Thm 4.5]. For $d = 4$ it is the inequality $g_2 >= 0$.

Katz used the case $d = 4$ in [Kat26]. The following polytopes go back to Lovász [Lov83]. A polytope $P subset RR^d$ inscribed in the unit sphere is _anti-self-polar_ if its polar is $P^* = -c P$ for some $c > 0$. The _diameter graph_ of $P$ joins two vertices if their distance is the largest one that occurs. Katz proved the inequality of the next corollary for $d = 4$, where he had conjectured it in 1989 [Kat89]. For $d = 3$ its right side is $2 n - 2$, and equality always holds, because all inequalities @eq-kalai are equations for $d = 3$.

#corollary(name: [the inequality for $d = 4$: Katz [Kat26, Thm 1]])[
  Let $P$ be an anti-self-polar $d$-polytope with $n$ vertices, $d >= 2$. Its diameter graph has at least
  $ (d - 1) n - ((d + 1)(d - 2)) / 2 $
  edges. For $d >= 4$ equality holds if and only if $P$ is elementary.
] <cor-katz>

#proof[
  We follow [Kat26]. The origin is an interior point of $P$, since $P^*$ is bounded. The facets of $P^*$ lie in the hyperplanes $chevron.l vb(x), vb(v) chevron.r = 1$, $vb(v)$ a vertex of $P$. Since $P = -P^* \/ c$, the facets of $P$ are the sets $F_(vb(v)) = {vb(x) in P : chevron.l vb(x), vb(v) chevron.r = -1 \/ c}$, and $chevron.l vb(x), vb(v) chevron.r >= -1 \/ c$ on $P$. For vertices $vb(v), vb(w)$, which are unit vectors, $|vb(v) - vb(w)|^2 = 2 - 2 chevron.l vb(v), vb(w) chevron.r <= 2 + 2 \/ c$, with equality if and only if $vb(w) in F_(vb(v))$. So $sqrt(2 + 2 \/ c)$ is the largest distance, and the number of incident pairs of a vertex and a facet is twice the number of edges of the diameter graph. Moreover $f_(d-1) = f_0 = n$. Now use @cor-incidences.
]

The history of the case $d = 4$ is not simple. The two steps of the proof, the equation $f_(0,d-1) = 2 e$ for the number $e$ of edges of the diameter graph in every dimension, and the bound $e >= 3 n - 5$ for $d = 4$, are also in an earlier preprint of Katz, Mémoli and Wang [KMW23, Lemma 4.17, Thm 4.21]. That preprint was withdrawn later; the reason given on arXiv is "Content disagreement among the authors". We mention it because of the overlap, and do not use it. The authors also conjectured that $e = 3 n - 5$ for every anti-self-polar $4$-polytope [KMW23, Conjecture 4.22], and reported numerical experiments that agree with this. By @cor-katz this would mean that all these polytopes are elementary.

== What was known <sec-known>

- For $k = 1$ the inequality says $g_2 (P) >= 0$, as Kalai notes; this is a theorem of Whiteley and Kalai, and the equality clause is the definition of "elementary". For $d = 4$ all cases reduce to $k = 1$ (@ex-small).
- For simplicial $P$ all correction terms vanish, and one has the lower bound theorem. More generally, if all faces of dimension at most $k + 1 <= d - 1$ are simplices, then @eq-kalai says $f_k >= phi_k (n, d)$; this is due to Kalai, see [NPUY20, proof of Thm 3.1] and the correction to [Kal87, Thm 12.2] given there.
- A polytope is _almost simplicial_ if all its facets except possibly one, $F$, are simplices. Nevo, Pineda-Villavicencio, Ugon and Yost [NPUY20] proved a lower bound theorem for this class. It is exactly the restriction of @eq-kalai to the class, as we show in @prop-asp.
- For $d = 5$, and for $k = 2$ in every dimension, the conjecture follows from $g_2 >= 0$ and an identity of Kalai (@prop-k2 and @prop-d5). We did not find this in the literature.
- Adiprasito, Burens and Nevo [ABN18] study the generalized lower bound theorem for polytopes whose skeleton of low dimension is simplicial, with the same module $IH$ that we use, and they ask which polytopes have a vanishing toric number $g_k$. Their inequalities are different from @eq-kalai.

Kalai suspected that these inequalities are independent for general polytopes. We understand this as follows: they do not follow from $g_i >= 0$ by the operations known then. He also expressed "some hope that certain rigidity type argument may be useful for a proof" [Kal94, §4.5]. For $d = 6, 7$ and $k >= 3$ the first statement is supported by a computation (@comp-independent). Our proof does not use rigidity.

We did not find a proof of @conj-kalai or of @conj-general below in the literature. This does not say much, because our search was limited: general searches on the web, the titles of the papers that cite [Kal94], and a look into [Bra06], [ABN18], [NPUY20], [Ehr05] and [Wer09]. We did not see the papers and the thesis of Stenson on inequalities for flag numbers (for example [Ste04]) or the thesis of Meisinger, and we did not ask an expert. We quote [Kal94] from the version on the author's web page and did not compare it with the printed book.

== The generalized lower bound inequalities <sec-intro-general>

The number $g_1$ is the first of the toric $g$-numbers $g_0 = 1, g_1, g_2, dots$ of Stanley [Sta87]; see @sec-toric. For a simplicial polytope the inequalities $g_a >= 0$ are the generalized lower bound inequalities. In the same section Kalai suggested an analogue of them for the face numbers of general polytopes, which contains @conj-kalai as the first case. For a $d$-polytope $P$ write
$ gr(a, j) = sum_(dim F = j) g_a (F) quad (0 <= j <= d - 1), $
so $gr(0, j) = f_j$. We set $gr(a, j) = 0$ for $j >= d$.

#theorem[
  Let $P$ be a convex $d$-polytope, $d >= 1$, let $m >= 0$ and $0 <= k <= d - 1$. Then
  $ sum_(a=0)^m sum_(r >= 0) binom(a, r) gr(a, k + r) >= sum_(a=0)^m g_a (P) c_a (d, k), wide c_a (d, k) = binom(d - a + 1, k + 1 - a) - binom(a, d - k) . $ <eq-general>
  For $m >= floor(d\/2)$ equality holds.
] <thm-general>

The coefficients $c_a (d, k)$ are non-negative for $a <= d\/2$ (@lem-coefficients). For $a > d\/2$ we have $g_a (P) = 0$, and the term is read as $0$. For $m = 0$ the inequality is $f_k >= binom(d+1, k+1)$, for $m = 1$ it is @eq-kalai. The numbers on the left are the _fake face numbers_ of Kalai, truncated after $a = m$, and in @rem-conj18 we explain that @thm-general is his Conjecture 18, up to an obvious correction of the indices. The equality case of @eq-general is open for $m >= 2$; see @rem-equality-general.

== The idea of the proof <sec-idea>

For a simplicial polytope $P$ the $h$-numbers are the dimensions of the graded pieces of a ring, the ring of piecewise polynomial functions on the fan over the faces of $P$, modulo the global linear functions. For a general polytope this ring has to be replaced by a module $M$, the space of global sections of the _minimal extension sheaf_ of Barthel, Brasselet, Fieseler and Kaup [BBFK02] and of Bressler and Lunts [BL03]. It is a free module over the ring $A$ of polynomials on $RR^d$. The sheaf also has a module $Ls(sigma)$ for every cone $sigma$ of the fan, whose number of generators of degree $a$ is the toric number $g_a (F)$ of the face $F$ below $sigma$. So the left side of @eq-general is built from local data and the right side from global data. We compare them by restricting everything to a generic linear subspace $U$ of dimension $d - k$ and looking at degree $k + 1$.

For $m = 1$ and a simplicial polytope the argument is short. For a cone $sigma$ over a $(k+r)$-face, $r >= 0$, let $T_sigma$ be the intersection of $U$ with the linear span of $sigma$; its dimension is $r + 1$. For smaller cones the intersection is $0$. An element of degree $k + 1$ of the restricted module gives a polynomial of degree $k + 1$ on every $T_sigma$. Suppose that these polynomials vanish on the lines $T_sigma$ with $r = 0$. Then they all vanish, by induction on $r$: on $T_sigma$ with $r >= 1$ the polynomial vanishes on $k + r + 1$ different hyperplanes, one for each facet of $sigma$, and its degree $k + 1$ is smaller than their number. So the part of degree $k + 1$ of the restricted module has dimension at most $f_k$. For a general polytope there are non-zero elements that vanish on the lines. Karu's theorem controls their number, and this gives the terms $gr(a, k+r)$ with $r >= 1$. @ex-square and @ex-cube show this for the cone over a square and for the cube.

For the equality case one compares ranks and determinants for $k = d - 1$, and dimensions for smaller $k$; both times equality for $P$ forces equality for all facets, and one uses induction.

_The case of facets is easier._ For $k = d - 1$ the subspace $U$ is a line and only cones of dimension $d$ meet it. Then it is enough to compare the ranks of two free modules, and the bound for single cones (@lem-one-cone) is not needed; see @rem-facets-short.

== What is used

The text is self-contained apart from published theorems, which we quote with their sources: the theorems on combinatorial intersection cohomology in @sec-sheaf, among them the hard Lefschetz theorem of Karu; the non-negativity and the monotonicity of the toric $g$-numbers and Kalai's theorem that $g_k = 0$ implies $g_(k+1) = 0$ (@sec-toric); and, only in @sec-g2, an identity of Kalai. No proof uses a computer, but we tested the statements by computer (@sec-checks).
