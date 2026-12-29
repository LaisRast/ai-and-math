#import "notation.typ": *

= Flag-peelability <p5-sec-peeling>

_Flag-independent_ sets of vertices of a facet, or of facets through a vertex, and _flag-peelable_ polytopes were defined in @p1-sec-peel for all $d >= 3$; the method is that of [RSZ20, Thm 3.17]. Sets with at most three elements are flag-independent. A larger set of vertices of a facet is flag-independent if it has an element that does not lie in the smallest face containing the others, and the others form a flag-independent set; for facets the definition is the polar one. The polytope is flag-peelable if the bipartite graph of the incidences between vertices and facets can be emptied by deleting one node at a time, each time a node whose remaining neighbours are flag-independent.

Independence refers to the faces of $P$ and not to the remaining nodes. If $P$ is flag-peelable, then the incidence equations are independent at every realization (@p1-prop-peel). We use the following criteria, which follow from the definition.
$ #block(width: 78%)[#align(center)[Facets $G_1, ..., G_k$ through a vertex are flag-independent if for every $i >= 4$ some vertex of $P$ lies in $G_1, ..., G_(i - 1)$ and not in $G_i$.]] $ <p5-eq-crit-facets>
$ #block(width: 78%)[#align(center)[Vertices $x_1, ..., x_k$ of a facet are flag-independent if for every $i >= 4$ some facet of $P$ contains $x_1, ..., x_(i - 1)$ and not $x_i$.]] $ <p5-eq-crit-vertices>
For example, if $Sigma$ is a section of $P$, then every set of at most $d - 1$ elements of $Sigma$ is flag-independent, because for every $p in Sigma$ there is a facet that contains $Sigma without {p}$ and not $p$.

For a $3$-polytope $K$ let $I(K)$ be the bipartite graph of the incidences between its vertices and its faces.

Here is what we need from Part II (@p2-lem-peel-count). Let $K$ be not a tetrahedron, let $tau$ be a triangular face of $K$, and let $J_0$ be the set of the three vertices of $tau$ and the three faces that share an edge with $tau$. _If $J$ is a non-empty set of nodes of $I(K)$ that contains neither $tau$ nor an element of $J_0$, then some node of $J$ has at most three neighbours in $J union J_0$. The same holds with $J_0 = emptyset$ and any non-empty set $J$ of nodes._

#theorem(name: [for $d = 4$ @p2-thm-peelable])[
  Every elementary $d$-polytope, $d >= 3$, is flag-peelable.
] <p5-thm-peelable>

#proof[
  For $d = 3$ use @p2-lem-peel-count with $J_0 = emptyset$, or @p1-ex-peel-three. Let $d >= 4$. We cut $P$ repeatedly and delete nodes at the same time.

  _The state._ At every time there are a polytope $Q$ ("what is left") and a set of simplex facets of $Q$, the _marked_ facets, which are seams of earlier cuts. The remaining nodes are the vertices of $Q$ and the unmarked facets of $Q$. Here all vertices of $Q$ are vertices of $P$, and an unmarked facet $G$ of $Q$ stands for a facet $hat(G)$ of $P$ with $G = hat(G) inter Q$, so with $vert G = vert hat(G) inter vert Q$; different facets $G$ stand for different facets $hat(G)$. At the beginning $Q = P$, and
  no facet is marked. By @p4-lem-sections-of-pieces (1), applied repeatedly, all sections of $Q$ are sections of $P$. We verify @p5-eq-crit-facets with vertices of $Q$ and @p5-eq-crit-vertices with unmarked facets of $Q$. This is allowed, since a vertex of $Q$ lies in $G$ if and only if it lies in $hat(G)$. It does not matter here whether these vertices and facets have already been deleted.

  _A step._ Suppose that $Q$ has a section. By @p5-lem-smallest $Q$ has a section $Sigma$ with a piece $B$ that has no section. Let $Q'$ be the other piece. Marked facets are simplices, so they are not cut, and each of them is a facet of $B$ or of $Q'$. As $Q$ is elementary (all pieces of $P$ are), $B in BB_d$. Let $J_0$ be the set of the elements of $Sigma$ and of the $d$ facets of $B$ adjacent to $conv Sigma$. We first delete all other remaining nodes of $B$, that is,
  $ #block(width: 80%)[#align(center)[the vertices of $B$ outside $Sigma$ and the unmarked facets of $B$ that are not adjacent to $conv Sigma$,]] $ <p5-eq-inside>
  in an order that is given below. By @p4-prop-cut (3) these facets of $B$ are facets of $Q$, and at a vertex outside $Sigma$ the facets of $Q$ correspond to the facets of $B$. Afterwards no vertex on the side of $B$ is left. An unmarked facet of $B$ that is adjacent to $conv Sigma$ at a ridge $tau in.not M(Sigma)$ is a facet of $Q$, and only the vertices of $tau$ are left in it. They are flag-independent, and we delete this facet. A facet of $Q$ that is cut by $Sigma$ is not deleted; from now on it is represented by its part in $Q'$. So
  the remaining nodes are the vertices of $Q'$ and the unmarked facets of $Q'$, where we mark $conv Sigma$ in addition. We continue with $Q'$.

  _The order in $B$, if $B$ is a simplex._ Let $Sigma = {p_1, ..., p_d}$, and let $v$ be the other vertex. There are no facets in @p5-eq-inside. The remaining facets at $v$ are among the facets $B without {p_i}$. The vertex $p_i$ lies in all of them except $B without {p_i}$. So @p5-eq-crit-facets holds in any order, and $v$ can be deleted.

  _$B = E * K$, $K$ not a tetrahedron._ Then $conv Sigma = E * tau$ for a triangle $tau$ of $K$. The facets adjacent to $conv Sigma$ are the $(E without {x}) * K$, $x in E$, and the $E * R$ for the three faces $R$ of $K$ that share an edge with $tau$. So the nodes in @p5-eq-inside are vertices $y in.not tau$ of $K$ and facets $E * R$; they correspond to a set $J$ of nodes of $I(K)$ as in @p2-lem-peel-count. As long as $J != emptyset$, some node of $J$ has at most three neighbours in $J union J_0$, where now $J_0$ is the set in @p2-lem-peel-count. We delete it.
  - If it is a vertex $y$, then its remaining facets are at most three facets $E * R_i$ and some of the $(E without {x}) * K$, $x in E$. Put the $E * R_i$ first. The vertex $x$ lies in all of these facets except $(E without {x}) * K$. So @p5-eq-crit-facets holds.
  - If it is a facet $E * R$, then its remaining vertices are at most three vertices of $K$ and the elements of $E$. Put the vertices of $K$ first. For $x in E$ the facet $(E without {x}) * K$ is not a simplex, so it is not marked. It contains all of these vertices except $x$. So @p5-eq-crit-vertices holds.

  _$B = E * hyp(m)$._ We may assume $conv Sigma = E * T_m$. The facets adjacent to it are the $(E without {x}) * hyp(m)$ and the $E * O_k$, $k < m$. None of these facets, and also not $E * O_m$, is a simplex; so they are not marked. First delete the unmarked facets $E * T_i$, $i < m$. The vertex $i l$ of $E * T_i$ is missed by the facet $E * O_l$, which contains all other vertices of $E * T_i$, and $x in E$ is missed by $(E without {x}) * hyp(m)$, which contains all others. So @p5-eq-crit-vertices holds. Next delete the vertices $i l$ with $i, l < m$. Such a
  vertex lies only in the remaining facets $E * O_k$ with $k != i, l$ and $(E without {x}) * hyp(m)$. The vertex $i k$ lies in all of them except $E * O_k$, and $x$ lies in all of them except $(E without {x}) * hyp(m)$. So @p5-eq-crit-facets holds. Finally only the vertices in $E$ are left in $E * O_m$. They are flag-independent, by the facets $(E without {x}) * hyp(m)$, and we delete $E * O_m$.

  _The end._ If $Q$ has no section, then $Q in BB_d$. If $Q$ is a simplex, every vertex lies in at most $d$ remaining facets, which are independent as above. Delete the vertices and then the facets. If $Q = E * K$, delete the vertices of $K$ and the unmarked facets $E * R$ as above, now with $J_0 = emptyset$. If $Q = E * hyp(m)$, delete the unmarked $E * T_i$ for all $i <= m$, then the vertices $i l$, as above. In both cases the remaining facets have only vertices in $E$ left. Subsets of $E$ are flag-independent by the facets
  $(E without {x}) * K$, respectively $(E without {x}) * hyp(m)$. Delete the facets and then the elements of $E$.
]

For $d >= 5$ this is not an independent proof that the incidence equations of an elementary polytope are independent, because the classification (@p4-thm-classification) uses this independence.
