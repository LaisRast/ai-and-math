#import "notation.typ": *
#import "fig-section.typ": fig-section

= Sections and cuts <p4-sec-sections>

== Sections <p4-sec-sections-def>

#definition(name: [sections; for $d = 4$ @p2-def-section])[
  Let $d >= 3$. A _section_ of a $d$-polytope $P$ is a set $Sigma$ of $d$ vertices of $P$ such that every $d - 1$ of them lie in a common facet and no facet contains $Sigma$.
] <p4-def-section>

For $d = 3$ this is a _triangular section_ of a $3$-polytope: three vertices of which every two lie in a common face and the three in none. A section depends only on the combinatorial type of $P$. A simplex has no section, because any $d$ of its vertices span a
facet. In the $d$-cube, $d >= 3$, the $d$ neighbours of a vertex $v$ are a section: any $d - 1$ of them lie in a facet through $v$. Proper subsets of a section need not be faces, as the cube shows; so
sections are more general than the _missing simplices_ of a simplicial polytope, the sets of vertices that are not faces while all their proper subsets are. @p4-fig-section shows the case $d = 3$.

#fig-section() <p4-fig-section>

#lemma[
  Let $Sigma$ be a section of a $d$-polytope $P$, $d >= 3$, and $h = aff Sigma$.
  + $Sigma$ is affinely independent, $h$ is a hyperplane, $h inter P = conv Sigma$, and the relative interior of $conv Sigma$ lies in the interior of $P$. The vertices of $P$ in $h$ are the elements of $Sigma$.
  + For every proper face $Theta$ of $P$ the set $Theta inter h$ is a proper face of the simplex $conv Sigma$, possibly empty. If $Theta$ has vertices strictly on both sides of $h$, then $dim(Theta inter h) = dim Theta - 1$ and the relative interior of $Theta inter h$ lies in that of $Theta$.
  + Let $sigma$ be a non-empty proper subset of $Sigma$ and $Theta = cl(sigma)$. Then $Theta inter h = conv sigma$, and either $Theta = conv sigma$, or $dim Theta = abs(sigma)$ and $Theta$ has vertices strictly on both sides of $h$.
  + Any two elements of $Sigma$ are related. No edge of $P$ has its ends strictly on different sides of $h$. A $2$-face with vertices strictly on both sides of $h$ meets $h$ in a diagonal with both ends in $Sigma$.
] <p4-lem-section>

#proof[
  (1) For $a in Sigma$ let $G_a$ be a facet that contains $Sigma without {a}$; it does not contain $a$. Suppose that $Sigma$ is affinely dependent. Then $dim aff Sigma <= d - 2$, and by Carathéodory's theorem every point of $conv Sigma$ lies in the convex hull of $d - 1$ elements
  of $Sigma$, so in a facet. So $conv Sigma$ is a convex subset of $partial P$ and lies in a facet, a contradiction. So $h$ is a hyperplane and $conv Sigma$ a $(d-1)$-simplex. A facet that contains a relative interior point of $conv Sigma$ contains $Sigma$; so there is none, and the relative
  interior of $conv Sigma$ lies in the interior of $P$. For $a in Sigma$ the hyperplane $aff G_a$ meets $h$ in $aff(Sigma without {a})$, because it does not contain $a$, and $h inter P$ lies on the side of it that contains $a$. These $d$ half-spaces of $h$ intersect in $conv Sigma$. So $h inter P subset conv Sigma$, and
  equality holds. A vertex of $P$ in $conv Sigma$ is a vertex of $conv Sigma$.

  (2) Let $ell$ be an affine function with $ell >= 0$ on $P$ and $Theta = P inter {ell = 0}$. By (1), $Theta inter h$ is the set of the zeros of $ell$ on $conv Sigma$, a face of $conv Sigma$. It is not $conv Sigma$, since no facet contains $Sigma$. If $Theta$ has vertices strictly on both sides of $h$, then $h$ meets the relative interior of $Theta$
  and does not contain $Theta$. This gives the second statement.

  (3) The points of $conv sigma$ lie in a facet, so $Theta != P$. For $a in.not sigma$ the facet $G_a$ contains $sigma$, so $Theta subset G_a$. Hence $Theta inter h subset conv Sigma inter inter.big_(a in.not sigma) aff(Sigma without {a}) = conv sigma$, and equality holds. If $Theta subset h$, then $Theta = conv sigma$. Otherwise let $vb(z)$ be a relative interior point of $conv sigma$.
  A face that contains $vb(z)$ contains $sigma$, so $vb(z)$ is a relative interior point of $Theta$. So $h$ meets the relative interior of $Theta$ and does not contain $Theta$. So $Theta$ has vertices strictly on both sides of $h$, and $dim Theta = dim(Theta inter h) + 1 = abs(sigma)$.

  (4) The first statement is (3) for $abs(sigma) = 2$. Let $Theta$ be an edge with ends strictly on both sides. By (2) the point $Theta inter h$ is a vertex of $conv Sigma$, so a vertex of $P$, and it lies in the relative interior of $Theta$, which is impossible. For a $2$-face $Theta$ with vertices strictly on both sides, $Theta inter h$ is by (2) an edge $x y$ of $conv Sigma$ whose relative interior lies in that of
  $Theta$; and $x$, $y$ are vertices of $Theta$.
]

== The cut at a section <p4-sec-cut>

Let $Sigma$ be a section of the $d$-polytope $P$ and $h = aff Sigma$. The two closed half-spaces of $h$ meet $P$ in two polytopes $Q_1$, $Q_2$, the _pieces_ of $P$ at $Sigma$. By @p4-lem-section (1) both are $d$-dimensional and have the facet $conv Sigma$. A vertex of $P$ in $Q_k without h$ is _on side $k$_.

#proposition(name: [the cut at a section; for $d = 4$ @p2-prop-cut])[
  Let $Sigma$ be a section of a $d$-polytope $P$, $d >= 3$, with the pieces $Q_1$, $Q_2$.
  + The faces of $Q_k$ in $h$ are the faces of $conv Sigma$. The other faces of $Q_k$ are the sets $Theta inter Q_k$ for the faces $Theta$ of $P$ with a vertex on side $k$, and $dim(Theta inter Q_k) = dim Theta$. The vertices of $Q_k$ are the vertices of $P$ in $Q_k$.
  + The vertices on side $1$ and the vertices on side $2$ are the two connected components of the graph of $P$ without $Sigma$; both are non-empty.
  + Let $M$ be the set of the ridges of the simplex $conv Sigma$ that are not faces of $P$. The facets of $P$ with vertices on both sides, the _cut_ facets, correspond to the elements of $M$: the cut facet $G$ of $tau in M$ is the only facet of $P$ that contains $tau$, $G inter h = tau$, and the relative interior of $tau$ lies in that of $G$. A ridge $tau in.not M$ of $conv Sigma$ is a ridge of $P$, and the two facets of $P$ that
    contain it have no vertices on side $2$ and no vertices on side $1$, respectively.
] <p4-prop-cut>

We write $m = abs(M)$, so $0 <= m <= d$. By (2) and (3) the pieces and the set $M$ depend only on the type of $P$ and on $Sigma$.

#proof[
  (1) By @p4-lem-section (1), $Q_k inter h = conv Sigma$ is a facet of $Q_k$, and its faces are the faces of $Q_k$ in $h$. Let $vb(z) in Q_k without h$. The affine function that defines $Q_k$ in $P$ is positive at $vb(z)$; so the smallest face of $Q_k$ that contains $vb(z)$ is $Theta inter Q_k$, where $Theta$ is the smallest face of
  $P$ that contains $vb(z)$, and near $vb(z)$ the two faces coincide, so they have the same dimension. If $Theta$ is a face of $P$ with a vertex on side $k$, then it has a relative interior point in $Q_k without h$. This gives the description of the faces outside $h$; for dimension $0$ it says that a vertex of $Q_k$
  outside $h$ is a vertex of $P$. Conversely a vertex of $P$ in $Q_k$ is a vertex of $Q_k$.

  (2) Since $Q_k$ is $d$-dimensional, it has a vertex outside $h$, so there are vertices on both sides. By @p4-lem-section (4) no edge joins the two sides. Let $chi$ be an affine function with $chi = 0$ on $h$ and $chi > 0$ on side $k$. From every vertex on side $k$ there is a path in the graph of $P$ along which $chi$ increases, to
  the face of $P$ where $chi$ is maximal, and the graph of this face is connected. All vertices of these paths and of this face are on side $k$.

  (3) Let $G$ be a cut facet. By @p4-lem-section (2), $G inter h$ is a face of $conv Sigma$ of dimension $d - 2$, so a ridge $tau$ of $conv Sigma$, and its relative interior lies in that of $G$. So $G$ is the only facet that contains $tau$, and $tau$ is not a face of $P$, since a face that meets the relative interior of $G$ contains $G$. So
  $tau in M$. Conversely let $tau$ be any ridge of $conv Sigma$. It is a ridge of $Q_k$, so by (1) it lies in exactly one facet of $Q_k$ other than $conv Sigma$; let this be $G_k inter Q_k$ with a facet $G_k$ of $P$. If $G_1 = G_2$, then this facet is cut, and $G_1 inter h$ is a proper face of $conv Sigma$ that contains $tau$, so it is $tau$. By what we have shown,
  $tau in M$. If $G_1 != G_2$, then neither is cut, since a cut facet that contains $tau$ meets $h$ in $tau$ and is then the only facet that contains $tau$. So $G_1$ has no vertex on side $2$ and $G_2$ has none on side $1$, and $G_1 inter G_2$ is a face of $P$ that lies in $h$. It is a proper face of $conv Sigma$ and contains $tau$, so
  it is $tau$. So $tau$ is a ridge of $P$ and $tau in.not M$.
]

#proposition(name: [$g_2$ is additive])[
  Let $Sigma$ be a section of a $d$-polytope $P$, $d >= 3$, with the pieces $Q_1$, $Q_2$. Then $g_2(P) = g_2(Q_1) + g_2(Q_2)$. So $P$ is elementary if and only if both pieces are.
] <p4-prop-additive>

#proof[
  Let $h = aff Sigma$. By @p4-lem-section (4) every $2$-face of $P$ with vertices on both sides is divided by $h$ along a diagonal. Choose the triangulations of the $2$-faces of $P$ such that all these diagonals are used. A $2$-face that lies in $h$ is a $2$-face of the simplex $conv Sigma$, so it is a triangle. By @p4-lem-section (4) any two elements of $Sigma$ are the ends of an
  edge of $P$ or of a diagonal in $h$ of a $2$-face. If the $2$-face $R$ has a diagonal in $h$ with ends in $Sigma$, then $h$ meets the relative interior of $R$, and $R$ does not lie in $h$, since $R$ is not a triangle; so $R$ has vertices on both sides. So all $binom(d, 2)$ pairs in $Sigma$ are bars of $P$, and they are the bars of $P$ with both ends in $h$. No bar has its
  ends on different sides: it is not an edge (@p4-lem-section (4)), and a diagonal of a $2$-face $R$ with ends on different sides would cross the diagonal $R inter h$, which is a bar.

  By @p4-prop-cut (1) the $2$-faces of $Q_k$ are $2$-faces of $conv Sigma$, $2$-faces of $P$ in $Q_k$, and the parts in $Q_k$ of the divided $2$-faces of $P$; all of them are triangulated. The bars of this framework of $Q_k$ are the pairs in $Sigma$ and the bars of $P$ with at least one end on side $k$. So
  $bars(Q_1) + bars(Q_2) = bars(P) + binom(d, 2)$. Further $f_0(Q_1) + f_0(Q_2) = f_0(P) + d$. By @p4-eq-g2,
  $ g_2(Q_1) + g_2(Q_2) - g_2(P) = binom(d, 2) - d^2 + binom(d + 1, 2) = 0 . $
  The last statement follows, because $g_2 >= 0$ (@p4-thm-rigid).
]

#remark[
  The count shows why one cuts along simplices. Suppose that a hyperplane meets the interior of $P$ and meets $P$ in the polytope $C$, that all vertices of $C$ are vertices of $P$, and that the bars of a framework of Kalai of $C$ are bars of $P$. The same count gives for the two parts
  $ g_2(Q_1) + g_2(Q_2) - g_2(P) = bars(C) - d f_0(C) + binom(d + 1, 2) = g_2(C) + d - f_0(C) , $
  which is $g_2(C) - g_1(C)$. If $C$ is elementary but not a simplex, this is negative.
] <p4-rem-slices>

== Sections are the separating sets of $d$ vertices <p4-sec-separators>

#lemma(name: "contained in [PV21, Lemma 1]")[
  Let $P$ be a $d$-polytope and $L$ an affine subspace of dimension at most $d - 2$. The graph of $P$ without the vertices in $L$ is connected.
] <p4-lem-flat>

#proof[
  We may assume that $vb(0) in L$, so that $L$ is a linear subspace; for $L = emptyset$ there is nothing to prove. For a linear form $ell$, the vertices with $ell > 0$ induce a connected graph if there are any, because from each of them a path along which $ell$ increases leads to the face where $ell$ is maximal. Let $x$, $y$ be
  vertices outside $L$, and let $overline(vb(x))$, $overline(vb(y))$ be the images of $vb(x)$, $vb(y)$ in $bb(R)^d \/ L$; they are not zero. If a linear form that vanishes on $L$ is positive at $x$ and at $y$, then $x$ and $y$ are joined by a path outside $L$. Otherwise no
  linear form on $bb(R)^d \/ L$ is positive at both $overline(vb(x))$ and $overline(vb(y))$, so $overline(vb(y))$ is a negative multiple of $overline(vb(x))$. The span of $L$ and $vb(x)$ has dimension at most $d - 1$; so there is a vertex $z$ outside it. Then $overline(vb(z))$ is not a multiple of $overline(vb(x))$, nor of $overline(vb(y))$, and by the first case $x$ and $z$, and $z$ and $y$, are joined by paths outside $L$.
]

#proposition(name: [sections and separating sets])[
  Let $P$ be a $d$-polytope, $d >= 3$, and $S$ a set of $d$ vertices. Then $S$ is a section of $P$ if and only if the graph of $P$ without $S$ is not connected.
] <p4-prop-separators>

#proof[
  If $S$ is a section, use @p4-prop-cut (2). Conversely suppose that the graph of $P$ without $S$ is not connected.

  _$S$ is affinely independent._ Otherwise $S$ lies in an affine subspace $L$ of dimension at most $d - 2$. The vertices outside $L$ induce a connected graph (@p4-lem-flat). A vertex $w in L$ has a neighbour outside $L$, because $N[w]$ affinely spans $bb(R)^d$. So the graph without $S$ is connected, a contradiction.

  _The hyperplane $h = aff S$ meets the interior of $P$, and $S$ is the set of the vertices in $h$._ The vertices strictly on one side of $h$ induce a connected graph if there are any, as in the proof of @p4-lem-flat. If $h$ does not meet the interior of $P$, then all vertices outside $h$ are on one side, and every vertex in
  $h without S$ has a neighbour outside $h$; so the graph without $S$ is connected, a contradiction. So $h$ meets the interior of $P$, and there are vertices strictly on both sides. If there were a vertex $w in h without S$, it would have neighbours strictly on both sides of $h$, because $P$ lies in the cone with apex $vb(w)$
  spanned by the edges at $w$; so the graph without $S$ would be connected. This proves the claim. For the same reason no edge joins the two sides.

  _$h inter P = conv S$._ A vertex $vb(z)$ of the polytope $h inter P$ is a relative interior point of a face $Theta$ of $P$, and $h$ meets the relative interior of $Theta$ in the point $vb(z)$ only. So $dim Theta <= 1$. If $Theta$ is an edge, it is not contained in $h$, and its ends are strictly on different sides of $h$, which is
  excluded. So $vb(z)$ is a vertex of $P$ in $h$, that is, an element of $S$.

  _Conclusion._ Let $a in S$. Since $h$ meets the interior of $P$, the relative boundary of $h inter P = conv S$ lies in $partial P$. It contains the convex set $conv(S without {a})$, which therefore lies in a facet. No facet contains $S$, because $conv S$ contains interior points of $P$.
]

#corollary[
  Let $P$ be a $d$-polytope, $d >= 3$.
  + $P$ has no section if and only if $P$ is a simplex or its graph is $(d+1)$-connected.
  + If $v$ is a simple vertex of $P$ and $P$ is not a simplex, then $N(v)$ is a section of $P$, and one of the two pieces is the simplex $conv N[v]$.
] <p4-cor-no-section>

#proof[
  (1) Let $P$ be not a simplex, so $f_0 >= d + 2$. By Balinski's theorem (@p4-thm-balinski) fewer than $d$ vertices never separate the graph; so it is $(d+1)$-connected if and only if no set of $d$ vertices separates it. Use @p4-prop-separators.

  (2) The set $N(v)$ has $d$ elements, and without it the vertex $v$ is isolated, while there are other vertices. So $N(v)$ is a section, $v$ is alone on its side, and the piece is $conv N[v]$.
]

So a $3$-polytope other than the tetrahedron has no triangular section if and only if its graph is $4$-connected.

#remark[
  Pineda-Villavicencio proves that a set $X$ of $d$ vertices that separates the graph of a $d$-polytope is affinely independent [PV21, Lemma 1]; that for every $x in X$ the set $X without {x}$ lies in the link of $x$ and separates it [PV21, Thm 3]; and that for a simplicial polytope $X$ is a missing simplex [PV21, Cor. 4], which is called known there.
  The implication "separating $=>$ section" can also be derived from [PV21, Lemma 1, Thm 3] by induction on $d$. We found @p4-prop-separators stated neither there nor in the other papers that we cite. We have not compared it with the chapter on connectivity in the book [PV24].
] <p4-rem-separators>
