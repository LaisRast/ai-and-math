#import "notation.typ": *

= Overview <p1-sec-intro>

The _realization space_ of a $d$-polytope is the space of all polytopes with the same
labelled face lattice. A realization can be described by its vertices
$vb(w)_1, ..., vb(w)_n in bb(R)^d$ together with vectors $vb(b)_1, ..., vb(b)_m in bb(R)^d$ such that the $j$-th
facet lies in the hyperplane ${vb(y) : vb(b)_j dot vb(y) = 1}$ (this requires $vb(0)$ in the interior). These are $d(n + m)$ unknowns, and they
satisfy one equation
$ vb(w)_i dot vb(b)_j = 1 $
for each of the $mu$ incident pairs of a vertex $i$ and a facet $j$; up to open conditions,
these equations describe the realization space (@p1-prop-rzero-pre). The number of unknowns
minus the number of equations,
$ NG = d (n + m) - mu, $
is the _natural guess_ for the dimension of the realization space [Zie11], [RSZ20, Def. 3.2].
Robertson claimed that the realization space is always a manifold of this dimension
[Rob84], but this is far from true; see [Zie11]. If the
equations are independent at a realization, then near it the realization space is a smooth
manifold of dimension $NG$ (@p1-prop-smooth-pre). If they are dependent, a linear dependency
between their differentials is an _incidence stress_ (@p1-sec-jac), and the realization space
can have a larger dimension or be singular there. Both happen already for $4$-polytopes:
the bipyramid over a triangular prism has $NG = 26$ and a realization space of dimension
$27$ [RSZ20, Prop. 5.4], and the realization space of the $24$-cell is not smooth at the
regular $24$-cell [RSZ20, Thm 5.10]. In general realization spaces can be as complicated as arbitrary semialgebraic sets:
for polytopes with $d + 4$ vertices by Mnëv [Mnë88], and for $4$-polytopes, up to stable
equivalence, by Richter-Gebert [RG96].

For $d = 3$ none of this happens. Legendre and Steinitz determined the number of parameters of a
$3$-polytope: the number of edges plus $6$ [SR34, §69], see [RSZ20, §1]. In fact the equations
are independent at every realization of every $3$-polytope, and the realization space is a
smooth manifold of dimension $NG = f_1 + 6$ (see [RSZ20, Cor. 4.10] and @p1-lem-elem-ls). This
part is about a class of polytopes in higher dimensions that behaves in the same way.

*Elementary polytopes.* The toric $g$-vector of a $d$-polytope has a second entry $g_2$,
which is a linear function of the flag numbers; for $d = 4$,
$ g_2 = f_(0 3) - 3 (f_0 + f_3) + 10, $
where $f_(0 3) = mu$ is the number of vertex–facet incidences.
Kalai showed that $g_2 >= 0$ for every polytope, by identifying $g_2$ with the dimension of
the space of self-stresses of a bar framework on the vertices of the polytope [Kal87]; see
@p1-sec-g2. He calls a polytope _elementary_ if $g_2 = 0$ [Kal87, p. 145], and remarks that
elementary polytopes are expected to share many properties of $3$-polytopes [Kal94, §4.3].
All $3$-polytopes are elementary, and so are all pyramids over $3$-polytopes, the stacked
polytopes and the hypersimplices $Delta(r, 2)$ (@p1-sec-g2). For $d >= 4$ the simplicial
elementary polytopes are exactly the stacked polytopes [Kal87, Thm 1.1], but in general the class is
not understood; to characterize it is stated as an open problem in [ABN18, Problem 1.1]. Parts II and IV give a recursive description (@p1-rem-structure). The main result of this part
says that the incidence equations of an elementary polytope behave as those of a
$3$-polytope.

#theorem[
  Let $cal(P)$ be the combinatorial type of an elementary $d$-polytope, $d >= 3$. Then the
  incidence equations are independent at every realization of $cal(P)$, and the realization
  space of $cal(P)$ is a smooth manifold of dimension $NG(cal(P))$. For $d = 4$ this
  dimension is $f_0 + f_3 + 10$.
] <p1-thm-elem>

For $d = 4$ we have $NG = 4 (f_0 + f_3) - f_(0 3)$, so $NG + g_2 = f_0 + f_3 + 10$ for every
$4$-polytope; this gives the last statement. The converse of the theorem does not hold: the product of two triangles is a simple $4$-polytope, so its
incidence equations are independent at every realization, but $g_2 = 1$ (@p1-sec-bounds).

*The method.* The proof uses rigidity theory. Kalai's framework of a polytope has the
vertices as joints, and its bars are the edges and the diagonals of a triangulation of every
$2$-face; by theorems of Whiteley and Kalai its space of self-stresses has dimension $g_2$
(@p1-thm-rigid). We construct a bilinear map that turns an incidence stress $omega$
and a skew-symmetric matrix $A$ into a self-stress $s(omega, A)$ of this framework
(@p1-sec-elem-stressmap). The idea is mechanical: the column of $omega$ at a facet defines a
load on the joints of the facet, the bars of the facet balance it, and the loads of the
facets through a joint cancel; what remains is a self-stress. We prove that $s(omega, dot)$
is not zero if $omega$ is not zero (@p1-thm-inj). The local step is at a vertex $p$: the
self-stresses $s(omega, A)$, for the skew-symmetric matrices $A$ built from the homogeneous
coordinate vector of $p$, induce an incidence stress on the tangent cone at $p$, which vanishes by induction on the dimension; a trace identity in
the facets through $p$ then forces $omega = 0$ near $p$. An elementary polytope has no
self-stress, so it has no incidence stress. For $d >= 5$ the induction uses the monotonicity
of the toric $g$-vector under passing to faces and quotients, due to Braden [Bra06], extending Braden and MacPherson [BM99]
(@p1-thm-mono).

*Consequences.* For a realization $P$ let $c(P)$ be the number of linearly independent
incidence stresses, so that $P$ has independent incidence equations iff $c(P) = 0$. The
argument also bounds $c(P)$ for polytopes that are not elementary; for $4$-polytopes it
applies to all of them.

#theorem[
  Let $P$ be a $d$-polytope, $d >= 4$, whose facets and vertex figures are elementary and
  whose $2$-faces with at least four vertices lie in exactly $d - 2$ facets. Then
  $c(P) <= (binom(d+1, 2) - 1) g_2(cal(P))$. Every $4$-polytope satisfies these conditions, so
  $c <= 9 g_2$ at every realization of every $4$-polytope.
] <p1-thm-intro-bound>

In @p1-sec-bounds we give an example, computed exactly, with $c > g_2$ for $d = 5$, and we
conjecture that $c <= g_2$ for $d = 4$ (@p1-conj-Y). The stresses of $4$-polytopes that we can
construct come from $2$-faces in a common hyperplane, and we show that they force $g_2 >= 2$
(@p1-prop-two). In @p1-sec-elem-rs we divide by projective
transformations. A polytope is a _join_ if its vertices can be divided into two non-empty sets
whose affine hulls are skew, that is, disjoint and without a common direction, and together
span $bb(R)^d$; every pyramid is a join, and for $d <= 4$ there are no other joins (@p1-sec-faces).

#corollary[
  Let $cal(P)$ be the type of an elementary $d$-polytope that is not a join. Then the
  realization space of $cal(P)$ modulo projective transformations is a smooth manifold of
  dimension $NG(cal(P)) - d(d+2)$. For an elementary $4$-polytope that is not a pyramid this
  dimension is $f_0 + f_3 - 14$.
] <p1-cor-intro-proj>

This follows from @p1-thm-elem and a general fact (@p1-thm-proj): for a type that is not a join
and has no incidence stress at any realization, the projective group acts freely and properly
on a manifold of realizations. A polytope is _projectively unique_ if its realization space modulo projective
transformations is a point.
Perles and Shephard [PS74] asked whether the number of projectively unique $d$-polytopes is finite for
each $d$. It is infinite for $d >= 69$ by a theorem of Adiprasito and Ziegler [AZ15], where the history is
described, and for every $d >= 4$ by a recent preprint of Aran S. Ziegler [ZieA26]. Among the elementary
$4$-polytopes, however, there are only finitely many, and we determine them.

#theorem[
  An elementary $4$-polytope is projectively unique iff it is one of the seven polytopes of
  @p1-tab-elem-seven. For every other elementary $4$-polytope that is not a pyramid, the projective
  realization space is a smooth manifold of dimension $f_0 + f_3 - 14 >= 1$.
] <p1-thm-seven>

#figure(
  table(
    columns: 4, align: (left, center, center, left),
    table.header([polytope], [$f$-vector], [$f_0 + f_3$], [facets]),
    [simplex $Delta_4$], [$(5, 10, 10, 5)$], [$10$], [$5$ tetrahedra],
    [pyramid over the square pyramid], [$(6, 13, 13, 6)$], [$12$], [$4$ tetrahedra, $2$ square pyramids],
    [pyramid over the triangular bipyramid], [$(6, 14, 15, 7)$], [$13$], [$6$ tetrahedra, $1$ bipyramid],
    [pyramid over the triangular prism], [$(7, 15, 14, 6)$], [$13$], [$2$ tetrahedra, $3$ square pyramids, $1$ prism],
    [bipyramid over $Delta_3$], [$(6, 14, 16, 8)$], [$14$], [$8$ tetrahedra],
    [$P_7$ (@p1-fig-elem-p7, @p1-fig-elem-gale)], [$(7, 17, 17, 7)$], [$14$], [$3$ tetrahedra, $2$ square pyramids, $2$ bipyramids],
    [prism $Delta_3 times Delta_1$], [$(8, 16, 14, 6)$], [$14$], [$2$ tetrahedra, $4$ prisms],
  ),
  caption: [The projectively unique elementary $4$-polytopes. The first four are pyramids. The
    last three are not; the bipyramid over $Delta_3$ and the prism over $Delta_3$ are polar to
    each other, and $P_7$ is combinatorially equivalent to its polar.],
) <p1-tab-elem-seven>

In @p1-sec-elem-structure we describe two operations on $4$-polytopes that are compatible with $g_2$ and with the incidence stresses, connected sums and removal moves.
They are used in all later parts; in Part II we show that removal moves reduce every elementary $4$-polytope to the simplex (@p2-thm-reduction).

*Related work.* With $k = l = d + 1$ the conditions on an incidence stress define a
$(k, l)$-stress of the vertex–facet incidence graph in the bipartite rigidity theory of
Kalai, Nevo and Novik [KNN16, §1.2]. Their results concern generic embeddings; ours concern
the embeddings that come from polytopes, which are far from generic. Kalai conjectures that
every elementary polytope can be realized with rational coordinates [Kal94, Conj. 11].
@p1-thm-elem shows that the realization space is smooth and cut out by independent equations
with rational coefficients; this does not by itself give a rational point. The conjecture is
proved in Part IV (@p4-thm-rational); for $d = 4$ the rational realizations are even dense (@p2-thm-rational).

*What is open.* We do not know whether $c <= g_2$ holds for all realizations of all $4$-polytopes
(@p1-conj-Y), nor whether a stress at one realization of a $4$-polytope forces $g_2 >= 2$
(@p1-q-two). Part VII answers the second question for polytopes with few vertices.

*Computations.* The proofs of the theorems are complete without a computer, with one
exception, stated where it occurs: in the proof of @p1-thm-seven we list by computer the finitely
many Gale diagrams of the $4$-polytopes with seven vertices; this needs no data, and it agrees
with the enumeration [Fir20]. The evidence for @p1-conj-Y and the examples marked
as computed also rest on computations. All of them are exact, over $bb(Q)$. The programs are in the folder
`code/part-1/`; its file `README.md` says which program belongs to which statement. The realizations of [Fir20] have to be
downloaded; a script does this. The polytopes that we found by random search are included
as data, with rational coordinates; the searches themselves are not reproduced by the
programs.

*Organization.* @p1-sec-prelim collects the facts on polytopes, realization spaces, incidence stresses
and flag peeling that are used in the whole text. @p1-sec-g2 introduces $g_2$ and Kalai's
framework, @p1-sec-elem-stressmap the stress map, and @p1-sec-elem-main contains the proof of
@p1-thm-elem. @p1-sec-bounds compares the number of incidence stresses with $g_2$, @p1-sec-elem-rs
treats the realization spaces modulo projective transformations, with Gale diagrams for @p1-thm-seven, and @p1-sec-elem-structure
connected sums and removal moves. @p1-fig-elem-chart shows how the main statements
depend on each other.

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let nd(pos, name, body, fill: white) = content(pos, box(width: 3.9cm, inset: 4pt, align(center, text(size: 8pt, par(justify: false, body)))), frame: "rect", stroke: 0.6pt, fill: fill, name: name, padding: 0)
    let lit = luma(235)
    let arr(a, b) = line(a, b, mark: (end: ">", fill: black, scale: 0.6), stroke: 0.6pt)
    nd((0, 0), "W", [Whiteley: Kalai's framework is rigid (@p1-thm-rigid)], fill: lit)
    nd((5, 0), "B", [Braden: monotonicity of $g$ (@p1-thm-mono)], fill: lit)
    nd((10, 0), "FP", [flag peeling [RSZ20] (@p1-prop-peel)], fill: lit)
    nd((0, -1.9), "R", [resolution of a load in a facet (@p1-lem-elem-facet)])
    nd((5, -1.9), "K", [facets, vertex figures and $2$-faces of elementary polytopes (@p1-lem-elem-kalai)])
    nd((10, -1.9), "LS", [Legendre–Steinitz, $d = 3$ (@p1-lem-elem-ls)])
    nd((0, -3.8), "S", [stress map, vertex test, local step, trace identity (@p1-prop-elem-stress, @p1-lem-elem-vertex, @p1-lem-elem-local, @p1-lem-elem-trace)])
    nd((0, -5.9), "I", [injectivity of the stress map (@p1-thm-inj)])
    nd((5, -5.9), "C", [$Omega(K) = 0$ for cones over elementary polytopes (@p1-prop-elem-cone)])
    nd((10, -5.9), "Q", [quotient by the projective group (@p1-thm-proj)])
    nd((0, -7.7), "T2", [@p1-thm-intro-bound: $c <= 9 g_2$ if #box[$d = 4$]])
    nd((5, -7.7), "T1", [@p1-thm-elem: elementary polytopes are unobstructed])
    nd((10, -7.7), "C3", [@p1-cor-intro-proj: $Rpr$ is a manifold])
    nd((10, -9.3), "T4", [@p1-thm-seven: the seven projectively unique ones])
    arr("W.south", "R.north"); arr("B.south", "K.north"); arr("W.south-east", "K.north-west"); arr("FP.south", "LS.north")
    arr("R.south", "S.north"); arr("S.south", "I.north"); arr("I.east", "C.west")
    arr("K.south", "C.north"); arr("LS.south-west", "C.north-east")
    arr("I.south", "T2.north"); arr("C.south-west", "T2.north-east"); arr("C.south", "T1.north")
    arr("T1.east", "C3.west"); arr("Q.south", "C3.north"); arr("C3.south", "T4.north")
  }),
  caption: [The structure of the proofs. Grey: results from the literature. An arrow means
    "is used in the proof of". Not shown: @p1-thm-rigid is also used in the proofs of
    @p1-prop-elem-cone, where it gives $S(P) = 0$, and of @p1-thm-inj (2); @p1-lem-elem-kalai is also
    used for @p1-thm-intro-bound; @p1-lem-elem-cone on cones is used throughout; and the proof of
    @p1-thm-seven also uses Gale diagrams and @p1-lem-three-pu, which rests on @p1-lem-elem-ls and
    @p1-thm-proj.],
) <p1-fig-elem-chart>
