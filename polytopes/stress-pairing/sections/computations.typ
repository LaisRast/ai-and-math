#import "../preamble.typ": *

= Computations <sec-computations>

No proof in this text depends on a computation. The definition, the statements, and the main steps
of the proofs of @thm-perfect and of @prop-ops were tested by exact computations, which we list
briefly. All computations use rational arithmetic; in the tests of the steps of the proof,
nullities are computed modulo the prime $2^31 - 1$ and compared with proved lower bounds over
$bb(Q)$, which proves equality over $bb(Q)$. The programs are in the folder `code/`; their names
are given below. The combinatorial types with at most $9$ vertices are taken from Firsching's classification
[Fir20], whose lists are not included in the folder; `fetch_data.sh` downloads them.
After the last revision of the programs all of them were run again, two in shortened form:
`census.py` on $105$ of the $1054$ types with $8$ vertices, and `random_polytopes.py` on $100$ of its
$537$ point sets. The numbers given below for these two come from complete runs before that revision.

*Implementations.* There are three implementations of the pairing that share no code.
`lk_fan.py` works in the triangulated complex $X_T$ with fan triangulations. `lk_random.py` uses random triangulations of the
$2$-faces of $P$ and of $P^*$, random crossing triangles, and a random bounding chain $Y$, and it checks $partial partial = 0$, the vanishing of the homology in the degrees $1$ and $2$,
$partial Y = z_L$ and $delta c_M = 0$.
`lk_direct.py` implements @def-lk as written, on the untriangulated complex $X_0$ with
$Sfull (P)$ and $Sfull (P^*)$: the face lattice is computed from the slack matrix, the
orientations of all edges and $2$-faces are free choices, the incidence numbers are computed by
the rule of @sec-complexes, and $Y$ is found by solving $partial Y = z_L$ over $bb(Q)$; for
$P^*$ the same program is applied to $(H, vb(V))$ with $o^*$. The three programs use the same
rule for $[F : G]$, so their agreement in sign is the agreement of three readings of one
convention. A fourth program, `cone_formula.py`, evaluates the right side of the cone formula
@eq-cone in a Schlegel diagram; it takes the combinatorial data (the facets, the
slack matrix, the list of bars and the combinatorial paths) and the routines of linear algebra
from `lk_random.py`, and the geometric part is its own. It takes the apex $vb(q)$ in the interior of the diagram,
leaves out the parts of the paths in the facet $F_oo$, and multiplies the result by the sign of
a determinant, which is the sign that compares the orientation of its coordinates with the
orientation $o_(bb(E))$ of @sec-cone.

*Agreement.* The matrices of $lk$ computed by `lk_fan.py` and `lk_random.py` agree entry by entry,
signs included (`compare_fan.py`), on the product of two triangles, the bipyramid over the triangular prism, the
cross-polytope, a perturbed cross-polytope, the $4$-cube and the $16$ combinatorial types with
at most $7$ vertices and $g_2 >= 1$. `lk_direct.py` agrees entry by entry with each of the two
on $42$ polytopes (four named examples, the $15$ types with $7$ vertices, and $23$ of the types
with $8$ vertices, with $g_2$ from $1$ to $4$), for default and for random choices (`compare_direct.py`). The cone
formula @eq-cone, which is proved in @prop-cone, agrees with the cellular definition, with the
sign $+$, for $23$ polytopes with $3$ charts and apexes each (`cone_examples.py`).
The comparison was repeated for four of them (the product of two
triangles, two realizations of the bipyramid over the triangular prism, the perturbed
cross-polytope) with every facet in turn as $F_oo$: $42$ charts, all with the sign $+$
(`cone_all_facets.py`). The same program compares the sign factor of `cone_formula.py` with
$o_(bb(E))$ in $36$ charts (every facet of the product of two triangles and of three
realizations of the bipyramid over the triangular prism); the two agree in all of them. This
comparison is an identity of linear algebra, which cannot fail for a correct routine: it
supports the reading of the sign factor given above, not the formula. The program
`cone_sign.py` computes
the right side of @eq-cone with the orientation $o_(bb(E))$ taken literally, without the sign
factor of `cone_formula.py`, and compares it with the cellular definition in
`lk_random.py`, for the product of two triangles, the bipyramid over the triangular prism
and the perturbed cross-polytope with every facet in turn as $F_oo$: $32$ charts, all with
the sign $+$ and with $lk != 0$; it also confirms the rule @eq-cone-side for all pairs
$(F, tau)$ in these charts.

*@thm-well, @prop-inv, @thm-sym.* On seven named examples and on the $16 + 1054$ types with at
most $8$ vertices and $g_2 >= 1$ the following was checked: another chain $Y$; other crossing
triangles and other arcs; another triangulation of the $2$-faces of $P$, and of $P^*$, with the
stresses moved by the maps $chi_(T, T')$ of @sec-stress; planar stresses of the $2$-faces of
$P^*$ give $0$; for a random $g in "GL"_5 (bb(Q))$ with random positive rescalings the value is
unchanged if $det g > 0$ and multiplied by $-1$ if $det g < 0$; exchanging the roles of $P$ and
$P^*$ gives the transposed matrix with the sign $+$, in all $1077$ cases (`invariance.py`, `census.py`). With
`lk_direct.py` the independence of the orientations of the edges and $2$-faces, of the
vertices $p, q$ in the orientation rule, of the orders of the pairs and of the arcs, and the
vanishing on planar stresses of $P$ were checked directly on four examples (`direct_examples.py`).

*@thm-perfect.* No degenerate example was found in about $2000$ realizations (`census.py`,
`symmetric_examples.py`, `random_polytopes.py`, `operations.py`): all $1054$ types with $8$ vertices and
$g_2 >= 1$ and the $16$ with at most $7$ vertices; $126$ realizations of types with $8$ or $9$ vertices ($3$ and
$123$) whose _incidence equations_ are dependent, with $g_2$ from $2$ to $7$; $16$ symmetric and named examples up to
the $24$-cell ($g_2 = 10$); $499$ random polytopes with $7$ to $11$ vertices and $g_2$ up to $21$,
of which $498$ are simplicial; and $300$ connected sums. The incidence equations are the
$f_(0 3)$ equations $H_j (vb(V)_i) = 0$, $i in F_j$, in the unknown vectors $vb(V)_i$ and forms $H_j$; they are called dependent
at a realization if their differentials there are linearly dependent. These $126$ realizations are listed in
`data/dependent-incidence-equations.tsv`. The random polytopes are those with $g_2 >= 1$ among the first $537$ point sets drawn by
`random_polytopes.py` with the seed $3$; of the other $38$ point sets, $35$ were rejected by the
program as not generic and $3$ gave $g_2 = 0$.
Of the $1070$ types with at most $8$ vertices and $g_2 >= 1$, $39$ are simplicial and none is
simple (`count_simplicial.py`).

*The steps of the proof.* The program `proof_steps.py` tests, for a polytope together with
its polar and for random triangulations: @prop-aligned; the equality
$dim { Y : "(i), (ii)" } = 6 f_3$ of @prop-equiv together with the vanishing of the left
kernel; that the rank of $lk$ is $g_2 (P) = g_2 (P^*)$ and that $lk_(P^*)$ is the transpose with
the sign $+$; Steps 1 and 2 of the proof of @prop-abs at every vertex, and Steps 3 and 4 at
every facet, each with its own hypotheses only; for every facet, that its edge graph and its
triangulated framework with $3 f_0 - 6$ bars have no self-stress; and the positivity of the
determinant in the proof of @thm-sym for $120$ random choices for each of the two cones, that
of $P$ and that of $P^*$. There was no failure
in $257$ polytopes and their $257$ polars: $41$ named examples (the pyramid, the bipyramid and
the prism over ten $3$-polytopes, four products of polygons, the $24$-cell, the hypersimplex
$Delta(5, 2)$, two cyclic polytopes, three free sums), the $126$ realizations with dependent
incidence equations, and $90$ random polytopes in special position, with vertices among those
of the $4$-cube, of the $24$-cell, and of the $32$ points of ${-1, 0, 1}^4$ with three non-zero
coordinates. As a control, with condition (ii) required for adjacent facets only the tests fail
as they should: for the bipyramid over the cuboctahedron the space of the chains has dimension
$216$ instead of $168$; for the prism over the octahedron $66$ instead of $60$; for the pyramid
over the rhombic dodecahedron $84$ instead of $78$. These three larger dimensions are computed
modulo the prime, so they are upper bounds for the dimensions over $bb(Q)$. The $24$-cell passes this weaker test,
because each of its edges lies in three facets and there are no non-adjacent pairs.

*@prop-ops and @prop-polygon.* The identity of @prop-ops (2) was checked on all $693$ removals
of a simple vertex from the $1070$ types with at most $8$ vertices and $g_2 >= 1$ ($687$ for
$8$ vertices, $6$ for at most $7$), with $0$ to $4$ tetrahedra at the vertex (`operations.py`), and the
statements of @lem-rep, @lem-transfer and @prop-removal separately on $33$ removals
(`removal_lemmas.py`). The formula of @prop-ops (1) was checked on $300$ random connected
sums with $8$ to $12$ vertices and $g_2$ from $2$ to $5$, with gluing maps of both signs of the
determinant (`operations.py`). These sums are built by gluing two polytopes along tetrahedral
facets and are accepted only if $f_0$, $f_3$ and $g_2$ behave as for a connected sum; the code
contains no test of the hypothesis of @prop-ops (1) on the facets as such. @prop-polygon was
checked for $t = 4, ..., 9$ (`polygon.py`), and the identity @eq-braden-polygon for
$t = 4, ..., 9$ (`polygon_conewise_linear.py`).

*@ex-product.* The program `check_example.py` verifies the chain $Y$ and the
value $lk_o (L^0, M^0) = 2$ of @ex-product, and obtains the same value for $lk_P (L^0, M^0)$ and
$lk_(P^*) (M^0, L^0)$ from `lk_direct.py`. The other rule for the paths, mentioned at the end of
the example, is checked by `check_example_mirror.py`.
