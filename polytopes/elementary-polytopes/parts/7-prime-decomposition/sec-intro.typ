#import "notation.typ": *

= Overview <p7-sec-intro>

Parts I–VI are about elementary polytopes, the polytopes with $g_2 = 0$. In this part $g_2$ is arbitrary: we apply the operations that reduce
the elementary $4$-polytopes to all $4$-polytopes and ask what is left when nothing can be reduced any more.
The part uses Part I and @p2-sec-prelim and @p2-thm-reduction of Part II, and it is independent of Parts III–VI.

*What we use from Parts I and II.* If
$vb(v)$ is a simple vertex of a $4$-polytope $P$ other than the simplex, then the convex hull $Q$ of the other vertices has a new facet,
the tetrahedron $T$ on the four neighbours of $vb(v)$, and the facets through $vb(v)$ lose $vb(v)$; those
that are tetrahedra disappear. We write $q$ for their number. The polar operation removes a
tetrahedral facet. These are the _removal moves_ (@p1-sec-elem-structure). They change $f_0 + f_3$ by $-q$. Secondly, a
polytope can be a _connected sum_ of two polytopes along a tetrahedron. Both operations are
compatible with the incidence equations of the realization space: the removal moves preserve
$g_2 = f_(0 3) - 3 (f_0 + f_3) + 10$ and the number $c$ of independent incidence stresses, and for connected sums both are additive
(@p1-prop-elem-sum, @p1-thm-elem-move). The $4$-polytopes with $g_2 = 0$ are
exactly those that these operations reduce to simplices, and removal moves alone suffice (@p2-thm-reduction).
All of them have $c = 0$ at every realization (@p1-thm-elem), and seven of them are projectively unique (@p1-thm-seven).
For $g_2 >= 1$ there are irreducible polytopes other than the simplex. We study them, and with their help the numbers $c$ and the projectively unique $4$-polytopes.

*Projective uniqueness.* As in @p1-sec-rs, $Rpr(cal(P))$ is the space of the realizations of the combinatorial type $cal(P)$ with labelled vertices modulo projective transformations, and $cal(P)$ is projectively unique if $Rpr(cal(P))$ is a point. If the
labelling is ignored, as in [AZ15], projective uniqueness means that $Rpr(cal(P))$ is one orbit of the
finite group of combinatorial automorphisms; then $Rpr(cal(P))$ is a finite set. A list of eleven projectively unique $4$-polytopes is known. According to [AZ15, §1 and Table A.1] it was
compiled by Shephard and constructed by McMullen [McM76]. We call it _Shephard's list_. The list is not complete: a preprint of Aran S. Ziegler [ZieA26] contains further projectively unique $4$-polytopes, infinitely many. The results below say where polytopes outside the list have to be looked for.

*Flips.* A removal move with $q = 0$ does not make the
polytope smaller: one vertex is traded for one facet. We call it a _flip_, and the set of all
types that are reachable from $cal(P)$ by flips the _flip class_ of $cal(P)$ (@p2-sec-moves). Flip classes are
finite, since $f_0 + f_3$ is constant on them.

#theorem[
  Let $cal(P)'$ be obtained from the type $cal(P)$ of a $4$-polytope by a flip. Then
  $Rpr(cal(P))$ and $Rpr(cal(P)')$ are homeomorphic, by a map under which corresponding
  realizations have the same number $c$ of incidence stresses. In particular $cal(P)$ is
  projectively unique if and only if $cal(P)'$ is.
] <p7-thm-intro-flip>

So projective uniqueness is a property of flip classes. We call a type _prime_ if it is not a
simplex, has no removal move with $q >= 1$, and neither it nor its polar is a connected sum along a tetrahedron,
and a flip class a _prime class_ if all its members are prime (@p7-def-prime).

#theorem[
  Let $P$ be a projectively unique $4$-polytope with $g_2(cal(P)) >= 1$.
  + The flip class of $cal(P)$ is a prime class, and all its members are projectively unique.
  + If $P$ is unobstructed, that is, $c(P) = 0$, then $f_0 + f_3 = 14 + g_2$, and all members
    of the flip class of $cal(P)$ are unobstructed.
] <p7-thm-intro-unique>

The proof of part (1) uses only that $Rpr(cal(P))$ is finite, and the proof of part (2) in
addition that $c = 0$ at every realization, which follows from $c(P) = 0$ for both notions of
projective uniqueness, since $c$ does not depend on the labelling. So @p7-thm-intro-unique holds
for both notions, with "$Rpr$ is finite" in place of "projectively unique" for the members of the flip class.

Shephard's list fits this picture. Seven of its members have $g_2 = 0$; these are the
projectively unique elementary $4$-polytopes (@p1-thm-seven). The other four have $g_2 = 1$ and
$f_0 + f_3 = 15$, and they form one flip class $DD$: a path from the free sum
$Delta_2 plus.o Delta_2$ of two triangles, the cyclic polytope with six vertices, to the product
$Delta_2 times Delta_2$ (@p7-fig-path). This is a prime class.

#theorem[
  + Every $4$-polytope with $g_2 = 1$ and at most nine vertices or at most nine facets can be
    reduced by removal moves and by splitting connected sums, of the polytope or of its polar, to $4$-simplices and one member of
    $DD$ (computed; there are $20299$ types with at most nine vertices).
  + The same holds for every simplicial and every simple $4$-polytope with $g_2 = 1$.
] <p7-thm-intro-one>

The proof of part (2) uses a computation for finitely many moves (@p7-prop-polygon).
Since $c = 0$ for the product of two triangles, which is simple, part (1) implies $c = 0$ at every realization of
a $4$-polytope with $g_2 = 1$ and at most nine vertices or facets. This answers
@p1-q-two in this range. We conjecture that the statement of @p7-thm-intro-one holds for
all $4$-polytopes with $g_2 = 1$ (@p7-conj-one). Then $DD$ would be the only prime class with
$g_2 = 1$, the incidence equations of every $4$-polytope with $g_2 = 1$ would be independent,
and the projectively unique $4$-polytopes with $g_2 = 1$ would be exactly the four members of
$DD$.

For $g_2 = 2$ there are many prime classes. In @p7-sec-two we determine the outcome of the reduction for all
$44211$ types with $g_2 = 2$ and at most nine vertices: $127$ of them reduce to two members of
$DD$, the others to one member of one of $44$ prime classes, which have between $2$ and $34594$
members (@p7-thm-two). Exactly one of these classes, which we call $EE$, consists of polytopes with $c >= 1$. Its two members are
one of the polytopes of [RSZ20, Prop. 5.4], with $f = (8, 21, 22, 9)$, and its polar. They have $c = 1$ at every realization, the members of the other classes have $c = 0$ at every realization (@p7-thm-everywhere), and the types with at most nine vertices that reduce to this class are exactly
the $17$ types with $g_2 = 2$ whose realization in [Fir20] has dependent incidence equations. The
$126$ types with at most nine vertices whose realization in [Fir20] has $c >= 1$ reduce to $62$ prime
classes (@p7-thm-obstructed). In all cases that we could test the multiset of prime classes does
not depend on the order of the reduction (@p7-q-unique). In @p7-sec-cuts we cut a $4$-polytope by the
hyperplane of four of its vertices that meets it in the tetrahedron on them: both $g_2$ and $c$ are additive for such a cut (@p2-prop-cut, @p2-prop-cut-c), and every member of $19$ of the $49$ prime
classes with $g_2 = 2$ of @p7-tab-classes is cut in this way into two $4$-polytopes with $g_2 = 1$
(@p7-prop-cut-classes), which gives a partial answer to @p7-q-unique for the types that reduce to one of the other $30$ classes
(@p7-cor-cut-unique).

*Related work.* The inverse of the removal of a simple vertex is the _pseudo-stacking_ of
Paffenholz and Werner [PW06, Def. 2.2], who use it to construct elementary $2$-simple
$2$-simplicial $4$-polytopes. For simplicial polytopes the removal of a simple vertex with
$q = 4$ is the inverse of stacking, connected sums along a simplex are the usual ones, and the
polytopes with $g_2 = 1$ were classified by Nevo and Novinsky [NN11]; we use their theorem for
@p7-thm-intro-one (2). Simplicial spheres with $g_2 = 2$ were described by Zheng [Zhe18].
For connected sums and for points beyond a facet, statements of the kind of @p7-thm-intro-flip on the level of
realization spaces go back to Richter-Gebert [RG96, §3.2]. The eleven polytopes of Shephard's list are also exactly the combinatorial types of
$4$-polytopes all of whose realizations have minimal positive semidefinite rank [GPRT17].

We could not consult [McM76], [PS74] and [Grü03, §4.8]. What we say about the origin of Shephard's list is
therefore second-hand, from [AZ15]. We did not find @p7-thm-intro-flip in the literature that we could consult, but we do not claim that it is new:
constructions of projectively unique polytopes that replace a facet by a vertex may well be contained in these articles.

*What is open.* We do not know whether $DD$ is the only prime class with $g_2 = 1$ (@p7-conj-one), whether $EE$ is the only prime class with $g_2 = 2$ that has an obstructed member (@p7-q-E), and
whether the prime classes to which a polytope reduces depend on the reduction (@p7-q-unique). All results about polytopes with at most nine vertices rest on computations.

*Computations.* The programs use the face lattices of
the $4$-polytopes with at most nine vertices of Firsching [Fir20]. We write $n$-$ell$ for the
polytope in line $ell$ of his list of the polytopes with $n$ vertices. The reductions are exact and combinatorial, and
ranks are computed over $bb(Q)$. The programs are in the folder `code/part-7/`; its file `README.md` says which program
belongs to which statement, and which computations were made once and are not included.
