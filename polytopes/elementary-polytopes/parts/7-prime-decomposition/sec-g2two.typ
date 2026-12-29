#import "notation.typ": *
#import "fig-flipgraph.typ": fig-flipgraph

= Polytopes with $g_2 = 2$ and obstructed polytopes <p7-sec-two>

There are $44211$ types of $4$-polytopes with $g_2 = 2$ and at most nine vertices
($3$, $381$ and $43827$ with $7$, $8$ and $9$ vertices) [Fir20].

#theorem[
  Of the $44211$ types of $4$-polytopes with $g_2 = 2$ and at most nine vertices,
  + $127$ reduce to two members of $DD$ ($2$ types with eight and $125$ with nine vertices; all have $f_0 + f_3 >= 24$);
  + $44084$ reduce to one member of a prime class with $g_2 = 2$. Exactly $44$ prime classes
    occur, $frak(C)_1, ..., frak(C)_(39)$, $frak(C)_(41), ..., frak(C)_(44)$ and $frak(C)_(48)$ in @p7-tab-classes.
  The classes $frak(C)_(40)$, $frak(C)_(45)$, $frak(C)_(46)$, $frak(C)_(47)$, $frak(C)_(49)$ of the table are the
  polars of classes of (2); so they are prime classes, and no type with at most nine vertices
  reduces to them.
] <p7-thm-two>

This is again a computation, with a second implementation that represents a type by the list of
its facets as bit vectors and has its own canonical form (`code/part-7/fast_primes.py`, `code/part-7/census_classes.py`). Every flip class
that is met is enumerated completely, so the sizes in @p7-tab-classes are the exact sizes of the
classes, and each of them was tested for moves with $q >= 1$ and for connected sums at every member. The outcomes of $500$
random types were compared with those of the first implementation (`code/part-7/validate_e2e.py`; it decides $499$ of them within its limit for the size of a flip class), and the outcomes of all $127$
types of (1), of the $17$ types that reduce to $frak(C)_1$ and of $300$ random further types with those of the independent code
mentioned after @p7-thm-one-census; all agree.

#figure(placement: auto,
  text(size: 8pt, grid(columns: 2, column-gutter: 0.8cm, align: top,
    table(
      columns: 6, align: center, inset: 3.5pt,
      table.header[class][$f_0 + f_3$][members][$f_0$][polar][types],
      [$frak(C)_(1)$], [17], [2], [8–9], [self], [17],
      [$frak(C)_(2)$], [18], [28], [7–11], [self], [4513],
      [$frak(C)_(3)$], [19], [182], [7–12], [self], [17938],
      [$frak(C)_(4)$], [19], [40], [8–11], [self], [716],
      [$frak(C)_(5)$], [20], [216], [7–13], [self], [6882],
      [$frak(C)_(6)$], [20], [184], [8–12], [self], [3124],
      [$frak(C)_(7)$], [20], [292], [8–12], [self], [3058],
      [$frak(C)_(8)$], [20], [19], [8–12], [self], [37],
      [$frak(C)_(9)$], [21], [640], [8–13], [self], [3099],
      [$frak(C)_(10)$], [21], [612], [8–13], [self], [1878],
      [$frak(C)_(11)$], [21], [124], [8–13], [self], [181],
      [$frak(C)_(12)$], [21], [76], [8–13], [self], [105],
      [$frak(C)_(13)$], [21], [50], [8–13], [self], [51],
      [$frak(C)_(14)$], [22], [1098], [8–14], [self], [820],
      [$frak(C)_(15)$], [22], [801], [8–14], [self], [413],
      [$frak(C)_(16)$], [22], [492], [8–14], [self], [161],
      [$frak(C)_(17)$], [22], [192], [8–14], [self], [121],
      [$frak(C)_(18)$], [22], [156], [8–14], [self], [93],
      [$frak(C)_(19)$], [22], [43], [9–13], [$frak(C)_(20)$], [11],
      [$frak(C)_(20)$], [22], [43], [9–13], [$frak(C)_(19)$], [4],
      [$frak(C)_(21)$], [23], [1244], [8–14], [$frak(C)_(26)$], [307],
      [$frak(C)_(22)$], [23], [1916], [8–15], [self], [138],
      [$frak(C)_(23)$], [23], [854], [8–15], [self], [105],
      [$frak(C)_(24)$], [23], [80], [8–15], [self], [33],
      [$frak(C)_(25)$], [23], [537], [9–14], [$frak(C)_(27)$], [28],
    ),
    table(
      columns: 6, align: center, inset: 3.5pt,
      table.header[class][$f_0 + f_3$][members][$f_0$][polar][types],
      [$frak(C)_(26)$], [23], [1244], [9–15], [$frak(C)_(21)$], [17],
      [$frak(C)_(27)$], [23], [537], [9–14], [$frak(C)_(25)$], [12],
      [$frak(C)_(28)$], [24], [1630], [8–16], [self], [75],
      [$frak(C)_(29)$], [24], [8605], [9–15], [self], [56],
      [$frak(C)_(30)$], [24], [2460], [9–15], [self], [13],
      [$frak(C)_(31)$], [24], [1324], [9–15], [$frak(C)_(34)$], [11],
      [$frak(C)_(32)$], [24], [26], [8–16], [self], [6],
      [$frak(C)_(33)$], [24], [192], [9–15], [self], [4],
      [$frak(C)_(34)$], [24], [1324], [9–15], [$frak(C)_(31)$], [3],
      [$frak(C)_(35)$], [24], [838], [9–15], [self], [2],
      [$frak(C)_(36)$], [25], [9932], [9–15], [$frak(C)_(40)$], [21],
      [$frak(C)_(37)$], [25], [9702], [9–16], [self], [6],
      [$frak(C)_(38)$], [25], [4902], [9–16], [self], [4],
      [$frak(C)_(39)$], [25], [8072], [9–16], [self], [3],
      [$frak(C)_(40)$], [25], [9932], [10–16], [$frak(C)_(36)$], [0],
      [$frak(C)_(41)$], [26], [34594], [9–16], [$frak(C)_(45)$], [6],
      [$frak(C)_(42)$], [26], [16960], [9–16], [$frak(C)_(47)$], [5],
      [$frak(C)_(43)$], [26], [14950], [9–16], [$frak(C)_(46)$], [4],
      [$frak(C)_(44)$], [26], [1878], [9–17], [self], [1],
      [$frak(C)_(45)$], [26], [34594], [10–17], [$frak(C)_(41)$], [0],
      [$frak(C)_(46)$], [26], [14950], [10–17], [$frak(C)_(43)$], [0],
      [$frak(C)_(47)$], [26], [16960], [10–17], [$frak(C)_(42)$], [0],
      [$frak(C)_(48)$], [27], [4385], [9–16], [$frak(C)_(49)$], [2],
      [$frak(C)_(49)$], [27], [4385], [11–18], [$frak(C)_(48)$], [0],
    ),
  )),
  caption: [The $49$ known prime classes with $g_2 = 2$. "Members" is the number of types in the
    class, "$f_0$" the range of the number of vertices of the members, "polar" the class of the polars, and "types" the number of types
    with at most nine vertices that reduce to the class. The class $frak(C)_1 = EE$ consists of
    two polytopes with $c = 1$; the class $frak(C)_(32)$ contains the cross-polytope and the
    $4$-cube.],
) <p7-tab-classes>

The $127$ types of (1) are unobstructed at every realization, by @p7-lem-additive and @p7-prop-D.
Only three of the classes contain a simplicial polytope: $frak(C)_5$, $frak(C)_(28)$ and
$frak(C)_(32)$; compare the description of the simplicial spheres with $g_2 = 2$ that are not
connected sums in [Zhe18, Thm 5.4].
@p7-fig-flipgraph shows the flip graph of the class $frak(C)_8$; a flip changes $f_0$ by one, so the edges join neighbouring columns.

#fig-flipgraph() <p7-fig-flipgraph>

*Invariants.* Classes with the same $f_0 + f_3$ are not separated by any quantity of a single
member that we computed. The numbers $f_1$, $f_2$, the numbers and sizes of the $2$-faces that
are not triangles, the numbers of vertices that are not simple and of facets that are not
tetrahedra, the incidence structure of these, and the order of the automorphism group all vary
within the classes. Among $67$ linear functions of the type (the numbers of vertices by degree,
of facets and $2$-faces by size, of incidences by degree and size, and others) only the constants
and $f_0 + f_3$ are constant along flips; this was tested on the $26$ classes with at most
$1000$ members (`code/part-7/linear_invariants.py`). One invariant of all removal moves is easy to see:

#proposition[
  Let $"Core"(cal(P))$ be the $5$-core of the incidence graph of $cal(P)$, the graph that remains when
  vertices and facets that lie in at most four facets, respectively have at most four vertices,
  are deleted repeatedly. If $cal(P)'$ is obtained from $cal(P)$ by a removal move, then
  $"Core"(cal(P)') = "Core"(cal(P))$.
] <p7-prop-core>

#proof[
  By polarity it suffices to consider a move of type I at $v$. In the incidence graph of
  $cal(P)$ the node $v$ has degree $4$; after its deletion the tetrahedra through $v$ have
  degree $3$. Deleting $v$ and these tetrahedra gives the same graph as deleting the node $T$,
  of degree $4$, from the incidence graph of $cal(P)'$. The $5$-core does not depend on the order
  of the deletions.
]

The $5$-core is empty for all types in the classes of @p7-tab-classes and for $DD$, so it
separates nothing here.

== Obstructed polytopes

The realization in [Fir20] has $c >= 1$ for $126$ of the types with at most nine vertices, and
then $c = 1$ (@p1-sec-bounds; `code/part-1/stresses_db.py`). They have $2 <= g_2 <= 7$. Let $EE = frak(C)_1$ be the class of the
polytope 8-102 with $f = (8, 21, 22, 9)$ and its polar 9-77.

#theorem[
  Each of these $126$ types reduces to a single prime class with the same $g_2$. In this way
  $62$ prime classes occur: $1, 12, 19, 21, 8, 1$ with $g_2 = 2, ..., 7$. The class with
  $g_2 = 2$ is $EE$; the $17$ types with $g_2 = 2$ among the $126$ are exactly the types of
  @p7-thm-two that reduce to $EE$.
] <p7-thm-obstructed>

This is a computation (`code/part-7/primes_obstructed_table.py`). So among the prime classes with $g_2 = 2$ that are reached from
polytopes with at most nine vertices, $EE$ is the only one with an obstructed member in
[Fir20]: the $809$ types with at most nine vertices that are members of the other $43$ classes
have $c = 0$ at the realization of [Fir20]. We now pass from one realization to all realizations. For $c = 0$ we use the flag peeling of
@p1-sec-peel, and for $c = 1$ the following variant.

#lemma(name: [peeling with one incidence less; cf. [RSZ20, Rem. 3.18]])[
  Let $e$ be an incidence of $cal(P)$, and suppose that the incidence graph of $cal(P)$ without the edge $e$ has an ordering $z_1, z_2, ...$ of its nodes
  such that for every $l$ the set of the neighbours of $z_l$ among $z_1, ..., z_(l-1)$, in the graph without $e$, is flag-independent in $cal(P)$ (@p1-def-flag). Then $c <= 1$ at every
  realization of $cal(P)$.
] <p7-lem-minus-one>

#proof[
  The proof of @p1-prop-peel shows that the rows of the Jacobian that belong to the incidences other than $e$ are linearly independent at
  every realization: the matrix of these rows is block triangular along the ordering, and the rows of every diagonal block are linearly independent by @p1-lem-flag-pre. One further row raises the
  corank by at most one.
]

#theorem[
  + The two members of $EE$ have $c = 1$ at every realization, and every type that reduces to
    $EE$ has $c = 1$ at every realization.
  + Every member of the other $48$ classes of @p7-tab-classes and of $DD$ is unobstructed at every
    realization. Hence every type that reduces to one of these $48$ classes or to two members
    of $DD$ is unobstructed at every realization.
  In particular a $4$-polytope with $g_2 = 2$ and at most nine vertices or at most nine facets
  is obstructed at some realization if and only if it is obstructed at every realization, and
  if and only if it reduces to $EE$.
] <p7-thm-everywhere>

#proof[
  By @p7-thm-intro-flip the values of $c$ that occur at the realizations are the same for all members of a flip class, and by @p7-eq-polar they are the same for a type and its polar.

  (1) It suffices to consider the polytope 8-102. With the labels $0, ..., 7$ of [Fir20] it has the facets
  $ F_0 = 01234, quad F_1 = 01256, quad F_2 = 01357, quad F_3 = 02456, quad F_4 = 03457, \
    F_5 = 12367, quad F_6 = 1567, quad F_7 = 23467, quad F_8 = 4567 . $
  The quadrilaterals $0256 = F_1 inter F_3$, $0357 = F_2 inter F_4$ and $2367 = F_5 inter F_7$ meet pairwise in the edges $05$, $26$, $37$, and no facet contains all three. So they form a prism tube, and $c >= 1$ at every
  realization by @p1-prop-elem-tube. After the deletion of the incidence of the vertex $0$ and the facet $F_1$, the ordering
  $ 7, 6, 5, 4, 3, F_7, F_5, 2, 1, F_4, F_3, F_2, F_0, 0, F_8, F_6, F_1 $
  satisfies the assumption of @p7-lem-minus-one (found and checked by computer), so $c <= 1$ at every realization.

  (2) Each of the $43$ classes of @p7-thm-two (2) other than $EE$ has a member with at most nine vertices that is flag-peelable (computed), so $c = 0$ at every realization of this member by
  @p1-prop-peel, and hence of all members. The five remaining classes of the table consist of the polars of the members of classes among these $43$. For $DD$ see @p7-prop-D.

  The computations are made by `code/part-7/peelable_classes.py`; they use only the face lattices. In fact all $809$ members of the $43$ classes with at most nine vertices are flag-peelable. The statements on the types that reduce to these classes follow from @p7-lem-additive: a simplex has $c = 0$, so
  $c(P)$ is the sum of the values at realizations of members of the classes. The last statement follows with @p7-thm-two and polarity.
]

#question[
  Is there a prime class with $g_2 = 2$ other than the $49$ classes of @p7-tab-classes? Is
  $EE$ the only prime class with $g_2 = 2$ that has an obstructed member?
] <p7-q-E>

== Uniqueness of the decomposition <p7-sec-unique-dec>

#question[
  Does the family of prime classes to which a $4$-polytope reduces depend on the choice of the
  reducing steps?
] <p7-q-unique>

We found no type for which it does. For the types with $g_2 <= 2$, at most nine vertices and
$f_0 + f_3 <= 23$ ($17321$ types with $g_2 = 1$ and $27561$ with $g_2 = 2$) we computed the set
of all families that can be reached by any sequence of reducing steps
(`code/part-7/all_outcomes.py`, `code/part-7/classes_facts.py`); it has one element in every case. For the remaining types with
$g_2 <= 2$ we compared random reductions (`code/part-7/random_order.py`).

A proof would have to deal with the fact that a flip can destroy every move with $q >= 1$ and
every splitting. For example, exactly $19$ types are connected sums of two members of $DD$
(this number is not related to the number of the $19$ classes of @p7-prop-cut-classes).
They lie in one flip class, which has $680$ members. No member has a move with $q >= 1$, and
the other $661$ members are not connected sums, nor are their polars; so the class is not
prime, but most of its members have only flips. For this class, for the class of the four
sums of a member of $DD$ and a member of $EE$ ($124$ members) and for the two classes of the
sums of two members of $EE$ ($4$ and $10$ members) we computed all families that can be
reached, with two implementations: in each case only the family of the two summand classes
occurs.
