#import "../preamble.typ": *

= Introduction <sec-intro>

A polytope is _projectively unique_ if every polytope with the same face lattice is its image
under a projective transformation (we fix the labelling of the faces, see @sec-faces). Infinitely many
projectively unique polytopes were constructed by Adiprasito and Ziegler in every dimension $d >= 69$
[AZ15, Thm II], and recently by Aran S. Ziegler, in a preprint, in every dimension $d >= 4$ [Zie26]. It is
in general hard to decide whether a given polytope is projectively unique. Here we consider this question
for order polytopes.

The _order polytope_ $OO(Pi)$ of a
finite poset $Pi$ is the set of order-preserving maps from $Pi$ to $[0,1]$ [Sta86]. Bogart,
Gouveia and Torres [BGT22] studied which order polytopes are projectively unique. An antichain
of size $3$ in $Pi$ gives a face of $OO(Pi)$ that is a $3$-cube (@sec-ord-def), and the
$3$-cube is not projectively unique. A face of a projectively unique polytope need not be
projectively unique (every polytope with algebraic vertex coordinates is a face of a projectively unique one
[AP16]), so this does not decide the question; in the words of [BGT22, §5] it
"strongly suggests" that $OO(Pi)$ may then not be projectively unique. They proved that the order
polytope of a ranked poset without an antichain of size $3$ is graphic, and therefore
projectively unique [BGT22, Thm 5.4], and they made two conjectures, which we quote from the
arXiv version of [BGT22], whose numbering we use (we could not see the published version):

- [BGT22, Conj. 5.6]: _Let $Pi$ be a finite poset (not necessarily ranked) with no
  $3$-antichain. Then $OO(Pi)$ is graphic._
- [BGT22, Conj. 5.8]: _Let $Pi$ be a finite poset. If $OO(Pi)$ is projectively unique, then
  $Pi$ has no antichain of size $3$._

Here _graphic_ is a property of the slack ideal of the polytope that implies projective
uniqueness (@sec-slack). We show that the second conjecture fails, for an infinite family of
posets with arbitrarily large antichains.

Let $k >= 2$ and $ell = (ell_0, ..., ell_(2k-1))$ be positive integers. The _cycle poset_
$Z(ell)$ is the poset whose Hasse diagram is a cycle, made of $2k$ chains with $ell_0, ..., ell_(2k-1)$
cover relations that go alternately up and down (@sec-ord-main, @fig-ord-posets). For
$ell = (1, ..., 1)$ it is the _crown_ with $2k$ elements.

#theorem[
  The order polytope of every cycle poset $Z(ell)$, $k >= 2$, is projectively unique.
] <thm-ord>

#corollary[
  Conjecture 5.8 of [BGT22] fails for a poset with $d$ elements for every $d >= 6$, for example
  for $Z(d-4, 1, 1, 2)$, which has width $3$. For every $k >= 3$ the order polytope of the crown
  with $2k$ elements is projectively unique and has a face that is a $k$-cube.
] <cor-ord-bgt>

The proof (@sec-ord-gale, @sec-ord-proof) has two parts. For the crowns we work with a Gale
diagram of the facets: the vertices of the order polytope prescribe which sets of the Gale
vectors have positive linear dependencies, and for crowns these conditions determine the
vectors up to a linear map and positive factors. Every cycle poset arises from a crown by
subdividing cover relations. On the level of polytopes this is the facet wedge
[BGT22, Prop. 4.6], polar to the vertex split, for which McMullen proved that projective
uniqueness is preserved under a condition [Mc76]; we prove a statement of this kind for Gale
diagrams (@lem-ord-series) and check its hypothesis for cycle posets. The same lemma allows to
attach chains to the minimal and maximal elements of a cycle poset (@cor-ord-chains). The
crown with four elements has width $2$, and its order polytope is projectively unique by
[BGT22, Thm 5.4]; the counterexample $Z(2,1,1,2)$ with six elements arises from it by subdividing two
cover relations. A computer census shows that six elements is the smallest size of a
counterexample to Conjecture 5.8, and that there are counterexamples with seven elements that
are not covered by our results (@prop-ord-census).

For the order polytopes of cycle posets the natural count of the dimension of the realization
space, unknowns minus incidence equations, is at most the dimension $d(d+2)$ of the realization
space, with equality only in a subfamily with two minimal elements, and the difference is
unbounded in the family (@prop-ord-ng). So for most cycle posets the incidence equations are dependent at every realization, and still
any two realizations are projectively equivalent.

To our knowledge Conjecture 5.6 remains open; we have no counterexample. The two conjectures
together would imply that every projectively unique order polytope is graphic, as the authors
of [BGT22] note. The failure of Conjecture 5.8 removes this implication, but does not refute
the statement, and @thm-ord does not decide it: by [GMTW20, Thm 4.4] a projectively unique
polytope is graphic iff its slack ideal is toric. For our family we ask:

#question[
  Is the order polytope of every cycle poset graphic?
] <q-ord-graphic>

By a computation the order polytopes of all $24$ cycle posets with at most $8$ elements, up to isomorphism and
duality, are graphic. The program `code/graphic.py` sets the variables of the symbolic slack matrix
on a spanning tree of the non-incidence graph to $1$ and checks that the ideal of the minors, saturated by
the variables, is then the maximal ideal of the point $(1, ..., 1)$. This was done with one program
only and has not been repeated independently.

Posets whose Hasse diagram is a cycle are called _circular fence posets_ in [Kah26, Def. 4.1] (this includes the case of one minimal
and one maximal element, which we exclude); the order
polytopes of crown posets were recently studied from the enumerative side in [LSML26] and
[Lee26, §4.5]. These papers do not consider realization spaces. The thesis [Tor20] has a chapter on
projectively unique order polytopes; we could not access its full text, so we do not know whether it
contains more on Conjecture 5.8 than [BGT22].

*Computations.* @thm-ord, @cor-ord-bgt, @prop-ord-ng, @cor-ord-chains and @prop-ord-converse are proved without a computer. @prop-ord-census, the coranks in @tab-ord and the statements marked
as computed rest on computations. All of them are exact, over $bb(Q)$, in SageMath and Python;
the programs are in the folder `code/` and are named where they are used.

*Organisation.* @sec-prelim collects the definitions and facts we use. @sec-ord-main introduces
cycle posets and explains the proof on an example with six elements. @sec-ord-gale treats facet Gale
diagrams and the subdivision of a cover relation, and @sec-ord-proof proves @thm-ord. @sec-ord-ng computes the natural guess for the dimension of the realization space,
@sec-ord-series attaches chains, and @sec-ord-census reports the census of posets with at most
seven elements.
