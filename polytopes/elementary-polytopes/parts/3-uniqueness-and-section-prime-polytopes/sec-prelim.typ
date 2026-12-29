#import "notation.typ": *

= Terms, notation and data <p3-sec-prelim>

We keep the notation of Part II (@p2-tab-notation). In particular $P$ is a $4$-polytope, $lev(P) = f_0 + f_3 - 10$ is its level, a section $Sigma$ has the pieces $Q_1$, $Q_2$, and $M(Sigma)$ is the set of the $m(Sigma)$ triangles of $Sigma$ that are not
$2$-faces of $P$. The following terms are used all the time.

- _Kinds of sections_ (@p2-def-kinds). A section is of _flip kind_ if $m = 4$ and one piece is a simplex. This means that it is the neighbour set of a simple vertex whose removal is a flip (@p2-lem-inverse, @p2-lem-levels). All other sections are _reducing_: both pieces
  have smaller level than $P$. A section is _proper_ if no piece is a simplex. A type is _section-irreducible_ if neither $P$ nor $P^*$ has a reducing section, and _section-prime_ if neither has a proper section. So a section-irreducible type is section-prime.
- _Pyramids._ A section-irreducible $3$-polytope is one without a reducing triangular section, in itself or its polar; the pyramids over these $3$-polytopes, other than the simplex, form the set $Irr$ (@p2-prop-irreducible). The sections of $pyr(K)$ are the sets ${a} union t$, where $a$ is the apex and $t$ is a triangular
  section of $K$ (@p2-thm-pyr-sections).
- _Crossing sections, pieces and seams_ are defined in @p2-sec-crossing-sections, _removal moves, flips and flip classes_ in @p2-sec-moves, _frameworks of Kalai_ in @p2-sec-rigidity, and the medial graph of a $3$-polytope in @p2-sec-rooted.

The combinatorial facts on sections in @p2-sec-crossing-sections, on the cut (@p2-prop-cut) and on the gluing (@p2-thm-gluing) hold for all $4$-polytopes. For elementary polytopes we use in addition the classification (@p2-cor-classification) and its consequences. Each statement below says which case it is.

*The types of low level.* By @p2-thm-reduction every elementary $4$-polytope arises from the simplex by the inverses of removal moves. The inverse of a move of type I is the gluing of a simplex along a tetrahedral facet, the inverse of a move of type II is the polar operation, and a removal move does not raise the level. So the elementary
types up to a given level are obtained completely by applying these operations again and again, starting with the simplex, and by comparing canonical forms. The program `code/part-3/levels.cpp` does this. Its numbers are in @p3-tab-levels.

#figure(
  table(
    columns: 14,
    align: (left,) + (right,) * 13,
    inset: (x: 4pt, y: 4pt),
    table.header[level][$0$][$1$][$2$][$3$][$4$][$5$][$6$][$7$][$8$][$9$][$10$][$11$][$12$],
    [types], [$1$], [$0$], [$1$], [$2$], [$5$], [$8$], [$33$], [$102$], [$398$], [$1626$], [$7155$], [$32228$], [$149179$],
    [pyramids], [$1$], [$0$], [$1$], [$2$], [$2$], [$4$], [$12$], [$22$], [$58$], [$158$], [$448$], [$1342$], [$4199$],
    [flip classes], [$1$], [$0$], [$1$], [$2$], [$5$], [$6$], [$25$], [$69$], [$249$], [$883$], [$3603$], [$14861$], [$64066$],
  ),
  caption: [The number of the elementary types of $4$-polytopes of each level, of the pyramids among them, and of their flip classes. A type and its polar are counted separately if they are different. Computed by `levels.cpp`.],
) <p3-tab-levels>

The numbers up to level $9$, together $2176$ types, agree with those obtained from Firsching's enumeration of the $4$-polytopes with at most nine vertices [Fir20], which is independent of the theory: a type of level at most $9$ or its polar has at most nine vertices. The second row is the number of $3$-polytopes with $lev + 6$ edges.
Names such as 7-4 or 8-50 are those of [Fir20], number of vertices and index; where such a type is used, its facets are given or are in the programs.

All programs of this part are in the folder `code/part-3`, and its file `README.md` says which statement each of them checks. They work with exact integers on the incidences of vertices and facets. The only exceptions are the checks of coordinates for @p3-comp-section-prime (3) and @p3-rem-relaxed-push, which use rational numbers. There is one implementation of most of them. Their results are
stated in environments called Computation. A statement called Theorem, Proposition, Lemma or Corollary does not depend on a program, unless its header says so.
