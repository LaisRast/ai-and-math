#import "../preamble.typ": *

= Introduction <sec-intro>

A polytope $X$ is _projectively unique_ if every polytope with the same face lattice is the image of $X$ under a projective transformation. In dimension $d <= 3$ there are only finitely many projectively unique polytopes, and they are
classified: for $d = 3$ they are the polytopes with at most $9$ edges [Grü03, Sect. 4.8]. In dimension $4$ Shephard made a list of eleven, reported by McMullen [Mc76] and printed in [AZ15, Table A.1]; it was conjectured to be complete.
Perles and Shephard [PS74] asked whether the number of projectively unique $d$-polytopes is finite for each $d$. Adiprasito and Ziegler proved that it is infinite for every $d >= 69$ [AZ15, Thm II]. Adiprasito asked the question again for $d = 4$ [Adi20, Problem 7.1]. In a recent preprint Aran S. Ziegler [Zie26] shows that the number is infinite for every $d >= 4$; the $4$-polytopes in that family have $1836 k - 6$ vertices for $k >= 1$. A separate example with $394$ vertices shows that Shephard's list is not complete. According to the preprint, the proofs of uniqueness are also formalised in Lean 4. That preprint appeared before this text; the present work was done independently.

In this text we construct much smaller examples. The first one has a symmetry of order $6$, and its existence and its uniqueness are proved by hand.

#theorem[
  There is a projectively unique $4$-polytope with $21$ vertices and $24$ facets. Its $f$-vector is $(21, 75, 78, 24)$.
] <thm-small>

The polytopes in Shephard's list have at most $9$ vertices, so this polytope is not in the list. From the polytope in @thm-small we obtain an infinite family by cutting off vertices.

#theorem[
  For every $n >= 0$ there is a projectively unique $4$-polytope with $29 + n$ vertices and $29 + n$ facets.
] <thm-main>

The construction in [Zie26] is different. It gives polytopes with rational coordinates by one formula. Our polytopes are much smaller, we know all their facets, and the infinite family comes from cuts near one corner that preserve uniqueness. The coordinates that we use lie in a number field of degree $3$.

A pyramid over a projectively unique polytope is projectively unique (@lem-pyramid). So @thm-main gives infinitely many examples in all higher dimensions, too. The following statement also follows from [Zie26].

#corollary[
  Infinitely many combinatorial types of projectively unique $d$-polytopes exist if and only if $d >= 4$.
] <cor-dimensions>

The proof has three parts.

+ _A symmetric polytope $P$ that is projectively unique_ (@sec-polytope and @sec-unique). This is the polytope in @thm-small. It has $21$ vertices and $24$ facets. We take the free sum of two triangles, which has $6$ vertices $vc(0), ..., vc(5)$ and a symmetry of order $6$, and add two more orbits of $6$ points and one orbit of $3$ points. Up to the symmetry $P$ has only four facets.
  Some of its $2$-faces and a few signs force the points $vc(i)$ into the right position in every realization, and then only six positive numbers $x_0, ..., x_5$ are left. They satisfy one equation and its cyclic shifts. By comparing opposite numbers, and then the largest and the smallest one, we show that all $x_i$ are equal to one number $xi$.
+ _A cut that can be repeated_ (@sec-cut). If a polytope has a certain corner, we cut off one vertex by a hyperplane that is spanned by four other vertices. The facets around the cut still meet in the lost vertex, so in every realization the cut can be undone, and uniqueness is inherited. If the cut is possible, then the new polytope has the same kind of corner again. If the first two cuts are possible, then the cut can be repeated forever.
+ _The start_ (@sec-start). We cut $P$ with five hyperplanes, such that the resulting polytope $X_0$ has this corner. The proof for $P$ also shows that $X_0$ is projectively unique, since the three lost vertices can be found again as common points of two lines.

We found $P$ by a computer search among polytopes with a cyclic symmetry, and the five cuts by a second search. The proofs do not depend on a computer, with one exception: to show that $X_0$ has the face lattice we claim, we checked the signs of $113$ explicit numbers in the field $QQ(xi)$ with exact arithmetic (@lem-X0). The numbers are listed in the appendix.
