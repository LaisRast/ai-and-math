#import "../preamble.typ": *

= Computations <sec-checks>

No proof in this text uses a computer. The computations test the statements, and they say something about the question whether the inequalities are new. The programs are in the folder `code/`; except for @comp-random the results were checked with exact arithmetic.

#computation[
  The following identities hold for all polytopes of dimension at most $9$: @lem-fake with @lem-coefficients, formula @eq-psi-high, @lem-double-count, the identity @eq-identity, and the equations in @prop-k2 and @prop-d5. Here both sides are linear functions of the flag numbers. By a theorem of Bayer and Billera the flag vectors of all $d$-polytopes span a space of known dimension, a Fibonacci number [BB85], and we compared the two sides on a basis of this space, the coefficients of the $c d$-index.
] <comp-identities>

#computation[
  For $31$ polytopes of dimensions $4$ to $7$ the inequality @eq-general was checked for all $m$ and $k$, with exact face lattices. There was no violation, and for $1 <= k <= d - 1$ we had $Psi_k = 0$ exactly for the elementary polytopes. For $m >= 2$ and $m <= k <= d - 1$ there was equality exactly if $g_(m+1) (P) = 0$. @tab-examples shows some of the values.
] <comp-examples>

#figure(
  table(
    columns: 4,
    align: (left, left, left, left),
    table.header([$d$], [$P$], [$g_0, g_1, dots$], [$Psi_1, dots, Psi_(d-1)$]),
    [$5$], [$Delta_2 times Delta_3$], [$1, 6, 3$], [$3, 8, 7, 2$],
    [$5$], [join of two squares], [$1, 2, 1$], [$1, 4, 5, 2$],
    [$5$], [$Delta(6, 3)$], [$1, 14, 5$], [$5, 20, 25, 10$],
    [$6$], [$Delta(7, 2)$], [$1, 14, 0, 0$], [$0, 0, 0, 0, 0$],
    [$6$], [$Delta(7, 3)$], [$1, 28, 21, 0$], [$21, 105, 175, 119, 28$],
    [$7$], [$Delta(8, 4)$], [$1, 62, 98, 14$], [$98, 602, 1260, 1190, 518, 84$],
  ),
  kind: table,
  caption: [The excess $Psi_k$ for some polytopes. $Delta_i$ is a simplex of dimension $i$, and $Delta(m, j)$ is the hypersimplex with the vertices in ${0, 1}^m$ that have $j$ entries $1$.],
) <tab-examples>

For $m = 2$ and $d = 7$, the first case with content by @rem-m-two, the differences of the two sides of @eq-general for $k = 2, dots, 6$ are $14, 70, 126, 98, 28$ for $Delta(8, 4)$ and $4, 15, 21, 13, 3$ for $Delta_3 times Delta_4$.

#computation[
  For $17300$ random polytopes with coordinates in ${0, 1}$ or ${0, 1, 2}$, namely $10000$ of dimension $5$, $6000$ of dimension $6$ and $1300$ of dimension $7$, we had $Psi_(d-1) >= 0$ and $Psi_(d-2) >= 0$, and the two numbers vanished for the same polytopes. The convex hulls were computed in floating-point arithmetic, so this is a test and not a proof even for these polytopes.
] <comp-random>

The next computation concerns Kalai's expectation that the inequalities are independent of the known ones. A _convolution_ of two linear functions $alpha$, $beta$ of the flag numbers of polytopes of dimensions $i$ and $j$ is the function $sum_F alpha(F) beta(P\/F)$ of $(i + j + 1)$-polytopes, the sum over the faces of dimension $i$ [Kal88]. If $alpha$ and $beta$ are non-negative, so is the convolution. We consider three lists of non-negative functions, each closed under convolutions.
- _Toric numbers._ All $g_i$, $i >= 0$, in all dimensions at most $d$.
- _Ehrenborg's inequalities._ The inequalities that Ehrenborg [Ehr05, §5] lists for $d <= 6$ follow from these: every coefficient of the $c d$-index is at least as large as for the simplex; $g_i >= 0$, for $P$ and for the polar of $P$. His lifting theorem [Ehr05, Thm 3.1] makes new inequalities from old ones. Let $H$ be a linear combination of words in $c$ and $d$, seen as a linear function of the coefficients of the $c d$-index. If $H$ is non-negative for all polytopes, then so is $u H v$ for all words $u, v$ in $c$ and $d$ such that $u$ does not end in $c$ and $v$ does not begin with $c$. We take all inequalities named here in the dimensions at most $d$, the positive constants, and close the list under convolutions and liftings.
- _Facets._ All $g_i$, the inequalities @eq-general for $m = 0$ and those for $k = d - 1$, in all dimensions at most $d$, and all these inequalities for the polar polytopes.

#computation[
  - For $d = 6$ and $d = 7$ the function $Psi_2$ is a non-negative linear combination of functions of the first list, and for $3 <= k <= d - 1$ the function $Psi_k$ is not.
  - For $d = 6$ the functions $Psi_2$ and $Psi_3$ are non-negative combinations of functions of the second list, and $Psi_4$ and $Psi_5$ are not.
  - For $d = 6$ and $d = 7$ all $Psi_k$, $2 <= k <= d - 1$, are non-negative combinations of functions of the third list.
] <comp-independent>

The certificates were found with linear programs and then checked exactly: in the positive cases a combination with rational coefficients, and in the negative cases a linear function $y$ with integer coefficients that is non-negative on the list and negative on $Psi_k$. This $y$ is not the flag vector of a polytope, of course; it only shows that $Psi_k >= 0$ is not a formal consequence of the list.

So for $d = 6$ the inequalities for $k = 4$ and $k = 5$ are not linear consequences of those listed in [Ehr05]. We do not know whether they appear elsewhere; see @sec-known for the limits of our search. The third item confirms @cor-inequality for $d = 6, 7$ and the middle values of $k$ in a way that does not use @lem-one-cone, given the case of facets.
