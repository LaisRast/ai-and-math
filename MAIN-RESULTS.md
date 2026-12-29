# Main results

> **Written and reviewed by AI, only parts checked by a human.** Every theorem has a written proof in the linked text, but no person has checked any of the texts as a whole. Verify before you use anything.

The texts are ordered roughly by the importance of the results. Under every theorem, the notes say where it is in the text, whether the proof uses a computer, what was known before, and what is open. Numbers such as "Theorem 1.2" refer to the text. Some statements are slightly shortened; the exact version is always the one in the text.

1. [Lower bound inequalities for all convex polytopes](#1-lower-bound-inequalities-for-all-convex-polytopes): two conjectures of Kalai (1994)
2. [Elementary polytopes](#2-elementary-polytopes): a complete description, and three conjectures of Kalai (1994)
3. [Stresses of a 4-polytope and its polar](#3-stresses-of-a-4-polytope-and-its-polar): a question of Kalai (1987)
4. [Small projectively unique 4-polytopes](#4-small-projectively-unique-4-polytopes): 21 vertices, and an infinite family
5. [Singularities of realization spaces](#5-singularities-of-realization-spaces): small polytopes whose realization space is not a manifold
6. [Realization spaces of hypersimplices](#6-realization-spaces-of-hypersimplices): the exact dimension at the standard hypersimplex
7. [Projectively unique order polytopes](#7-projectively-unique-order-polytopes): counterexamples to a conjecture of Bogart, Gouveia and Torres

Throughout, $`f_k`$ is the number of $`k`$-dimensional faces of a polytope, and $`f_{0,d-1}`$ is the number of pairs of a vertex and a facet that contains it.

---

## 1. Lower bound inequalities for all convex polytopes

[Text](polytopes/lower-bound-inequalities/main.pdf), 22 pages

**Notation.** For a polytope $`F`$ let $`g_1(F) = f_0(F) - \dim F - 1`$; this is $`0`$ exactly for simplices. For a $`d`$-polytope $`P`$ let $`g_{1,j}`$ be the sum of $`g_1(F)`$ over all $`j`$-dimensional faces $`F`$ of $`P`$. Let $`\varphi_k(n,d)`$ be the number of $`k`$-faces of a stacked $`d`$-polytope with $`n`$ vertices. For $`d \ge 4`$, a $`d`$-polytope is *elementary* if its toric number $`g_2`$ is $`0`$.

**Theorem 1** (Kalai's Conjecture 17 for convex polytopes). *Let $`P`$ be a convex $`d`$-polytope with $`n`$ vertices, $`d \ge 2`$. Then*

```math
f_k + g_{1,k} + g_{1,k+1} \;\ge\; \varphi_k(n,d) \quad (0 \le k \le d-2), \qquad f_{d-1} + g_{1,d-1} \;\ge\; \varphi_{d-1}(n,d).
```

*For $`d \ge 4`$, equality for one $`k \ge 1`$ holds if and only if $`P`$ is elementary, and then equality holds for all $`k`$.*

**Corollary 2.** *Every convex $`d`$-polytope, $`d \ge 2`$, satisfies*

```math
f_{0,d-1} \;\ge\; (d-1)\,(f_0 + f_{d-1}) - (d+1)(d-2).
```

*For $`d \ge 4`$, equality holds if and only if $`P`$ is elementary.*

**Theorem 3** (Kalai's Conjecture 18 for convex polytopes, with corrected indices). *The inequalities of Theorem 1 are the case $`m = 1`$ of a family of inequalities with $`g_0, \dots, g_m`$ in place of $`g_0, g_1`$. These hold for all convex $`d`$-polytopes and all $`m \ge 0`$, with equality for $`m \ge \lfloor d/2 \rfloor`$.*

**Notes**
- *In the text:* Theorem 1.2, Corollary 1.3, Theorem 1.5.
- *Proof:* by hand. It uses published theorems, above all Karu's hard Lefschetz theorem for all convex polytopes.
- *Before:* Barnette (1973) proved the lower bound theorem for simplicial polytopes. The case $`k = 1`$ of Theorem 1 is due to Whiteley and Kalai.
- *Open:* abstract polytopes, which Kalai's Conjecture 17 includes; the case of equality in Theorem 3 for $`m \ge 2`$.

---

## 2. Elementary polytopes

[Text](polytopes/elementary-polytopes/main.pdf), 329 pages

**Notation.** *Elementary* is defined in Section 1; for a 4-polytope it means $`f_{0,3} = 3(f_0 + f_3) - 10`$. All 3-polytopes are elementary. A *section* of a $`d`$-polytope is a set of $`d`$ vertices, every $`d-1`$ of them in a common facet, but not all $`d`$. A polytope can be cut along a section into two; the inverse operation is a *gluing*, and it needs a condition on simple vertices. A *removal move* removes a simple vertex and takes the convex hull of the others, or it is the polar operation.

**Theorem 4.** *Let $`d \ge 4`$. A $`d`$-polytope is elementary if and only if it can be obtained by gluing from simplices, iterated pyramids over 3-polytopes with 4-connected graph, and iterated pyramids over the hypersimplices $`\Delta(m,2)`$, $`5 \le m \le d+1`$.*

**Theorem 5.** *Let $`d \ge 3`$. A $`d`$-polytope is elementary if and only if removal moves transform it into the simplex.*

**Theorem 6.** *Let $`P`$ be an elementary $`d`$-polytope, $`d \ge 3`$. Modulo affine maps, the realization space of $`P`$ is diffeomorphic to $`\mathbb{R}^N`$ with $`N = f_0 + f_{d-1} - 2(d+1)`$. There is a realization in which every combinatorial automorphism of $`P`$ is induced by an isometry.*

**Theorem 7** (two conjectures of Kalai). *Every elementary polytope has a realization with rational coordinates, and the graph of every elementary $`d`$-polytope, $`d \ge 3`$, is $`(d+1)`$-colourable.*

**Theorem 8** (counterexample to a stronger conjecture of Kalai). *For every $`d \ge 4`$ there is an elementary $`d`$-polytope whose 2-faces can be triangulated without new vertices such that the resulting graph is not $`(d+1)`$-colourable. For $`d = 4`$ there is an example with 14 vertices.*

**Theorem 9.** *An integer vector $`(f_0, f_1, f_2, f_3)`$ with $`f_0 - f_1 + f_2 - f_3 = 0`$ is the $`f`$-vector of an elementary 4-polytope if and only if*

```math
x = 4f_0 - 10 - f_1 \ge 0, \qquad y = 4f_3 - 10 - f_2 \ge 0, \qquad z = 4f_1 - 7f_0 - 3f_3 + 10 \ge 0
```

*and none of the following holds: $`z = 1`$; or $`z = 0, 2, 4`$ and $`x - z/2 - 3`$ is divisible by 6; or $`f_0 = f_3 = n`$ and $`f_1 = f_2 = 4n - 10`$ with $`n = 6, 7, 8, 12`$.*

**Theorem 10.** *Exactly seven elementary 4-polytopes are projectively unique.*

**Notes**
- *In the text:* Theorems A to E and G of the introduction, with references to the parts where they are proved.
- *Proof:* Theorems 4 to 8 by hand; the colouring in Theorem 7 uses the four colour theorem. In Theorem 9 one vector, $`(12, 38, 38, 12)`$, is excluded by a computer. Theorem 10 uses a finite list made by computer.
- *Before:* for simplicial polytopes the elementary polytopes are the stacked ones, by the lower bound theorem. For $`d = 3`$, Theorems 5 to 7 go back to Steinitz and Mani, and to the four colour theorem. The three inequalities in Theorem 9 are due to Bayer.
- *Open:* a description of the elementary polytopes that is not recursive; the face numbers for $`d \ge 5`$.
- The text has seven parts and many more results, for example on the uniqueness of the pieces in Theorem 4, on face numbers in higher dimensions and on 4-polytopes with $`g_2 \ge 1`$.

---

## 3. Stresses of a 4-polytope and its polar

[Text](polytopes/stress-pairing/main.pdf), 39 pages

**Notation.** The edges of a 4-polytope $`P`$, with diagonals that triangulate its 2-faces, form a bar framework. Let $`S(P)`$ be the space of its self-stresses; its dimension is $`g_2(P)`$. Let $`P^{\ast}`$ be the polar polytope.

**Theorem 11.** *Let $`P`$ be a convex 4-polytope. A stress of $`P`$ and a stress of $`P^{\ast}`$ define two 1-cycles in the boundary of $`P`$, a 3-sphere, with coefficients in exterior powers. Their linking number is a bilinear pairing*

```math
\mathrm{lk}_P : S(P) \times S(P^{\ast}) \to \mathbb{R},
```

*well defined after the choice of an orientation, symmetric in $`P`$ and $`P^{\ast}`$, and perfect. So $`S(P^{\ast})`$ is canonically the dual space of $`S(P)`$, up to this orientation.*

**Notes**
- *In the text:* Theorem 1.1 and Corollary 1.2.
- *Proof:* by hand. No rationality of $`P`$ is assumed.
- *Before:* Kalai asked in 1987 for a natural isomorphism between the two spaces. That they have the same dimension is known and elementary. T. Braden stated in [2006](https://arxiv.org/abs/math/0511488) that a canonical perfect pairing exists, with a sketch of proof and without a formula.
- *Also in the text:* a formula in a Schlegel diagram (Proposition 3.6), connected sums and removal of a simple vertex (Proposition 6.1), polygons (Proposition 7.1).
- *Open:* whether this pairing and Braden's are the same.

---

## 4. Small projectively unique 4-polytopes

[Text](polytopes/small-projectively-unique-4-polytopes/main.pdf), 16 pages

**Notation.** A polytope is *projectively unique* if every polytope with the same face lattice is its image under a projective transformation.

**Theorem 12.** *There is a projectively unique 4-polytope with 21 vertices and 24 facets. Its $`f`$-vector is $`(21, 75, 78, 24)`$.*

**Theorem 13.** *For every $`n \ge 0`$ there is a projectively unique 4-polytope with $`29 + n`$ vertices and $`29 + n`$ facets.*

**Notes**
- *In the text:* Theorem 1.1 and Theorem 1.2.
- *Proof:* Theorem 12 by hand. In Theorem 13 the uniqueness is by hand; the existence of the first polytope of the family needs a computer, for the signs of 113 explicit numbers.
- *Before:* that infinitely many projectively unique 4-polytopes exist was shown first by Aran S. Ziegler in a [preprint of December 2026](https://doi.org/10.5281/zenodo.25697872). What is added here are much smaller examples; the smallest one described there has 394 vertices.

---

## 5. Singularities of realization spaces

[Text](polytopes/singularities/main.pdf), 45 pages

**Notation.** The *realization space* of a polytope is the set of all polytopes with the same face lattice. It is cut out by one equation for every incidence of a vertex and a facet; the number of unknowns minus the number of equations is the *natural guess* for its dimension.

**Theorem 14.** *There is a 4-polytope with 10 vertices, the bipyramid over the gyrobifastigium, whose realization space is not a topological manifold. The realization space of every 4-polytope with at most 9 vertices is a smooth manifold.*

**Theorem 15.** *For every $`m \ge 5`$ there is a 4-polytope with $`3m - 2`$ vertices whose realization space is not pure: two smooth parts of different dimensions meet in it.*

**Theorem 16.** *The realization space of the 24-cell is not a topological manifold at the regular 24-cell.*

**Theorem 17.** *There is a projectively unique 14-polytope with 18 vertices whose realization space has dimension one less than the natural guess.*

**Theorem 18.** *There is a 12-polytope with 16 vertices whose slack ideal is not radical.*

**Notes**
- *In the text:* Theorems 3.1 and 3.2, Theorem 3.3, Theorem 4.1, Theorem 5.1, Theorem 6.1.
- *Proof:* the first part of Theorem 14, and Theorems 15 and 16, by hand. The second part of Theorem 14 needs the published lists of all 4-polytopes with at most 9 vertices and a computer; Theorems 17 and 18 need finite lists made by computer.
- *Before:* Rastanawi, Sinn and Ziegler ([arXiv:2007.00645](https://arxiv.org/abs/2007.00645)) showed that the realization space of the 24-cell is not smooth at the regular 24-cell and asked whether it is a topological manifold. Theorem 18 answers a part of a question of Gouveia, Macchia, Thomas and Wiebe ([arXiv:1808.01692](https://arxiv.org/abs/1808.01692)).
- *Open:* whether the realization space of the 24-cell has the same dimension everywhere.

---

## 6. Realization spaces of hypersimplices

[Text](polytopes/hypersimplices/main.pdf), 24 pages

**Notation.** The *hypersimplex* $`\Delta(n,k)`$ is the convex hull of all 0/1-vectors of length $`n`$ with exactly $`k`$ ones. All dimensions below are modulo projective transformations.

**Theorem 19.** *Let $`3 \le k \le n-3`$.*

- *(a) At the standard hypersimplex $`\Delta(n,k)`$ the realization space has dimension exactly $`n + 1`$.*
- *(b) There is an explicit family of realizations of dimension $`n + 1`$, given by the Weierstrass $`\sigma`$-function, that converges to the standard hypersimplex.*
- *(c) At generic points of this family the realization space is a smooth manifold, and all nearby realizations belong to the family.*
- *(d) For $`n \le 8`$, all realizations close to the standard hypersimplex lie in the Zariski closure of the family.*

**Notes**
- *In the text:* Theorem 1.1; (a) and (b) are in the other order there.
- *Proof:* (a) and (b) by hand; (c) needs the rank of one rational matrix, for $`\Delta(6,3)`$; (d) needs computer algebra.
- *Before:* Grande, Padrol and Sanyal proved the upper bound $`\binom{n-1}{2}`$, which is larger than $`n+1`$.
- *Open:* whether (d) holds for $`n \ge 9`$.

---

## 7. Projectively unique order polytopes

[Text](polytopes/order-polytopes/main.pdf), 17 pages

**Notation.** The *order polytope* of a finite poset is the set of its order-preserving maps to $`[0,1]`$. A *cycle poset* is a poset whose Hasse diagram is a cycle with at least two minimal elements.

**Theorem 20.** *The order polytope of every cycle poset is projectively unique.*

**Corollary 21.** *For every $`d \ge 6`$ there is a poset with $`d`$ elements that has an antichain of size 3 and a projectively unique order polytope. The antichains in such posets can be arbitrarily large.*

**Proposition 22.** *No poset with at most 5 elements has the property in Corollary 21. With 6 elements there are exactly 3 such posets, and with 7 elements exactly 25.*

**Notes**
- *In the text:* Theorem 1.1, Corollary 1.2, Proposition 8.1.
- *Proof:* Theorem 20 and Corollary 21 by hand. Proposition 22 by computer; the case of 7 elements was computed with one program only.
- *Before:* Bogart, Gouveia and Torres conjectured that no poset as in Corollary 21 exists ([arXiv:2005.00640](https://arxiv.org/abs/2005.00640), Conjecture 5.8). So Corollary 21 disproves their conjecture.
- *Open:* their other conjecture (5.6), that order polytopes of posets without an antichain of size 3 are graphic.
