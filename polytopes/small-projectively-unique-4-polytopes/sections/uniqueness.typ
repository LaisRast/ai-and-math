#import "../preamble.typ": *

= Uniqueness <sec-unique>

We fix the labels of the faces: a polytope $X$ is _projectively unique_ if for every polytope $Y$ and every isomorphism from the face lattice of $X$ to that of $Y$ there is a linear isomorphism that maps $X$ onto $Y$ and induces it. This implies the definition of the introduction.

#theorem[
  The polytope $P$ is projectively unique.
] <thm-P>

We prove a slightly more general statement about $21$ vectors, because we use it again for the polytopes of the infinite family. For all $i$ consider the sets
$ E_i & = {va(i), vB(i), vc(i), vc(i+3), vc(i+5)} subset Q_i inter S_(i+4), \
  G_i & = {va(i+1), va(i+2), vB(i), vc(i+2), vd(i)} subset R_i inter S_i, quad
  K_i = {va(i), vB(i+1), vc(i+2), vd(i)} subset T_i inter R_i. $ <eq-planes>
In $P$ they are vertex sets of $2$-faces: two pentagons and a quadrilateral.

#proposition[
  Let $va(i), vB(i), vc(i), vd(i)$ with $vd(i+3) = vd(i)$ be vectors that span $RR^5$ such that, for all $i$,

  #set enum(numbering: "(1)")
  + each of the sets $E_i, G_i, K_i$ lies in a $3$-dimensional space;
  + there are linear forms $T_i, Q_i, S_i$ with the zeros and the signs in @tab-signs.

  Then there is a linear isomorphism that maps the vectors @eq-points to positive multiples of these vectors.
] <prop-config>

#figure(
  table(columns: 4, align: left, inset: (x: 8pt, y: 3.6pt), stroke: none, table.hline(stroke: 0.5pt),
    [], [form], [is zero at], [is positive at], table.hline(stroke: 0.3pt),
    [(a)], $Q_(i+3)$, $vc(i), vc(i+3)$, $vc(i+5), va(i)$,
    [(b)], $T_i$, $vc(i), va(i)$, $vc(i+3), vc(i+5)$,
    [(c)], $T_(i+3)$, $vc(i+3), vc(i+5)$, $vc(i), vB(i)$,
    [(d)], $S_i$, $vc(i+1), vc(i+5), vB(i)$, $vc(i), vc(i+3), va(i+5)$,
    [(e)], $Q_(i+2)$, $vc(i+1), vc(i+2), va(i+2)$, $va(i+1), vB(i), vd(i)$,
    table.hline(stroke: 0.5pt)),
  kind: table,
  caption: [The signs that are used in the proof.],
) <tab-signs>

#proof(title: [Proof of @thm-P])[
  Let $Y$ be a polytope with the face lattice of $P$, and use the same names. The two facets in @eq-planes have a $3$-dimensional space of common zeros, so (1) holds. Condition (2) can be read off from @tab-facets. For example, row (a) for $i = 0$ is about $Q_3$. Its vertices are those of $Q_0$ with all indices raised by $3$, that is $va(3), vB(3), vc(3), vc(0), vc(2), vd(0)$. So $Q_3$ is zero at $vc(0), vc(3)$ and positive at $vc(5), va(0)$. So @prop-config gives a linear isomorphism that maps the vertices of $P$ to those of $Y$ up to positive factors.
]

The rest of this section is the proof of @prop-config.

== The six vectors $vc(i)$

The triples $(vc(i+5), vc(i), vc(i+3))$, $(va(i+1), va(i+2), vc(i+2))$ and $(va(i), vB(i+1), vc(i+2))$ are linearly independent. To see this, we apply two forms to a linear relation between the three vectors: the first form shows that the first coefficient is zero, and the second form that the second one is zero. In each of them some form of @tab-signs is zero at the last two vectors and positive at the first one, namely (a), (e), and (d) for $i + 1$. Some form is zero at the last vector and positive at the second one, namely (c), (a) for $i + 2$, and (e) for $i + 1$. And no $vc(j)$ is zero.

So by (1) we can write
$ va(i) = p_i vc(i) - x_i vc(i+3) + r_i vc(i+5), quad vB(i) = p'_i vc(i) - x'_i vc(i+3) + r'_i vc(i+5). $
We apply the forms in @tab-signs, first (a) and (b) to $va(i)$, then (c) and (d) to $vB(i)$:
$ & 0 < Q_(i+3)(va(i)) = r_i Q_(i+3)(vc(i+5)), quad & & 0 = T_i (va(i)) = -x_i T_i (vc(i+3)) + r_i T_i (vc(i+5)), \
  & 0 < T_(i+3)(vB(i)) = p'_i T_(i+3)(vc(i)), quad & & 0 = S_i (vB(i)) = p'_i S_i (vc(i)) - x'_i S_i (vc(i+3)). $
All values of the forms at the $vc(j)$ in these equations are positive. So $r_i > 0$, then $x_i > 0$, and $p'_i > 0$, then $x'_i > 0$. The numbers $p_i$ and $r'_i$ will be computed below.

By $K_i$, $vd(i)$ is a combination of $va(i), vB(i+1), vc(i+2)$. So all vectors are combinations of $vc(0), ..., vc(5)$. These six vectors span $RR^5$, and they satisfy exactly one linear relation $sum_j gamma_j vc(j) = 0$, up to a factor.

By $G_i$ we have $vB(i) = y va(i+1) + y' va(i+2) + z vc(i+2)$, and (e) gives $y > 0$. Here $va(i+1) = p_(i+1) vc(i+1) - x_(i+1) vc(i+4) + r_(i+1) vc(i)$ and $va(i+2) = p_(i+2) vc(i+2) - x_(i+2) vc(i+5) + r_(i+2) vc(i+1)$, and we insert the formula for $vB(i)$, too. The difference of the two sides is a multiple of the relation, say $t$ times. The vector $vc(i+3)$ occurs only in $vB(i)$, and $vc(i+4)$ only in $va(i+1)$. So
$ -x'_i = t gamma_(i+3), quad y x_(i+1) = t gamma_(i+4). $
Hence $gamma_(i+3)$ and $gamma_(i+4)$ are not zero and have different signs. This holds for all $i$, so the signs of the $gamma_j$ alternate. We multiply the $vc(j)$ by positive numbers and get
$ vc(0) - vc(1) + vc(2) - vc(3) + vc(4) - vc(5) = 0. $ <eq-frame>
So up to a linear isomorphism the $vc(j)$ are the vectors of @sec-polytope. The scaling changes the numbers $p_i, x_i, r_i, ...$, but not their signs, and we keep the names.

From now on we calculate with formal combinations of the six symbols $vc(0), ..., vc(5)$ and compare their coefficients. Two of them are the same vector of $RR^5$ if and only if they differ by a multiple of the left side of @eq-frame, which we call $omega$. We scale the vectors $va(i)$ such that $r_i = 1$:
$ va(i) = p_i vc(i) - x_i vc(i+3) + vc(i+5), quad x_i > 0. $ <eq-a>

== The other vectors

It is enough to write the formulas for one index; the others follow by a shift of the indices, which changes only the sign of $omega$.

*The vector $vB(0)$.* We scale it such that $y = 1$, so $vB(0) = va(1) + y' va(2) + z vc(2) + t omega$ has the coefficient $0$ at $vc(1), vc(2), vc(4)$. At $vc(4)$ this gives $t = x_1$, and at $vc(1)$ it gives $y' = x_1 - p_1$. So
$ vB(i) = (1 + x_(i+1)) vc(i) - x_(i+1) vc(i+3) + q_i vc(i+5), quad q_i = x_(i+2) (p_(i+1) - x_(i+1)) - x_(i+1). $ <eq-b>

*The vector $vd(0)$.* By $G_0$ and $G_3$ it is a combination of $va(1), va(2), vc(2)$ and also one of $va(4), va(5), vc(5)$. The coefficient of $va(1)$ is positive by (e), and we scale it to $1$:
$ va(1) + y va(2) + z vc(2) = w va(4) + w' va(5) + w'' vc(5) + t omega. $
The coefficients at $vc(0), vc(3), vc(1), vc(4)$ give $t = 1$, $w = 1$, $y = -1 - x_4 - p_1$ and $w' = -1 - x_1 - p_4$, and then the one at $vc(2)$ is $1 - x_5 w'$. So
$ vd(0) = vc(0) - (1 + x_4) vc(1) + (1 + x_5 (1 + x_1 + p_4)) vc(2) - x_1 vc(4) + x_2 (1 + x_4 + p_1) vc(5). $ <eq-d>

== The cyclic equation

By $K_0$ we have $vd(0) = alpha va(0) + beta vB(1) + gamma vc(2) + t omega$, where $va(0) = p_0 vc(0) - x_0 vc(3) + vc(5)$ and $vB(1) = (1 + x_2) vc(1) - x_2 vc(4) + q_1 vc(0)$. Let
$ s_i = 1 + x_i + x_(i+3) = s_(i+3), quad phi_i = x_i + s_i x_(i+1). $
We compare coefficients with @eq-d. At $vc(1)$ and $vc(4)$ we get $-(1 + x_4) = beta (1 + x_2) - t$ and $-x_1 = -beta x_2 + t$. The sum is $beta = -s_1$, and so $t = -x_1 - s_1 x_2 = -phi_1$. At $vc(3)$ we get $alpha = -t \/ x_0 = phi_1 \/ x_0$. The coefficient at $vc(2)$ only determines $gamma$. The coefficients at $vc(5)$ and $vc(0)$ are
$ x_2 (1 + x_4 + p_1) = phi_1 / x_0 + phi_1, quad quad 1 = phi_1 p_0 / x_0 - s_1 q_1 - phi_1. $ <eq-two>
As $phi_1 = x_1 + s_1 x_2$ and $s_1 = 1 + x_1 + x_4$, the first equation says $p_1 - x_1 = phi_1 \/ (x_0 x_2) + x_1 \/ x_2$. With @eq-b we get for all $i$
$ p_i - x_i = phi_i / (x_(i-1) x_(i+1)) + x_i / x_(i+1), quad q_i = phi_(i+1) / x_i. $ <eq-pb>
In the second equation in @eq-two we insert $p_0 \/ x_0 - 1 = phi_0 \/ (x_5 x_0 x_1) + 1 \/ x_1$ and $q_1 = phi_2 \/ x_1$, and multiply by $x_1$:
$ x_1 = (phi_0 phi_1) / (x_5 x_0) + phi_1 - s_1 phi_2. $
Since $phi_1 - x_1 = s_1 x_2$ and $phi_2 - x_2 = s_2 x_3$, this is $phi_0 phi_1 = x_5 x_0 s_1 s_2 x_3$. So for all $i$
$ phi_i phi_(i+1) = x_(i-1) x_i x_(i+3) s_(i+1) s_(i+2). $ <eq-cyclic>
These are six equations for the six positive numbers $x_0, ..., x_5$. We show that they have only one solution.

== Opposite numbers are equal

Let $rho_i = x_i \/ x_(i+3)$ and $sigma_i = phi_i \/ phi_(i+3)$. So $rho_(i+3) = 1 \/ rho_i$ and $sigma_(i+3) = 1 \/ sigma_i$. As $s_i = s_(i+3)$, the number
$ sigma_i = (x_i + s_i x_(i+1)) / (x_(i+3) + s_i x_(i+4)) $
lies strictly between $rho_i$ and $rho_(i+1)$, or all three are equal. We divide @eq-cyclic by the same equation for $i + 3$ and get
$ sigma_i sigma_(i+1) = x_(i+5) / x_(i+2) = 1 / rho_(i+2). $ <eq-sigma>
For $i = 0, 1, 2$ this says $sigma_0 sigma_1 = 1 \/ rho_2$, $sigma_1 sigma_2 = rho_0$ and $sigma_2 \/ sigma_0 = rho_1$. The product of the first and the last equation is $sigma_1 sigma_2 = rho_1 \/ rho_2$, so
$ rho_1 = rho_0 rho_2. $ <eq-rho>
The same calculation for all $i$ gives $rho_(i+1) = rho_i rho_(i+2)$. Let $rho_k$ be the largest of the six numbers. Then $rho_k >= 1$, since $rho_(k+3) = 1 \/ rho_k$. From $rho_k = rho_(k-1) rho_(k+1)$ and $rho_(k-1), rho_(k+1) <= rho_k$ we get $rho_(k-1), rho_(k+1) >= 1$. So $sigma_(k-1), sigma_k >= 1$, but $sigma_(k-1) sigma_k = 1 \/ rho_(k+1) <= 1$. Hence $sigma_k = 1$. It lies between $rho_k >= 1$ and $rho_(k+1) >= 1$, so $rho_k = 1$. So all $rho_i$ are at most $1$, and so are their inverses $rho_(i+3)$.

So $rho_i = 1$, that is, $x_(i+3) = x_i$ for all $i$.

== All numbers are equal

Now the indices of $x_i$ count modulo $3$, and $s_i = 1 + 2 x_i$. We multiply @eq-cyclic for $i = 0$ and $i = 2$ and divide by the equation for $i = 1$. The result is $phi_0^2 = x_0 x_2^3 s_1^2 \/ x_1$. Moreover $phi_0 = x_0 + (1 + 2 x_0) x_1 = x_0 s_1 + x_1$. With $psi(x) = x \/ (1 + 2 x)$ we get
$ x_2^3 = x_1 (x_0 + psi(x_1))^2 / x_0, $ <eq-three>
and the same with the indices shifted. The function $psi$ is increasing, and $psi(x) < 1/2$ for $x > 0$. Let $m$ be the smallest and $m'$ the largest of the three numbers.

_We have $m > 1$._ By a shift we may assume $x_2 = m$. We write $psi$ for $psi(x_1)$. As $(x_0 + psi)^2 >= 4 x_0 psi$, we get $m^3 >= 4 x_1 psi(x_1) >= 4 m psi(m)$, that is, $m (1 + 2 m) >= 4$.

So $x_0 > 1 > psi(x_1)$. For $x_0 > psi$ the function $(x_0 + psi)^2 \/ x_0$ is increasing in $x_0$, and it is increasing in $psi$. So the right side of @eq-three is increasing in $x_0$ and in $x_1$. If $x_2 = m$ is the smallest number, we replace $x_0$ and $x_1$ by $m$, and the right side does not become larger. If $x_2 = m'$ is the largest one, we replace them by $m'$, and it does not become smaller. We divide by $m^2$ and by $m'^2$ and get
$ m >= (1 + 1 / (1 + 2 m))^2, quad quad m' <= (1 + 1 / (1 + 2 m'))^2. $
The function $x - (1 + 1 \/ (1 + 2 x))^2$ is increasing for $x > 0$, negative near $0$ and positive for large $x$. So it has exactly one zero $x^*$, and $m' <= x^* <= m$. Hence all $x_i$ are equal to $x^*$. The equation $x (1 + 2 x)^2 = (2 + 2 x)^2$ for $x = x^*$ is $4 x^3 = 7 x + 4$, so $x^* = xi$.

With $x_i = xi$ we have $s_i = 1 + 2 xi$ and $phi_i = 2 xi (1 + xi)$. So @eq-pb gives $p_i = xi + 3 + 2 \/ xi$ and $q_i = 2 (1 + xi)$. By @eq-a, @eq-b and @eq-d the vectors $va(i), vB(i), vd(i)$ are those in @eq-points. This proves @prop-config and @thm-P. With @prop-exists we also get @thm-small. #h(1fr) $square$
