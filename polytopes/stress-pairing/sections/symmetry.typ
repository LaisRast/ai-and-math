#import "../preamble.typ": *

= Symmetry <sec-symmetry>

The same construction for $P^*$ (the cone $C^or subset W^*$, the orientation $o^*$ of
@eq-dual-or, the complex $X_0^*$) gives a pairing
$lk_(P^*) : S(P^*) times S(P^(**)) -> orl(W^*) = orl(W)$, and $P^(**) = P$.

#theorem[
  For all $L in S(P)$ and $M in S(P^*)$,
  $ lk_P (L, M) = lk_(P^*) (M, L) . $
] <thm-sym>

#proof[
  The cells of $X_0^*$ are the facets $F_j$ of $P$ (the vertices of $X_0^*$), the edges $G^*$,
  the $2$-faces $e^*$, and the facets $v^*$. Let $D_P : C_1 (X_0^*) -> C^2 (X_0)$ be the map
  that sends the edge $G^*$ of $P^*$, oriented from $F_j$ to $F_k$ (where $G = F_j inter F_k$),
  to $[F_k : G] dot G^or$. A path $pi$ of facets is a $1$-chain of $X_0^*$, and
  $nu(pi) = D_P (pi)$ by the definition @eq-nu. The paths of facets around $e$ are the boundary
  arcs of the $2$-face $e^*$ of $P^*$. So the $1$-cycle of $M$ in $partial P^*$, formed with the
  same paths, is
  $ z_M = sum_({j, j'}) M_(j j') (H_j and H_(j')) dot pi_(j j') in C_1 (X_0^*; Lambda^2 W^*) ,
    quad "and" quad c_M = D_P (z_M) . $
  In the same way, the facets of $P^*$ around its edge $G^*$ are the vertices of $G$ in their
  cyclic order, so the paths $gamma_(i k)$ are the paths of the construction for $P^*$, and the
  $2$-cocycle of $L$ on $partial P^*$ is $c^*_L = D_(P^*) (z_L)$, where
  $D_(P^*) : C_1 (X_0) -> C^2 (X_0^*)$ sends the edge $e$ of $P$, oriented from $a$ to $b$, to
  $[b^* : e^*] dot (e^*)^or$. Choose $Y_0$ with $partial Y_0 = z_L$ and
  $Y_0^* in C_2 (X_0^*; Lambda^2 W^*)$ with $partial Y_0^* = z_M$. Then
  $ lk_P (L, M) &= ip(Y_0, D_P partial Y_0^*)
      = sum_(e subset G) [e^* : G^*] dot [F_k : G] dot ip(Y_0 (G), Y_0^* (e^*)) , \
    lk_(P^*) (M, L) &= ip(Y_0^*, D_(P^*) partial Y_0)
      = sum_(e subset G) [G : e] dot [b^* : e^*] dot ip(Y_0 (G), Y_0^* (e^*)) , $
  the sums over the pairs of an edge $e$ and a $2$-face $G supset e$; here $G^*$ is oriented
  from $F_j$ to $F_k$ and $e$ from $a$ to $b$. So it suffices to prove, for every such pair,
  $ [e^* : G^*] dot [F_k : G] = [G : e] dot [b^* : e^*] . $ <eq-sym>
  If the orientation of $G$ or of $e^*$ is reversed, both sides change sign. If that of $e$ is
  reversed (then $b^*$ is replaced by $a^*$, and $[a^* : e^*] = -[b^* : e^*]$ by @lem-inc (2)
  for $P^*$) or that of $G^*$ (then $F_k$ is replaced by $F_j$, and $[F_j : G] = -[F_k : G]$ by @lem-inc (2)), neither side
  changes. So we may
  choose these orientations; $lk_P$ and
  $lk_(P^*)$ themselves do not depend on them, by @thm-well (2). Let $e = a b$; let $c$ be a
  vertex of $G$ not on $e$; $p$ a vertex of $F_k$ not in $G$; $q$ a vertex of $F_j$ not in $G$;
  $F_m$ a facet through $e$ other than $F_j, F_k$; $F_r$ a facet that contains $b$ and not
  $a$; and $F_s$ a facet that does not contain $b$. Orient $G$ by $(a, b, c)$ and $e^*$ by
  $(H_j, H_k, H_m)$. Then $[G : e] = +1$ and $[e^* : G^*] = +1$ by the rule, and
  $ [F_k : G] = sign o(vb(V)_a, vb(V)_b, vb(V)_c, vb(V)_p, vb(V)_q) , quad
    [b^* : e^*] = sign o^*(H_j, H_k, H_m, H_r, H_s) . $
  By @eq-dual-or the product of these two signs is the sign of the determinant of the matrix
  $(H_beta (vb(V)_alpha))$:
  #align(center, table(
    columns: 6, stroke: none, inset: (x: 7pt, y: 3.5pt), align: center,
    [], $j$, $k$, $m$, $r$, $s$,
    $a$, $0$, $0$, $0$, $+$, $*$,
    $b$, $0$, $0$, $0$, $0$, $+$,
    $c$, $0$, $0$, $+$, $*$, $*$,
    $p$, $+$, $0$, $*$, $*$, $*$,
    $q$, $0$, $+$, $*$, $*$, $*$,
  ))
  Here $+$ stands for a positive and $*$ for a non-negative entry: $H_m (vb(V)_c) > 0$ because
  $F_m inter G = e$, and $H_j (vb(V)_p) > 0$, $H_k (vb(V)_q) > 0$ because $F_j inter F_k = G$.
  By Laplace expansion along the rows $a$ and $b$ only the columns $r, s$ contribute, with the
  sign $(-1)^(1 + 2 + 4 + 5) = +1$, and
  $ det = H_r (vb(V)_a) H_s (vb(V)_b) dot H_m (vb(V)_c) H_j (vb(V)_p) H_k (vb(V)_q) > 0 . $
  This proves @eq-sym.
]

The proof is a termwise comparison of the two cellular formulas; it uses neither Poincaré
duality on the two complexes nor the symmetry of linking numbers.
