#import "notation.typ": *
#let fig-hypersimplex() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let add(p, q) = (p.at(0) + q.at(0), p.at(1) + q.at(1))
    let mid(p, q) = ((p.at(0) + q.at(0)) / 2, (p.at(1) + q.at(1)) / 2)
    let thin = (paint: luma(150), thickness: 0.45pt)
    let red = (paint: acc, thickness: 1pt)
    let o = (0, 0)
    let nd(i) = add(o, (3.1 * calc.cos((90 - 72 * (i - 1)) * 1deg), 3.1 * calc.sin((90 - 72 * (i - 1)) * 1deg)))
    let pairs = ()
    for i in range(1, 6) { for j in range(i + 1, 6) { pairs.push((i, j)) } }
    let pos(p) = mid(nd(p.at(0)), nd(p.at(1)))
    for a in range(10) {
      for b in range(a + 1, 10) {
        let p = pairs.at(a)
        let q = pairs.at(b)
        let common = p.at(0) == q.at(0) or p.at(0) == q.at(1) or p.at(1) == q.at(0) or p.at(1) == q.at(1)
        let star = p.at(0) == 1 and q.at(0) == 1
        if common and not star { line(pos(p), pos(q), stroke: thin) }
      }
    }
    for a in range(10) {
      for b in range(a + 1, 10) {
        let p = pairs.at(a)
        let q = pairs.at(b)
        if p.at(0) == 1 and q.at(0) == 1 { line(pos(p), pos(q), stroke: red) }
      }
    }
    for p in pairs {
      let c = pos(p)
      circle(c, radius: 0.2, fill: if p.at(0) == 1 { rgb("#f6d9d5") } else { white }, stroke: 0.5pt)
      content(c, text(size: 6.5pt, str(p.at(0)) + str(p.at(1))))
    }
    content(add(o, (0, -3.0)), text(size: 8pt)[(a) $Rel(hyp)$, the line graph of $K_5$])
    let small(c, edges, removed, label) = {
      let n(i) = add(c, (0.8 * calc.cos((90 - 72 * i) * 1deg), 0.8 * calc.sin((90 - 72 * i) * 1deg)))
      for e in edges {
        let rm = removed != none and e == removed
        line(n(e.at(0)), n(e.at(1)), stroke: if rm { (paint: acc, thickness: 0.9pt, dash: "dashed") } else { 0.8pt })
      }
      for i in range(5) { circle(n(i), radius: 0.06, fill: black, stroke: none) }
      content(add(c, (0, -1.15)), text(size: 7.5pt, label))
    }
    small((5.3, 1.35), ((0, 1), (0, 2), (0, 3), (0, 4)), none, [star: a facet $T_k$])
    small((7.9, 1.35), ((0, 1), (1, 2), (2, 3), (3, 4)), (1, 2), [path])
    small((5.3, -1.35), ((0, 1), (0, 4), (0, 2), (2, 3)), (0, 2), [degrees $3, 2, 1, 1, 1$])
    small((7.9, -1.35), ((4, 0), (0, 1), (1, 4), (2, 3)), (0, 1), [triangle and edge])
    content((6.6, -3.0), text(size: 8pt)[(b) four edges covering five nodes])
  }),
  caption: [The hypersimplex $hyp$ has no section. (a) The vertices of $hyp$ are the edges
    $i j$ of $K_5$, and two of them are related if and only if they are adjacent in $hyp$,
    that is, if and only if the edges $i j$ and $k l$ have a common end. The sets of four
    pairwise related vertices are the five stars, which are the tetrahedral facets $T_k$;
    $T_1$ is drawn in red. (b) The proof from the definition: four vertices of a section
    would be four edges of $K_5$ that cover all five nodes. If they form a star, they are a
    facet. In the three other cases the three edges that remain after removing the dashed
    edge cover all five nodes and have no common end, so these three vertices lie in no
    common facet.],
)
