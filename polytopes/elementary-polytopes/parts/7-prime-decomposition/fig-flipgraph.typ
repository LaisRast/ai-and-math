#import "notation.typ": *
#let fig-flipgraph() = figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let nodes = (
      (-5.60, -0.72, "8-528", 22),
      (-5.60, 0.72, "8-672", 24),
      (-3.00, -1.43, "9-3594", 24),
      (-3.00, 0.00, "9-5624", 25),
      (-3.00, 1.43, "9-7172", 26),
      (0.00, 2.73, none, 27),
      (0.70, -0.39, none, 26),
      (0.00, 0.39, none, 27),
      (0.00, 1.95, none, 28),
      (0.00, -2.73, none, 26),
      (0.00, -1.17, none, 25),
      (0.00, 1.17, none, 27),
      (0.00, -1.95, none, 25),
      (-0.70, -0.39, none, 26),
      (3.00, 0.00, none, 27),
      (3.00, 1.43, none, 28),
      (3.00, -1.43, none, 26),
      (5.60, -0.72, none, 26),
      (5.60, 0.72, none, 28),
    )
    let edges = ((0, 2), (1, 3), (1, 4), (2, 6), (2, 9), (2, 10), (2, 12), (3, 7), (3, 10), (3, 13), (4, 5), (4, 7), (4, 8), (4, 11), (5, 15), (6, 14), (7, 14), (7, 15), (8, 15), (9, 16), (10, 14), (10, 16), (11, 15), (12, 16), (13, 16), (14, 18), (15, 18), (16, 17))
    let heads = (
      (-5.60, $(8, 12)$),
      (-3.00, $(9, 11)$),
      (0.00, $(10, 10)$),
      (3.00, $(11, 9)$),
      (5.60, $(12, 8)$),
    )
    line((0, 3.18), (0, -3.18), stroke: (paint: rgb("#9db7dd"), thickness: 0.6pt, dash: "dashed"))
    for (a, b) in edges {
      line(nodes.at(a).slice(0, 2), nodes.at(b).slice(0, 2), stroke: 0.6pt + luma(90))
    }
    for (x, y, name, f1) in nodes {
      if name == none {
        circle((x, y), radius: 0.09, fill: white, stroke: 0.7pt)
      } else {
        rect((x - 0.43, y - 0.16), (x + 0.43, y + 0.16), radius: 0.07, fill: rgb("#cfdcf0"), stroke: 0.6pt)
        content((x, y), text(size: 7pt, name))
      }
      content((x, y + 0.33), text(size: 6.5pt, fill: luma(60), str(f1)), frame: "rect", fill: white, stroke: none, padding: 0.03)
    }
    for (x, h) in heads {
      content((x, 3.53), text(size: 8pt, h))
    }
    content((-6.50, 3.53), text(size: 8pt, $(f_0, f_3)$), anchor: "east")
  }),
  caption: [The flip graph of the prime class $frak(C)_8$ of @p7-tab-classes. The nodes are its $19$
    members and the edges the $28$ flips between them. The columns are the values of
    $(f_0, f_3)$, and the number at a node is $f_1$. The five members with at most nine
    vertices carry their names in [Fir20]; the other $14$ are circles. Polarity acts on the graph as the
    reflection in the dashed line: the seven members on the line are self-polar, and the two
    next to it are polar to each other.],
)
